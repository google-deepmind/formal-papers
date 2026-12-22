/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Computability.ContextFreeGrammar

import Mathlib.Data.List.Chain

/-!
# The Restricted Dyck Monoid and Context-Freeness of the Dyck Language

This module develops the restricted Dyck monoid `RestrictedDyckMonoid α` over an arbitrary alphabet
`α`, its van der Waerden stack reduction and decidable word problem, algebraic non-cancellation
and bracket-splitting lemmas, the bracket-swap reversal anti-involution, and the context-free
grammar characterizing the Dyck language `RestrictedDyckMonoid.dyckLanguage α`. All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `RestrictedDyckMonoid.rels`, `RestrictedDyckMonoid`: the restricted Dyck monoid presented on
  `α ⊕ α` modulo `openGen a * closeGen a = 1` for every `a : α`.
* `RestrictedDyckMonoid.mk`, `RestrictedDyckMonoid.of`, `RestrictedDyckMonoid.openGen`,
  `RestrictedDyckMonoid.closeGen`, `RestrictedDyckMonoid.evalWord`, `RestrictedDyckMonoid.lift`,
  `RestrictedDyckMonoid.dyckLanguage`: generator maps, word evaluation, universal property, and
  the restricted Dyck language.
* `RestrictedDyckMonoid.reduceStep`, `RestrictedDyckMonoid.reduceWord`,
  `RestrictedDyckMonoid.reduceHom`, `RestrictedDyckMonoid.reduce`,
  `RestrictedDyckMonoid.IsReducedWord`: van der Waerden stack reduction and reduced words.
* `RestrictedDyckMonoid.revWord`, `RestrictedDyckMonoid.toMulOppositeHom`,
  `RestrictedDyckMonoid.rev`, `RestrictedDyckMonoid.toMulOppositeEquiv`: bracket-swap reversal
  anti-involution.
* `RestrictedDyckMonoid.dyckCFG`: single-nonterminal context-free grammar for `dyckLanguage α`
  over `[Fintype α]`.

## Main results

* **Normal forms and decidable word problem**: `RestrictedDyckMonoid.eq_iff_reduce_eq`,
  `RestrictedDyckMonoid.evalWord_eq_iff_reduceWord_eq`,
  `RestrictedDyckMonoid.isReducedWord_iff_reduceWord_eq`,
  `RestrictedDyckMonoid.eq_of_evalWord_eq_of_isReducedWord`,
  `RestrictedDyckMonoid.instDecidableEq`, `RestrictedDyckMonoid.instDecidablePredDyckLanguage`.
* **Non-cancellation and Dyck-word factorization**: `RestrictedDyckMonoid.openGen_injective`,
  `RestrictedDyckMonoid.closeGen_injective`, `RestrictedDyckMonoid.closeGen_mul_ne_one`,
  `RestrictedDyckMonoid.mul_openGen_ne_one`,
  `RestrictedDyckMonoid.exists_split_of_openGen_mul_evalWord_eq_one`,
  `RestrictedDyckMonoid.exists_split_of_evalWord_cons_eq_one`.
* **Conjugation-cancellation law**: `RestrictedDyckMonoid.eq_right_of_rev_mul_mul_eq_one`.
* **Context-freeness**: `RestrictedDyckMonoid.language_dyckCFG`,
  `RestrictedDyckMonoid.isContextFree_dyckLanguage`, together with positive and negative witnesses
  on `Unit` and `Fin 2`.

## References

* N. Chomsky and M.-P. Schützenberger, *The algebraic theory of context-free languages*, in
  *Computer Programming and Formal Systems*, Studies in Logic and the Foundations of Mathematics,
  North-Holland, Amsterdam, 1963, pp. 118–161, `zbl:0148.00804`.
* J. Berstel, *Transductions and Context-Free Languages*, B. G. Teubner, Stuttgart, 1979,
  `doi:10.1007/978-3-663-09367-1`, `ISBN:3-519-02336-9`.
* D. F. Holt, S. Rees, and C. E. Röver, *Groups, Languages and Automata*, London Mathematical
  Society Student Texts **88**, Cambridge University Press, Cambridge, 2017,
  `doi:10.1017/9781316588246`.
* Krasimir Yordzhev, *On A. V. Anisimov's problem for finding a polynomial algorithm checking
  inclusion of context-free languages in group languages*, arXiv:2602.18305 (2026) (source
  licensed under CC BY 4.0).

## Tags

restricted Dyck monoid, Dyck language, word problem, context-free grammar, stack reduction
-/

public section

/-- Defining relations of the restricted Dyck monoid over `α`: each opening generator
`.inl a` cancels on the right with its matching closing generator `.inr a`. -/
@[expose] def RestrictedDyckMonoid.rels (α : Type*) :
    FreeMonoid (α ⊕ α) → FreeMonoid (α ⊕ α) → Prop :=
  fun x y ↦ ∃ a : α, x = FreeMonoid.of (.inl a) * FreeMonoid.of (.inr a) ∧ y = 1

/-- The restricted Dyck monoid over an alphabet `α`, presented on `α ⊕ α` by the relations
`openGen a * closeGen a = 1` for `a : α`. -/
@[expose] def RestrictedDyckMonoid (α : Type*) : Type _ :=
  PresentedMonoid (RestrictedDyckMonoid.rels α)

namespace RestrictedDyckMonoid

variable {α : Type*}

/-! ### Carrier, universal property, and Dyck language -/

/-- Definitional unfolding of `RestrictedDyckMonoid.rels`. -/
theorem rels_def (α : Type*) :
    rels α = fun x y ↦ ∃ a : α, x = FreeMonoid.of (.inl a) * FreeMonoid.of (.inr a) ∧ y = 1 :=
  rfl

instance : Monoid (RestrictedDyckMonoid α) :=
  inferInstanceAs <| Monoid (PresentedMonoid (rels α))

instance : Inhabited (RestrictedDyckMonoid α) :=
  ⟨1⟩

/-- Canonical quotient homomorphism from `FreeMonoid (α ⊕ α)` to `RestrictedDyckMonoid α`. -/
@[expose] def mk : FreeMonoid (α ⊕ α) →* RestrictedDyckMonoid α :=
  PresentedMonoid.mk (rels α)

/-- Canonical embedding of generators `α ⊕ α` into `RestrictedDyckMonoid α`. -/
@[expose] def of (x : α ⊕ α) : RestrictedDyckMonoid α :=
  PresentedMonoid.of (rels α) x

/-- Opening bracket generator associated to `a : α`. -/
@[expose] def openGen (a : α) : RestrictedDyckMonoid α :=
  of (.inl a)

/-- Closing bracket generator associated to `a : α`. -/
@[expose] def closeGen (a : α) : RestrictedDyckMonoid α :=
  of (.inr a)

/-- Definitional unfolding of `openGen`. -/
theorem openGen_def (a : α) : openGen a = of (.inl a) :=
  rfl

/-- Definitional unfolding of `closeGen`. -/
theorem closeGen_def (a : α) : closeGen a = of (.inr a) :=
  rfl

/-- Applying `mk` to a single generator gives `of`. -/
@[simp]
theorem mk_of (x : α ⊕ α) : mk (FreeMonoid.of x) = of x :=
  rfl

/-- Surjectivity of `mk`. -/
theorem mk_surjective : Function.Surjective (mk (α := α)) :=
  PresentedMonoid.surjective_mk

/-- Each opening bracket cancels on the right with its matching closing bracket. -/
@[simp]
theorem openGen_mul_closeGen (a : α) : openGen a * closeGen a = 1 := by
  change mk (FreeMonoid.of (.inl a)) * mk (FreeMonoid.of (.inr a)) = 1
  rw [← map_mul, ← map_one mk]
  exact PresentedMonoid.mk_eq_mk_of_rel ⟨a, rfl, rfl⟩

/-- Evaluation of a word `w : List (α ⊕ α)` in `RestrictedDyckMonoid α`. -/
@[expose] def evalWord (w : List (α ⊕ α)) : RestrictedDyckMonoid α :=
  mk (FreeMonoid.ofList w)

/-- Definitional unfolding of `evalWord`. -/
theorem evalWord_def (w : List (α ⊕ α)) : evalWord w = mk (FreeMonoid.ofList w) :=
  rfl

/-- Evaluating the empty word yields `1`. -/
@[simp, grind =]
theorem evalWord_nil : evalWord ([] : List (α ⊕ α)) = 1 :=
  rfl

/-- Evaluating a cons word factors off the leading generator. -/
@[simp, grind =]
theorem evalWord_cons (x : α ⊕ α) (w : List (α ⊕ α)) :
    evalWord (x :: w) = of x * evalWord w :=
  rfl

/-- Evaluating a singleton word yields `of x`. -/
@[grind =]
theorem evalWord_singleton (x : α ⊕ α) : evalWord [x] = of x := by
  simp

/-- Evaluating a concatenated word multiplies the evaluations of its factors. -/
@[simp, grind =]
theorem evalWord_append (w₁ w₂ : List (α ⊕ α)) :
    evalWord (w₁ ++ w₂) = evalWord w₁ * evalWord w₂ :=
  rfl

/-- Surjectivity of `evalWord`. -/
theorem evalWord_surjective : Function.Surjective (evalWord (α := α)) := fun x ↦ by
  obtain ⟨u, rfl⟩ := mk_surjective x
  exact ⟨u.toList, rfl⟩

/-- Universal property of `RestrictedDyckMonoid α`: any map `α ⊕ α → M` satisfying
`f (.inl a) * f (.inr a) = 1` lifts uniquely to a monoid homomorphism. -/
@[expose] def lift {M : Type*} [Monoid M] (f : α ⊕ α → M)
    (hf : ∀ a : α, f (.inl a) * f (.inr a) = 1) :
    RestrictedDyckMonoid α →* M :=
  PresentedMonoid.lift f fun _ _ hrel ↦ by
    rcases hrel with ⟨a, rfl, rfl⟩
    simpa [FreeMonoid.lift_ofList] using hf a

/-- Evaluation of `lift` on a generator `of x`. -/
@[simp]
theorem lift_of {M : Type*} [Monoid M] (f : α ⊕ α → M)
    (hf : ∀ a : α, f (.inl a) * f (.inr a) = 1) (x : α ⊕ α) :
    lift f hf (of x) = f x :=
  rfl

/-- Evaluation of `lift` on an opening generator `openGen a`. -/
@[simp]
theorem lift_openGen {M : Type*} [Monoid M] (f : α ⊕ α → M)
    (hf : ∀ a : α, f (.inl a) * f (.inr a) = 1) (a : α) :
    lift f hf (openGen a) = f (.inl a) :=
  rfl

/-- Evaluation of `lift` on a closing generator `closeGen a`. -/
@[simp]
theorem lift_closeGen {M : Type*} [Monoid M] (f : α ⊕ α → M)
    (hf : ∀ a : α, f (.inl a) * f (.inr a) = 1) (a : α) :
    lift f hf (closeGen a) = f (.inr a) :=
  rfl

/-- Extensionality for monoid homomorphisms out of `RestrictedDyckMonoid α`. -/
@[ext]
theorem hom_ext {M : Type*} [Monoid M] {φ ψ : RestrictedDyckMonoid α →* M}
    (h : ∀ x : α ⊕ α, φ (of x) = ψ (of x)) : φ = ψ :=
  PresentedMonoid.ext (rels α) h

/-- Extensionality split into opening and closing generators. -/
theorem hom_ext_sum {M : Type*} [Monoid M] {φ ψ : RestrictedDyckMonoid α →* M}
    (hopen : ∀ a : α, φ (openGen a) = ψ (openGen a))
    (hclose : ∀ a : α, φ (closeGen a) = ψ (closeGen a)) : φ = ψ :=
  hom_ext fun x ↦ match x with
    | .inl a => hopen a
    | .inr a => hclose a

/-- Evaluating `lift f hf` on `evalWord w` multiplies the mapped list `(w.map f)`. -/
@[simp]
theorem lift_evalWord {M : Type*} [Monoid M] (f : α ⊕ α → M)
    (hf : ∀ a : α, f (.inl a) * f (.inr a) = 1) (w : List (α ⊕ α)) :
    lift f hf (evalWord w) = (w.map f).prod := by
  induction w with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Induction principle on `RestrictedDyckMonoid α` via word representatives. -/
@[induction_eliminator]
protected theorem inductionOn {motive : RestrictedDyckMonoid α → Prop}
    (x : RestrictedDyckMonoid α) (h : ∀ w : List (α ⊕ α), motive (evalWord w)) : motive x := by
  obtain ⟨w, rfl⟩ := evalWord_surjective x
  exact h w

/-- The Dyck language over `α`: words over `α ⊕ α` evaluating to `1` in
`RestrictedDyckMonoid α`. -/
@[expose] def dyckLanguage (α : Type*) : Language (α ⊕ α) :=
  { w | evalWord w = 1 }

/-- Definitional unfolding of `dyckLanguage`. -/
theorem dyckLanguage_def (α : Type*) : dyckLanguage α = { w | evalWord w = 1 } :=
  rfl

/-- Membership characterization of `dyckLanguage α`. -/
@[simp, grind =]
theorem mem_dyckLanguage_iff (w : List (α ⊕ α)) :
    w ∈ dyckLanguage α ↔ evalWord w = 1 :=
  Iff.rfl

/-- The empty word belongs to `dyckLanguage α`. -/
theorem nil_mem_dyckLanguage : ([] : List (α ⊕ α)) ∈ dyckLanguage α :=
  evalWord_nil

/-- Concatenation of two Dyck words is a Dyck word. -/
theorem append_mem_dyckLanguage {w₁ w₂ : List (α ⊕ α)}
    (h₁ : w₁ ∈ dyckLanguage α) (h₂ : w₂ ∈ dyckLanguage α) :
    w₁ ++ w₂ ∈ dyckLanguage α := by
  simp only [mem_dyckLanguage_iff, evalWord_append] at h₁ h₂ ⊢
  rw [h₁, h₂, mul_one]

/-- Wrapping a Dyck word in matching opening and closing brackets yields a Dyck word. -/
theorem wrap_mem_dyckLanguage (a : α) {w : List (α ⊕ α)} (hw : w ∈ dyckLanguage α) :
    [.inl a] ++ w ++ [.inr a] ∈ dyckLanguage α := by
  simp only [mem_dyckLanguage_iff] at hw ⊢
  simp [hw, ← openGen_def, ← closeGen_def]

/-! ### Van der Waerden stack reduction and decidable word problem -/

/-- Single stack-reduction step: prepending `.inl a` to `.inr b :: s` cancels when `a = b`,
and otherwise pushes the symbol onto the stack. -/
@[expose] def reduceStep [DecidableEq α] : (α ⊕ α) → List (α ⊕ α) → List (α ⊕ α)
  | .inl a, .inr b :: s => if a = b then s else .inl a :: .inr b :: s
  | x, s => x :: s

/-- `reduceStep` on a closing generator always pushes without cancelling. -/
@[simp]
theorem reduceStep_inr [DecidableEq α] (a : α) (s : List (α ⊕ α)) :
    reduceStep (.inr a) s = .inr a :: s :=
  rfl

/-- `reduceStep` on an opening generator onto an empty stack produces a singleton. -/
@[simp]
theorem reduceStep_inl_nil [DecidableEq α] (a : α) :
    reduceStep (.inl a) [] = [.inl a] :=
  rfl

/-- `reduceStep` on an opening generator onto an opening head pushes without cancelling. -/
@[simp]
theorem reduceStep_inl_cons_inl [DecidableEq α] (a b : α) (s : List (α ⊕ α)) :
    reduceStep (.inl a) (.inl b :: s) = .inl a :: .inl b :: s :=
  rfl

/-- `reduceStep (.inl a)` cancels a matching `.inr a` head unconditionally. -/
@[simp]
theorem reduceStep_inl_cons_inr_self [DecidableEq α] (a : α) (s : List (α ⊕ α)) :
    reduceStep (.inl a) (.inr a :: s) = s := by
  simp [reduceStep]

/-- Evaluating `reduceStep x s` in `RestrictedDyckMonoid α` agrees with `of x * evalWord s`. -/
@[simp]
theorem evalWord_reduceStep [DecidableEq α] (x : α ⊕ α) (s : List (α ⊕ α)) :
    evalWord (reduceStep x s) = of x * evalWord s := by
  rcases x with a | a
  · cases s with
    | nil => simp [reduceStep]
    | cons y s' =>
      cases y with
      | inl b => simp [reduceStep]
      | inr b =>
        simp only [reduceStep]
        split_ifs with h
        · subst h
          simp [← mul_assoc, ← openGen_def, ← closeGen_def]
        · simp
  · simp

/-- Right-to-left stack reduction of a word `w : List (α ⊕ α)`. -/
@[expose] def reduceWord [DecidableEq α] (w : List (α ⊕ α)) : List (α ⊕ α) :=
  List.foldr reduceStep [] w

/-- Definitional unfolding of `reduceWord`. -/
theorem reduceWord_def [DecidableEq α] (w : List (α ⊕ α)) :
    reduceWord w = List.foldr reduceStep [] w :=
  rfl

/-- `reduceWord` on the empty word is `[]`. -/
@[simp]
theorem reduceWord_nil [DecidableEq α] :
    reduceWord ([] : List (α ⊕ α)) = [] :=
  rfl

/-- `reduceWord` on a cons word applies `reduceStep` to the head and reduced tail. -/
@[simp]
theorem reduceWord_cons [DecidableEq α] (x : α ⊕ α) (w : List (α ⊕ α)) :
    reduceWord (x :: w) = reduceStep x (reduceWord w) :=
  rfl

/-- Van der Waerden homomorphism from `RestrictedDyckMonoid α` into stack endomorphisms
`Function.End (List (α ⊕ α))`. -/
@[expose] def reduceHom [DecidableEq α] :
    RestrictedDyckMonoid α →* Function.End (List (α ⊕ α)) :=
  lift (fun x ↦ (reduceStep x : Function.End (List (α ⊕ α)))) fun a ↦ by
    funext s
    change reduceStep (.inl a) (reduceStep (.inr a) s) = s
    simp

/-- Evaluating `reduceHom` on `of x` gives `reduceStep x`. -/
@[simp]
theorem reduceHom_of [DecidableEq α] (x : α ⊕ α) (s : List (α ⊕ α)) :
    reduceHom (of x) s = reduceStep x s :=
  rfl

/-- Canonical normal-form word of an element of `RestrictedDyckMonoid α`, obtained by acting on
the empty stack via `reduceHom`. -/
@[expose] def reduce [DecidableEq α] (x : RestrictedDyckMonoid α) : List (α ⊕ α) :=
  reduceHom x []

/-- Definitional unfolding of `reduce`. -/
theorem reduce_def [DecidableEq α] (x : RestrictedDyckMonoid α) :
    reduce x = reduceHom x [] :=
  rfl

/-- `reduce` maps `1` to the empty word. -/
@[simp]
theorem reduce_one [DecidableEq α] : reduce (1 : RestrictedDyckMonoid α) = [] :=
  rfl

/-- `reduce (evalWord w)` computes `reduceWord w`. -/
@[simp]
theorem reduce_evalWord [DecidableEq α] (w : List (α ⊕ α)) :
    reduce (evalWord w) = reduceWord w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change reduceHom (of x * evalWord w) [] = reduceStep x (reduceWord w)
    rw [map_mul]
    exact congrArg (reduceStep x) ih

/-- `reduce (of x)` is `[x]`. -/
@[simp]
theorem reduce_of [DecidableEq α] (x : α ⊕ α) : reduce (of x) = [x] := by
  rw [← evalWord_singleton, reduce_evalWord]
  cases x <;> rfl

/-- `reduce (openGen a)` is `[.inl a]`. -/
@[simp]
theorem reduce_openGen [DecidableEq α] (a : α) : reduce (openGen a) = [.inl a] :=
  reduce_of (.inl a)

/-- `reduce (closeGen a)` is `[.inr a]`. -/
@[simp]
theorem reduce_closeGen [DecidableEq α] (a : α) : reduce (closeGen a) = [.inr a] :=
  reduce_of (.inr a)

/-- `reduceWord w` evaluates to the same monoid element as `w`. -/
@[simp]
theorem evalWord_reduceWord [DecidableEq α] (w : List (α ⊕ α)) :
    evalWord (reduceWord w) = evalWord w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [reduceWord_cons, evalWord_reduceStep, ih, evalWord_cons]

/-- `reduce x` evaluates back to `x`. -/
@[simp]
theorem evalWord_reduce [DecidableEq α] (x : RestrictedDyckMonoid α) :
    evalWord (reduce x) = x := by
  obtain ⟨w, rfl⟩ := evalWord_surjective x
  rw [reduce_evalWord, evalWord_reduceWord]

/-- Two elements of `RestrictedDyckMonoid α` are equal iff their reductions agree. -/
theorem eq_iff_reduce_eq [DecidableEq α] {x y : RestrictedDyckMonoid α} :
    x = y ↔ reduce x = reduce y :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ by rw [← evalWord_reduce x, ← evalWord_reduce y, h]⟩

/-- An element of `RestrictedDyckMonoid α` equals `1` iff its reduction is empty. -/
theorem eq_one_iff_reduce_eq_nil [DecidableEq α] {x : RestrictedDyckMonoid α} :
    x = 1 ↔ reduce x = [] := by
  rw [eq_iff_reduce_eq, reduce_one]

/-- Two words evaluate to the same element of `RestrictedDyckMonoid α` iff their reductions
agree. -/
theorem evalWord_eq_iff_reduceWord_eq [DecidableEq α] {w₁ w₂ : List (α ⊕ α)} :
    evalWord w₁ = evalWord w₂ ↔ reduceWord w₁ = reduceWord w₂ := by
  rw [eq_iff_reduce_eq, reduce_evalWord, reduce_evalWord]

/-- A word evaluates to `1` in `RestrictedDyckMonoid α` iff its reduction is empty. -/
theorem evalWord_eq_one_iff_reduceWord_eq_nil [DecidableEq α] {w : List (α ⊕ α)} :
    evalWord w = 1 ↔ reduceWord w = [] := by
  rw [eq_one_iff_reduce_eq_nil, reduce_evalWord]

/-- Decidable equality on `RestrictedDyckMonoid α` when `[DecidableEq α]`. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (RestrictedDyckMonoid α) :=
  fun x y ↦ decidable_of_iff (reduce x = reduce y) eq_iff_reduce_eq.symm

/-- Decidable membership predicate for `dyckLanguage α` when `[DecidableEq α]`. -/
instance instDecidablePredDyckLanguage [DecidableEq α] :
    DecidablePred (· ∈ dyckLanguage α) :=
  fun w ↦ decidable_of_iff (reduceWord w = [])
    ((mem_dyckLanguage_iff w).trans evalWord_eq_one_iff_reduceWord_eq_nil).symm

/-- A word `w : List (α ⊕ α)` is reduced if it contains no adjacent matching bracket pair
`(.inl a, .inr a)`. -/
@[expose] def IsReducedWord (w : List (α ⊕ α)) : Prop :=
  w.IsChain fun x y ↦ ¬ ∃ a : α, x = .inl a ∧ y = .inr a

/-- Definitional unfolding of `IsReducedWord`. -/
theorem isReducedWord_def (w : List (α ⊕ α)) :
    IsReducedWord w = w.IsChain fun x y ↦ ¬ ∃ a : α, x = .inl a ∧ y = .inr a :=
  rfl

/-- The empty word is reduced. -/
@[simp]
theorem isReducedWord_nil : IsReducedWord ([] : List (α ⊕ α)) :=
  List.isChain_nil

/-- Every singleton word is reduced. -/
@[simp]
theorem isReducedWord_singleton (x : α ⊕ α) : IsReducedWord [x] :=
  List.isChain_singleton x

/-- Inductive characterization of `IsReducedWord` on a two-element prefix. -/
theorem isReducedWord_cons_cons {x y : α ⊕ α} {w : List (α ⊕ α)} :
    IsReducedWord (x :: y :: w) ↔
      (¬ ∃ a : α, x = .inl a ∧ y = .inr a) ∧ IsReducedWord (y :: w) :=
  List.isChain_cons_cons

/-- Dropping the first letter of a reduced word leaves a reduced word. -/
theorem IsReducedWord.tail {x : α ⊕ α} {w : List (α ⊕ α)} (h : IsReducedWord (x :: w)) :
    IsReducedWord w := by
  cases w with
  | nil => exact isReducedWord_nil
  | cons y w' => exact (isReducedWord_cons_cons.mp h).2

/-- A reduction step preserves reducedness. -/
theorem isReducedWord_reduceStep [DecidableEq α] (x : α ⊕ α) {s : List (α ⊕ α)}
    (hs : IsReducedWord s) : IsReducedWord (reduceStep x s) := by
  rcases x with a | a
  · cases s with
    | nil => simp
    | cons y s' =>
      cases y with
      | inl b => exact isReducedWord_cons_cons.mpr ⟨(fun ⟨_, _, hc⟩ ↦ nomatch hc), hs⟩
      | inr b =>
        simp only [reduceStep]
        split_ifs with h
        · exact hs.tail
        · refine isReducedWord_cons_cons.mpr ⟨?_, hs⟩
          rintro ⟨c, hc1, hc2⟩
          cases hc1
          cases hc2
          exact h rfl
  · cases s with
    | nil => simp
    | cons y s' =>
      exact isReducedWord_cons_cons.mpr ⟨(fun ⟨_, hc, _⟩ ↦ nomatch hc), hs⟩

/-- The stack reduction `reduceWord w` of any word is reduced. -/
theorem isReducedWord_reduceWord [DecidableEq α] (w : List (α ⊕ α)) :
    IsReducedWord (reduceWord w) := by
  induction w with
  | nil => exact isReducedWord_nil
  | cons x w ih =>
    rw [reduceWord_cons]
    exact isReducedWord_reduceStep x ih

/-- The canonical representative `reduce x` is reduced. -/
theorem isReducedWord_reduce [DecidableEq α] (x : RestrictedDyckMonoid α) :
    IsReducedWord (reduce x) := by
  obtain ⟨w, rfl⟩ := evalWord_surjective x
  rw [reduce_evalWord]
  exact isReducedWord_reduceWord w

/-- Every reduced word is fixed by `reduceWord`. -/
theorem reduceWord_of_isReducedWord [DecidableEq α] {w : List (α ⊕ α)}
    (hw : IsReducedWord w) : reduceWord w = w := by
  match w with
  | [] => rfl
  | [x] => cases x <;> rfl
  | x :: y :: w' =>
    obtain ⟨hxy, hy⟩ := isReducedWord_cons_cons.mp hw
    rw [reduceWord_cons, reduceWord_of_isReducedWord hy]
    cases x with
    | inr a => rfl
    | inl a =>
      cases y with
      | inl b => rfl
      | inr b =>
        have hab : a ≠ b := fun h ↦ hxy ⟨a, rfl, h ▸ rfl⟩
        simp [reduceStep, hab]

/-- A word is reduced iff it is fixed by `reduceWord`. -/
theorem isReducedWord_iff_reduceWord_eq [DecidableEq α] {w : List (α ⊕ α)} :
    IsReducedWord w ↔ reduceWord w = w :=
  ⟨reduceWord_of_isReducedWord, fun h ↦ h ▸ isReducedWord_reduceWord w⟩

/-- Uniqueness of reduced words: two reduced words evaluating to the same element of
`RestrictedDyckMonoid α` are identical. -/
theorem eq_of_evalWord_eq_of_isReducedWord {w₁ w₂ : List (α ⊕ α)}
    (heq : evalWord w₁ = evalWord w₂) (h₁ : IsReducedWord w₁) (h₂ : IsReducedWord w₂) :
    w₁ = w₂ := by
  classical
  rw [← reduceWord_of_isReducedWord h₁, ← reduceWord_of_isReducedWord h₂,
    ← evalWord_eq_iff_reduceWord_eq, heq]

/-! ### Algebraic non-cancellation and bracket-splitting lemmas -/

/-- `openGen : α → RestrictedDyckMonoid α` is injective. -/
theorem openGen_injective : Function.Injective (openGen (α := α)) := by
  intro a b h
  classical
  have hr := congrArg reduce h
  simpa [openGen_def] using hr

/-- `closeGen : α → RestrictedDyckMonoid α` is injective. -/
theorem closeGen_injective : Function.Injective (closeGen (α := α)) := by
  intro a b h
  classical
  have hr := congrArg reduce h
  simpa [closeGen_def] using hr

/-- Opening and closing generators are never equal. -/
theorem openGen_ne_closeGen (a b : α) : openGen a ≠ closeGen b := by
  classical
  intro h
  have hr := congrArg reduce h
  simp [openGen_def, closeGen_def] at hr

/-- No opening generator equals `1`. -/
theorem openGen_ne_one (a : α) : openGen a ≠ 1 := by
  classical
  intro h
  have hr := eq_one_iff_reduce_eq_nil.mp h
  simp at hr

/-- No closing generator equals `1`. -/
theorem closeGen_ne_one (a : α) : closeGen a ≠ 1 := by
  classical
  intro h
  have hr := eq_one_iff_reduce_eq_nil.mp h
  simp at hr

/-- A closing generator has no right inverse in `RestrictedDyckMonoid α`. -/
theorem closeGen_mul_ne_one (a : α) (x : RestrictedDyckMonoid α) :
    closeGen a * x ≠ 1 := by
  classical
  obtain ⟨w, rfl⟩ := evalWord_surjective x
  intro h
  have h1 : evalWord (.inr a :: w) = 1 := by simpa [closeGen_def] using h
  rw [evalWord_eq_one_iff_reduceWord_eq_nil, reduceWord_cons, reduceStep_inr] at h1
  cases h1

private lemma foldr_reduceStep_append_singleton_inl [DecidableEq α] (a : α)
    (w s : List (α ⊕ α)) (hs : ∃ t, s = t ++ [.inl a]) :
    ∃ t, List.foldr reduceStep s w = t ++ [.inl a] := by
  induction w with
  | nil => exact hs
  | cons x w ih =>
    obtain ⟨t, ht⟩ := ih
    rw [List.foldr_cons, ht]
    rcases x with b | b
    · cases t with
      | nil => exact ⟨[.inl b], rfl⟩
      | cons y t' =>
        cases y with
        | inl c => exact ⟨.inl b :: .inl c :: t', rfl⟩
        | inr c =>
          simp only [List.cons_append, reduceStep]
          split_ifs with h
          · exact ⟨t', rfl⟩
          · exact ⟨.inl b :: .inr c :: t', rfl⟩
    · exact ⟨.inr b :: t, rfl⟩

/-- An opening generator has no left inverse in `RestrictedDyckMonoid α`. -/
theorem mul_openGen_ne_one (x : RestrictedDyckMonoid α) (a : α) :
    x * openGen a ≠ 1 := by
  classical
  obtain ⟨w, rfl⟩ := evalWord_surjective x
  intro h
  have h1 : evalWord (w ++ [.inl a]) = 1 := by simpa [openGen_def] using h
  rw [evalWord_eq_one_iff_reduceWord_eq_nil, reduceWord_def, List.foldr_append] at h1
  obtain ⟨t, ht⟩ := foldr_reduceStep_append_singleton_inl a w [.inl a] ⟨[], rfl⟩
  have hnil : t ++ [.inl a] = [] := ht.symm.trans h1
  cases t <;> simp at hnil

private lemma exists_split_of_reduceWord_eq_cons [DecidableEq α] :
    ∀ (n : ℕ) (w : List (α ⊕ α)) (y : α ⊕ α) (s : List (α ⊕ α)),
      w.length ≤ n → reduceWord w = y :: s →
      ∃ w₁ w₂ : List (α ⊕ α),
        w = w₁ ++ [y] ++ w₂ ∧ reduceWord w₁ = [] ∧ reduceWord w₂ = s := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w y s hlen hr
    cases w with
    | nil => cases hr
    | cons z w' =>
      rw [reduceWord_cons] at hr
      rcases z with a | b
      · cases hrw' : reduceWord w' with
        | nil =>
          rw [hrw', reduceStep_inl_nil] at hr
          obtain ⟨rfl, rfl⟩ := List.cons.inj hr
          exact ⟨[], w', rfl, rfl, hrw'⟩
        | cons u t' =>
          cases u with
          | inl d =>
            rw [hrw', reduceStep_inl_cons_inl] at hr
            obtain ⟨rfl, hr'⟩ := List.cons.inj hr
            exact ⟨[], w', rfl, rfl, hr' ▸ hrw'⟩
          | inr b =>
            rw [hrw', reduceStep] at hr
            split_ifs at hr with hab
            · subst hab
              rw [hr] at hrw'
              have hw'len : w'.length ≤ w'.length := le_rfl
              have hw'lt : w'.length < n := lt_of_lt_of_le (by simp) hlen
              obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ := ih w'.length hw'lt w' (.inr a) (y :: s) hw'len hrw'
              have hu₂lt : u₂.length < n := by
                have hle : u₂.length ≤ w'.length := by
                  rw [hu]
                  simp [List.length_append]
                  omega
                exact lt_of_le_of_lt hle hw'lt
              obtain ⟨v₁, v₂, hv, hv₁, hv₂⟩ := ih u₂.length hu₂lt u₂ y s le_rfl hu₂
              refine ⟨.inl a :: u₁ ++ [.inr a] ++ v₁, v₂, ?_, ?_, hv₂⟩
              · rw [hu, hv]
                simp [List.append_assoc]
              · rw [← evalWord_eq_one_iff_reduceWord_eq_nil] at hu₁ hv₁ ⊢
                simp [hu₁, hv₁, ← openGen_def, ← closeGen_def]
            · obtain ⟨rfl, hr'⟩ := List.cons.inj hr
              exact ⟨[], w', rfl, rfl, hr' ▸ hrw'⟩
      · rw [reduceStep_inr] at hr
        obtain ⟨rfl, hr'⟩ := List.cons.inj hr
        exact ⟨[], w', rfl, rfl, hr'⟩

/-- If `openGen c * evalWord w = 1`, then `w` splits around a matching `.inr c` into two Dyck
subwords. -/
theorem exists_split_of_openGen_mul_evalWord_eq_one {c : α} {w : List (α ⊕ α)}
    (h : openGen c * evalWord w = 1) :
    ∃ w₁ w₂ : List (α ⊕ α), w = w₁ ++ [.inr c] ++ w₂ ∧ evalWord w₁ = 1 ∧ evalWord w₂ = 1 := by
  classical
  have h1 : evalWord (.inl c :: w) = 1 := by simpa [openGen_def] using h
  rw [evalWord_eq_one_iff_reduceWord_eq_nil, reduceWord_cons] at h1
  have hrw : reduceWord w = [.inr c] := by
    cases hrw : reduceWord w with
    | nil => simp [hrw, reduceStep] at h1
    | cons u s =>
      rw [hrw] at h1
      cases u with
      | inl d => simp [reduceStep] at h1
      | inr b =>
        simp only [reduceStep] at h1
        split_ifs at h1 with hcb
        subst hcb h1
        rfl
  obtain ⟨w₁, w₂, hw, hw₁, hw₂⟩ :=
    exists_split_of_reduceWord_eq_cons w.length w (.inr c) [] le_rfl hrw
  refine ⟨w₁, w₂, hw, ?_, ?_⟩
  · exact evalWord_eq_one_iff_reduceWord_eq_nil.mpr hw₁
  · exact evalWord_eq_one_iff_reduceWord_eq_nil.mpr hw₂

/-- Nonempty Dyck words begin with an opening bracket `.inl c` and factor around its matching
closing bracket `.inr c` into two Dyck subwords. -/
theorem exists_split_of_evalWord_cons_eq_one {x : α ⊕ α} {w : List (α ⊕ α)}
    (h : evalWord (x :: w) = 1) :
    ∃ (c : α) (w₁ w₂ : List (α ⊕ α)),
      x = .inl c ∧ w = w₁ ++ [.inr c] ++ w₂ ∧ evalWord w₁ = 1 ∧ evalWord w₂ = 1 := by
  rcases x with c | c
  · obtain ⟨w₁, w₂, hw, hw₁, hw₂⟩ :=
      exists_split_of_openGen_mul_evalWord_eq_one (by simpa [openGen_def] using h)
    exact ⟨c, w₁, w₂, rfl, hw, hw₁, hw₂⟩
  · exfalso
    exact closeGen_mul_ne_one c (evalWord w) (by simpa [closeGen_def] using h)

/-! ### Bracket-swap reversal involution -/

/-- Reversing a word over `α ⊕ α` while swapping opening and closing brackets. -/
@[expose] def revWord (w : List (α ⊕ α)) : List (α ⊕ α) :=
  w.reverse.map Sum.swap

/-- Definitional unfolding of `revWord`. -/
theorem revWord_def (w : List (α ⊕ α)) : revWord w = w.reverse.map Sum.swap :=
  rfl

/-- `revWord` of the empty word is `[]`. -/
@[simp]
theorem revWord_nil : revWord ([] : List (α ⊕ α)) = [] :=
  rfl

/-- `revWord` reverses concatenation. -/
@[simp]
theorem revWord_append (w₁ w₂ : List (α ⊕ α)) :
    revWord (w₁ ++ w₂) = revWord w₂ ++ revWord w₁ := by
  simp [revWord]

/-- `revWord` on a cons word moves the swapped head to the end. -/
@[simp]
theorem revWord_cons (x : α ⊕ α) (w : List (α ⊕ α)) :
    revWord (x :: w) = revWord w ++ [x.swap] := by
  simp [revWord]

/-- `revWord` is an involution on words. -/
@[simp]
theorem revWord_revWord (w : List (α ⊕ α)) : revWord (revWord w) = w := by
  simp [revWord, List.map_reverse]

/-- Canonical monoid homomorphism from `RestrictedDyckMonoid α` to its multiplicative opposite
sending `of x` to `MulOpposite.op (of x.swap)`. -/
@[expose] def toMulOppositeHom : RestrictedDyckMonoid α →* (RestrictedDyckMonoid α)ᵐᵒᵖ :=
  lift (fun x ↦ MulOpposite.op (of x.swap)) fun a ↦ by
    change MulOpposite.op (closeGen a) * MulOpposite.op (openGen a) = 1
    rw [← MulOpposite.op_mul, openGen_mul_closeGen, MulOpposite.op_one]

/-- Bracket-swap reversal anti-involution on `RestrictedDyckMonoid α`. -/
@[expose] def rev (x : RestrictedDyckMonoid α) : RestrictedDyckMonoid α :=
  (toMulOppositeHom x).unop

/-- Definitional unfolding of `rev`. -/
theorem rev_def (x : RestrictedDyckMonoid α) : rev x = (toMulOppositeHom x).unop :=
  rfl

/-- `rev` fixes `1`. -/
@[simp]
theorem rev_one : rev (1 : RestrictedDyckMonoid α) = 1 :=
  rfl

/-- `rev` reverses multiplication. -/
@[simp]
theorem rev_mul (x y : RestrictedDyckMonoid α) : rev (x * y) = rev y * rev x := by
  simp [rev]

/-- `rev` on a generator `of x` swaps `inl` and `inr`. -/
@[simp]
theorem rev_of (x : α ⊕ α) : rev (of x) = of x.swap :=
  rfl

/-- `rev` sends `openGen a` to `closeGen a`. -/
@[simp]
theorem rev_openGen (a : α) : rev (openGen a) = closeGen a :=
  rfl

/-- `rev` sends `closeGen a` to `openGen a`. -/
@[simp]
theorem rev_closeGen (a : α) : rev (closeGen a) = openGen a :=
  rfl

/-- `rev` commutes with `evalWord` via `revWord`. -/
@[simp]
theorem rev_evalWord (w : List (α ⊕ α)) : rev (evalWord w) = evalWord (revWord w) := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [ih]

/-- `rev` is an involution on `RestrictedDyckMonoid α`. -/
@[simp]
theorem rev_rev (x : RestrictedDyckMonoid α) : rev (rev x) = x := by
  induction x with | h w => simp

/-- `rev` is injective. -/
theorem rev_injective : Function.Injective (rev (α := α)) :=
  Function.Involutive.injective rev_rev

/-- Canonical multiplicative equivalence between `RestrictedDyckMonoid α` and
`(RestrictedDyckMonoid α)ᵐᵒᵖ`. -/
@[expose] def toMulOppositeEquiv : RestrictedDyckMonoid α ≃* (RestrictedDyckMonoid α)ᵐᵒᵖ where
  toFun := toMulOppositeHom
  invFun y := rev y.unop
  left_inv x := rev_rev x
  right_inv y := MulOpposite.unop_injective (rev_rev y.unop)
  map_mul' := toMulOppositeHom.map_mul

private lemma reduceWord_map_inr [DecidableEq α] (l : List α) :
    reduceWord (l.map .inr) = l.map .inr := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

private lemma eq_evalWord_cons_inr_of_openGen_mul {a : α} {l : List α}
    {X : RestrictedDyckMonoid α} (h : openGen a * X = evalWord (l.map .inr)) :
    X = evalWord ((a :: l).map .inr) := by
  classical
  have hred : reduce (openGen a * X) = l.map .inr := by
    rw [h, reduce_evalWord, reduceWord_map_inr]
  obtain ⟨w, rfl⟩ := evalWord_surjective X
  have hstep : reduceStep (.inl a) (reduceWord w) = l.map .inr := by
    rw [← reduceWord_cons, ← reduce_evalWord, evalWord_cons, ← openGen_def]
    exact hred
  cases hrx : reduceWord w with
  | nil =>
    rw [hrx, reduceStep_inl_nil] at hstep
    cases l <;> simp at hstep
  | cons u s' =>
    cases u with
    | inl d =>
      rw [hrx, reduceStep_inl_cons_inl] at hstep
      cases l <;> simp at hstep
    | inr b =>
      rw [hrx, reduceStep] at hstep
      split_ifs at hstep with hab
      · subst hab
        rw [evalWord_eq_iff_reduceWord_eq, reduceWord_map_inr]
        exact hrx.trans (by simp [hstep])
      · cases l <;> simp at hstep

private lemma eq_evalWord_reverse_inr_of_map_inl_mul (l m : List α)
    (X : RestrictedDyckMonoid α)
    (h : evalWord (l.map .inl) * X = evalWord (m.map .inr)) :
    X = evalWord ((l.reverse ++ m).map .inr) := by
  induction l generalizing m with
  | nil => simpa using h
  | cons a l ih =>
    have h' : openGen a * (evalWord (l.map .inl) * X) = evalWord (m.map .inr) := by
      simpa [openGen_def, mul_assoc] using h
    have hstep := eq_evalWord_cons_inr_of_openGen_mul h'
    simpa [List.reverse_cons, List.append_assoc] using ih (a :: m) hstep

private def splitLeadingInr : List (α ⊕ α) → List α × List (α ⊕ α)
  | .inr a :: r =>
    let p := splitLeadingInr r
    (a :: p.1, p.2)
  | r => ([], r)

private lemma splitLeadingInr_spec (r : List (α ⊕ α)) :
    r = (splitLeadingInr r).1.map .inr ++ (splitLeadingInr r).2 ∧
      ((splitLeadingInr r).2 = [] ∨ ∃ b r', (splitLeadingInr r).2 = .inl b :: r') := by
  induction r with
  | nil => exact ⟨rfl, Or.inl rfl⟩
  | cons x r ih =>
    cases x with
    | inl b => exact ⟨rfl, Or.inr ⟨b, r, rfl⟩⟩
    | inr a =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨?_, h2⟩
      change .inr a :: r = .inr a :: (splitLeadingInr r).1.map .inr ++ (splitLeadingInr r).2
      exact congrArg (.inr a :: ·) h1

private lemma exists_map_inr_of_rev_mul_mul_eq_one {u : List (α ⊕ α)}
    (hu : IsReducedWord u) {v : RestrictedDyckMonoid α}
    (h : rev (evalWord u) * v * evalWord u = 1) :
    ∃ l : List α, u = l.map .inr := by
  classical
  obtain ⟨hrev, htail⟩ := splitLeadingInr_spec u.reverse
  set l := (splitLeadingInr u.reverse).1
  set r' := (splitLeadingInr u.reverse).2
  rcases htail with hr' | ⟨b, r'', hr'⟩
  · rw [hr', List.append_nil] at hrev
    have hu_eq : u = l.reverse.map .inr := by
      have := congrArg List.reverse hrev
      simpa [List.map_reverse] using this
    exact ⟨l.reverse, hu_eq⟩
  · exfalso
    rw [hr'] at hrev
    have hu_eq : u = (r''.reverse ++ [.inl b]) ++ l.reverse.map .inr := by
      have := congrArg List.reverse hrev
      simpa [List.map_reverse, List.append_assoc] using this
    have hrev_u : revWord u = l.map .inl ++ [.inr b] ++ revWord r''.reverse := by
      simp [hu_eq, revWord, List.map_reverse, List.append_assoc]
    have heq : evalWord (l.map .inl) *
        (closeGen b * (evalWord (revWord r''.reverse) * v * evalWord u)) = 1 := by
      have h' : evalWord (revWord u) * v * evalWord u = 1 := by simpa using h
      rw [hrev_u] at h'
      simpa [closeGen_def, mul_assoc] using h'
    have hmul := eq_evalWord_reverse_inr_of_map_inl_mul l [] _ heq
    rw [List.append_nil] at hmul
    cases hl : l.reverse with
    | nil =>
      rw [hl, List.map_nil, evalWord_nil] at hmul
      exact closeGen_mul_ne_one b _ hmul
    | cons c l' =>
      rw [hl, List.map_cons, evalWord_cons, ← closeGen_def] at hmul
      have hhead := congrArg reduce hmul
      obtain ⟨w₀, hw₀⟩ := evalWord_surjective (evalWord (revWord r''.reverse) * v * evalWord u)
      rw [← hw₀] at hhead
      have hbc : b = c := by
        have h' : reduce (evalWord (.inr b :: w₀)) =
            reduce (evalWord (.inr c :: l'.map .inr)) := by
          simpa [closeGen_def] using hhead
        rw [reduce_evalWord, reduce_evalWord, reduceWord_cons, reduceWord_cons,
          reduceStep_inr, reduceStep_inr] at h'
        exact Sum.inr.inj (List.cons.inj h').1
      subst hbc
      rw [hu_eq, hl, List.map_cons] at hu
      have hu_sub : IsReducedWord (r''.reverse ++ .inl b :: .inr b :: l'.map .inr) := by
        simpa [List.append_assoc] using hu
      exact (List.isChain_append_cons_cons.mp hu_sub).2.1 ⟨b, rfl, rfl⟩

/-- Cancellation law for the bracket-swap involution: `rev w * v * w = 1` implies `v * w = w`. -/
theorem eq_right_of_rev_mul_mul_eq_one {v w : RestrictedDyckMonoid α}
    (h : rev w * v * w = 1) : v * w = w := by
  classical
  obtain ⟨l, hl⟩ := exists_map_inr_of_rev_mul_mul_eq_one (isReducedWord_reduce w) (by simpa using h)
  have hw : w = evalWord (l.map .inr) := by
    rw [← evalWord_reduce w, hl]
  have hrevw : rev w = evalWord (l.reverse.map .inl) := by
    rw [hw, rev_evalWord, revWord, List.map_reverse, List.map_map]
    simp [Function.comp_def]
  have h1 : evalWord (l.reverse.map .inl) * (v * w) = evalWord (([] : List α).map .inr) := by
    simpa [hrevw, mul_assoc] using h
  have hvw := eq_evalWord_reverse_inr_of_map_inl_mul l.reverse [] (v * w) h1
  simpa [hw] using hvw

/-! ### Context-freeness of `dyckLanguage α` -/

/-- Bracket-wrapping production rule `S → [a S ]a` for `dyckCFG α`. -/
@[expose] def dyckWrapRule (a : α) : ContextFreeRule (α ⊕ α) Unit :=
  ⟨(), [.terminal (.inl a), .nonterminal (), .terminal (.inr a)]⟩

/-- `dyckWrapRule` is injective on `α`. -/
theorem dyckWrapRule_injective : Function.Injective (dyckWrapRule (α := α)) := by
  intro a b h
  have h' := congrArg ContextFreeRule.output h
  simp only [dyckWrapRule, List.cons.injEq, Symbol.terminal.injEq, Sum.inl.injEq] at h'
  exact h'.1

/-- Empty-word production rule `S → ε` for `dyckCFG α`. -/
@[expose] def dyckNilRule (α : Type*) : ContextFreeRule (α ⊕ α) Unit :=
  ⟨(), []⟩

/-- Concatenation production rule `S → SS` for `dyckCFG α`. -/
@[expose] def dyckConcatRule (α : Type*) : ContextFreeRule (α ⊕ α) Unit :=
  ⟨(), [.nonterminal (), .nonterminal ()]⟩

/-- Finite rule set for `dyckCFG α`: `S → ε`, `S → SS`, and `S → [a S ]a` for `a : α`. -/
@[expose] def dyckCFGRules (α : Type*) [Fintype α] : Finset (ContextFreeRule (α ⊕ α) Unit) :=
  let wrapSet : Finset (ContextFreeRule (α ⊕ α) Unit) :=
    Finset.univ.map ⟨dyckWrapRule, dyckWrapRule_injective⟩
  have hconcat : dyckConcatRule α ∉ wrapSet := by
    intro hc
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hc
    have hlen := congrArg (List.length ∘ ContextFreeRule.output) ha
    simp [dyckWrapRule, dyckConcatRule] at hlen
  let withConcat := Finset.cons (dyckConcatRule α) wrapSet hconcat
  have hnil : dyckNilRule α ∉ withConcat := by
    intro hn
    rcases Finset.mem_cons.mp hn with hnc | hnw
    · have hlen := congrArg (List.length ∘ ContextFreeRule.output) hnc
      simp [dyckNilRule, dyckConcatRule] at hlen
    · obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hnw
      have hlen := congrArg (List.length ∘ ContextFreeRule.output) ha
      simp [dyckNilRule, dyckWrapRule] at hlen
  Finset.cons (dyckNilRule α) withConcat hnil

/-- Standard single-nonterminal context-free grammar for `dyckLanguage α` with productions
`S → ε`, `S → SS`, and `S → [a S ]a` for each `a : α`. -/
@[expose] def dyckCFG (α : Type*) [Fintype α] : ContextFreeGrammar (α ⊕ α) where
  NT := Unit
  initial := ()
  rules := dyckCFGRules α

private def evalSymbol {N : Type} : Symbol (α ⊕ α) N → RestrictedDyckMonoid α
  | .terminal x => of x
  | .nonterminal _ => 1

private def evalSentential {N : Type} (s : List (Symbol (α ⊕ α) N)) : RestrictedDyckMonoid α :=
  (s.map evalSymbol).prod

private lemma evalSentential_append {N : Type} (u v : List (Symbol (α ⊕ α) N)) :
    evalSentential (u ++ v) = evalSentential u * evalSentential v := by
  simp [evalSentential]

private lemma evalSentential_map_terminal {N : Type} (w : List (α ⊕ α)) :
    evalSentential (w.map (Symbol.terminal : α ⊕ α → Symbol (α ⊕ α) N)) = evalWord w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change evalSymbol (.terminal x) * evalSentential (w.map Symbol.terminal) = of x * evalWord w
    rw [ih]
    rfl

private lemma dyckNilRule_mem_rules [Fintype α] :
    (dyckNilRule α : ContextFreeRule (α ⊕ α) (dyckCFG α).NT) ∈ (dyckCFG α).rules := by
  dsimp only [dyckCFG, dyckCFGRules]
  exact Finset.mem_cons_self _ _

private lemma dyckConcatRule_mem_rules [Fintype α] :
    (dyckConcatRule α : ContextFreeRule (α ⊕ α) (dyckCFG α).NT) ∈ (dyckCFG α).rules := by
  dsimp only [dyckCFG, dyckCFGRules]
  exact Finset.mem_cons_of_mem (Finset.mem_cons_self _ _)

private lemma dyckWrapRule_mem_rules [Fintype α] (c : α) :
    (dyckWrapRule c : ContextFreeRule (α ⊕ α) (dyckCFG α).NT) ∈ (dyckCFG α).rules := by
  dsimp only [dyckCFG, dyckCFGRules]
  exact Finset.mem_cons_of_mem (Finset.mem_cons_of_mem
    (Finset.mem_map.mpr ⟨c, Finset.mem_univ c, rfl⟩))

private lemma evalSentential_rule_output [Fintype α]
    {r : ContextFreeRule (α ⊕ α) Unit}
    (hr : r ∈ dyckCFGRules α) : evalSentential r.output = 1 := by
  dsimp only [dyckCFGRules] at hr
  simp only [Finset.mem_cons, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and] at hr
  rcases hr with rfl | rfl | ⟨a, rfl⟩
  · rfl
  · simp [evalSentential, evalSymbol, dyckConcatRule]
  · simp [evalSentential, evalSymbol, dyckWrapRule, ← openGen_def, ← closeGen_def]

private lemma evalSentential_eq_of_derives [Fintype α]
    {u v : List (Symbol (α ⊕ α) (dyckCFG α).NT)}
    (h : (dyckCFG α).Derives u v) : evalSentential v = evalSentential u := by
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih =>
    rw [← ih]
    obtain ⟨r, hr, hrew⟩ := hbc
    obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
    have hrout : evalSentential r.output = 1 :=
      evalSentential_rule_output (r := (r : ContextFreeRule (α ⊕ α) Unit)) hr
    rw [evalSentential_append, evalSentential_append, evalSentential_append,
      evalSentential_append, hrout, mul_one]
    simp [evalSentential, evalSymbol]

private lemma derives_map_terminal_of_mem_dyckLanguage [Fintype α] :
    ∀ (n : ℕ) (w : List (α ⊕ α)), w.length ≤ n → evalWord w = 1 →
      (dyckCFG α).Derives [.nonterminal ()] (w.map Symbol.terminal) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hw
    cases w with
    | nil =>
      refine ContextFreeGrammar.Produces.single ⟨dyckNilRule α, dyckNilRule_mem_rules, ?_⟩
      exact ContextFreeRule.Rewrites.input_output
    | cons x w' =>
      obtain ⟨c, w₁, w₂, rfl, rfl, hw₁, hw₂⟩ := exists_split_of_evalWord_cons_eq_one hw
      have h₁lt : w₁.length < n :=
        lt_of_lt_of_le (by simp [List.length_append]; omega) hlen
      have h₂lt : w₂.length < n :=
        lt_of_lt_of_le (by simp [List.length_append]; omega) hlen
      have hd₁ := ih w₁.length h₁lt w₁ le_rfl hw₁
      have hd₂ := ih w₂.length h₂lt w₂ le_rfl hw₂
      have hconcat : (dyckCFG α).Produces [.nonterminal ()]
          [.nonterminal (), .nonterminal ()] :=
        ⟨dyckConcatRule α, dyckConcatRule_mem_rules, ContextFreeRule.Rewrites.input_output⟩
      have hwrap : (dyckCFG α).Produces [.nonterminal ()]
          [.terminal (.inl c), .nonterminal (), .terminal (.inr c)] :=
        ⟨dyckWrapRule c, dyckWrapRule_mem_rules c, ContextFreeRule.Rewrites.input_output⟩
      have hstep1 : (dyckCFG α).Derives [.nonterminal (), .nonterminal ()]
          ([.terminal (.inl c), .nonterminal (), .terminal (.inr c)] ++ [.nonterminal ()]) :=
        (hwrap.append_right [.nonterminal ()]).single
      have hstep2 : (dyckCFG α).Derives
          ([.terminal (.inl c), .nonterminal (), .terminal (.inr c)] ++ [.nonterminal ()])
          ([.terminal (.inl c)] ++ w₁.map Symbol.terminal ++
            [.terminal (.inr c), .nonterminal ()]) := by
        simpa [List.append_assoc] using
          (hd₁.append_left [.terminal (.inl c)]).append_right
            [.terminal (.inr c), .nonterminal ()]
      have hstep3 : (dyckCFG α).Derives
          ([.terminal (.inl c)] ++ w₁.map Symbol.terminal ++
            [.terminal (.inr c), .nonterminal ()])
          ((.inl c :: (w₁ ++ [.inr c] ++ w₂)).map Symbol.terminal) := by
        convert hd₂.append_left
          ([.terminal (.inl c)] ++ w₁.map Symbol.terminal ++ [.terminal (.inr c)]) using 1 <;>
          simp [List.append_assoc]
      exact hconcat.single.trans (hstep1.trans (hstep2.trans hstep3))

/-- `dyckCFG α` generates `dyckLanguage α` for every `[Fintype α]`. -/
theorem language_dyckCFG (α : Type*) [Fintype α] :
    (dyckCFG α).language = dyckLanguage α := by
  ext w
  rw [ContextFreeGrammar.mem_language_iff, mem_dyckLanguage_iff]
  constructor
  · intro hder
    have hs := evalSentential_eq_of_derives hder
    change evalSentential (w.map Symbol.terminal) = evalSentential [.nonterminal ()] at hs
    rw [evalSentential_map_terminal] at hs
    simpa [evalSentential, evalSymbol] using hs
  · intro hw
    exact derives_map_terminal_of_mem_dyckLanguage w.length w le_rfl hw

/-- The Dyck language `dyckLanguage α` is context-free whenever `[Finite α]`. -/
theorem isContextFree_dyckLanguage (α : Type*) [Finite α] :
    (dyckLanguage α).IsContextFree := by
  have := Fintype.ofFinite α
  exact ⟨dyckCFG α, language_dyckCFG α⟩

/-! ### Concrete positive and negative witnesses on `Unit` and `Fin 2` -/

/-- Positive witness on `Unit`: `[.inl (), .inr ()]` belongs to `dyckLanguage Unit`. -/
theorem pair_mem_dyckLanguage_unit :
    ([.inl (), .inr ()] : List (Unit ⊕ Unit)) ∈ dyckLanguage Unit := by
  rw [mem_dyckLanguage_iff, evalWord_eq_one_iff_reduceWord_eq_nil]
  rfl

/-- Positive witness on `Unit`: nested word `[.inl (), .inl (), .inr (), .inr ()]` is in
`(dyckCFG Unit).language`. -/
theorem nested_mem_dyckCFG_unit :
    ([.inl (), .inl (), .inr (), .inr ()] : List (Unit ⊕ Unit)) ∈ (dyckCFG Unit).language := by
  rw [language_dyckCFG, mem_dyckLanguage_iff, evalWord_eq_one_iff_reduceWord_eq_nil]
  rfl

/-- Negative witness on `Unit`: closing before opening is not in `dyckLanguage Unit`. -/
theorem close_open_notMem_dyckLanguage_unit :
    ([.inr (), .inl ()] : List (Unit ⊕ Unit)) ∉ dyckLanguage Unit := by
  intro h
  exact closeGen_mul_ne_one () (openGen ()) (by simpa [openGen_def, closeGen_def] using h)

/-- Negative witness on `Unit`: `openGen () ≠ closeGen ()` in `RestrictedDyckMonoid Unit`. -/
theorem openGen_ne_closeGen_unit :
    openGen () ≠ closeGen () :=
  openGen_ne_closeGen () ()

/-- Positive witness on `Fin 2`: nested distinct brackets belong to `(dyckCFG (Fin 2)).language`. -/
theorem nested_mem_dyckCFG_fin2 :
    ([.inl (0 : Fin 2), .inl 1, .inr 1, .inr 0] : List (Fin 2 ⊕ Fin 2)) ∈
      (dyckCFG (Fin 2)).language := by
  rw [language_dyckCFG, mem_dyckLanguage_iff, evalWord_eq_one_iff_reduceWord_eq_nil]
  decide

/-- Negative witness on `Fin 2`: mismatched bracket types `[.inl 0, .inr 1]` are not in
`dyckLanguage (Fin 2)`. -/
theorem mismatched_notMem_dyckLanguage_fin2 :
    ([.inl (0 : Fin 2), .inr 1] : List (Fin 2 ⊕ Fin 2)) ∉ dyckLanguage (Fin 2) := by
  rw [mem_dyckLanguage_iff, evalWord_eq_one_iff_reduceWord_eq_nil]
  decide

/-- Negative witness on `Fin 2`: crossing brackets `[.inl 0, .inl 1, .inr 0, .inr 1]` are not
in `(dyckCFG (Fin 2)).language`. -/
theorem crossing_notMem_dyckCFG_fin2 :
    ([.inl (0 : Fin 2), .inl 1, .inr 0, .inr 1] : List (Fin 2 ⊕ Fin 2)) ∉
      (dyckCFG (Fin 2)).language := by
  rw [language_dyckCFG, mem_dyckLanguage_iff, evalWord_eq_one_iff_reduceWord_eq_nil]
  decide

/-- Positive reduced-word witness on `Fin 2`: `[.inl 0, .inr 1]` is reduced. -/
theorem isReducedWord_mismatched_fin2 :
    IsReducedWord ([.inl (0 : Fin 2), .inr 1] : List (Fin 2 ⊕ Fin 2)) := by
  simp [isReducedWord_cons_cons]

/-- Negative algebraic witness on `Unit`: `closeGen () * openGen () ≠ 1`. -/
theorem closeGen_mul_openGen_ne_one_unit :
    closeGen () * openGen () ≠ (1 : RestrictedDyckMonoid Unit) :=
  closeGen_mul_ne_one () (openGen ())

/-- Negative algebraic witness on `Fin 2`: distinct opening generators are distinct. -/
theorem openGen_zero_ne_one_fin2 :
    openGen (0 : Fin 2) ≠ openGen 1 := by
  intro h
  have := openGen_injective h
  cases this

end RestrictedDyckMonoid
