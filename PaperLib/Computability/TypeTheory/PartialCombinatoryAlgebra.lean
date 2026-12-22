/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TypeTheory.CombinatoryAlgebra
public import Mathlib.Computability.PartrecCode

/-!
# Order-Theoretic Partial Combinatory Algebras, Combinatory Completeness, and $K_1$

This module develops order-theoretic partial applicative posets, applicative filters,
order-theoretic partial combinatory algebras (PCAs), single-variable and multivariable combinatory
completeness via bracket abstraction, the embedding of total combinatory algebras via discrete
posets, and Kleene's first algebra $K_1$ on $\mathbb{N}$ via `Nat.Partrec.Code`. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PartialApplicativePoset`, `PartialApplicativePoset.DiscretePoset`: partial applicative posets
  and the discrete equality order wrapper on arbitrary types.
* `PartialApplicativePoset.IsTotal`, `PartialApplicativePoset.IsDiscrete`,
  `PartialApplicativePoset.appPart`, `PartialApplicativePoset.PartLe`,
  `PartialApplicativePoset.foldlApp`: totality, discreteness, lifted partial application, the
  Kleene approximation order, and left-associated list application.
* `PartialApplicativePoset.IsApplicativeFilter`, `PartialApplicativePoset.IsAbsoluteFilter`:
  upward-closed subsets closed under defined application and absolute filters.
* `PartialCombinatoryAlgebra`, `PartialCombinatoryAlgebra.iComb`,
  `PartialCombinatoryAlgebra.ofCombinatoryAlgebra`: order-theoretic partial combinatory algebras,
  the derived identity combinator $I = (S \cdot K) \cdot K$, and the embedding of total
  combinatory algebras.
* `PartialCombinatoryAlgebra.PCATerm`, `PartialCombinatoryAlgebra.PCATerm.constSet`,
  `PartialCombinatoryAlgebra.PCATerm.freeVars`, `PartialCombinatoryAlgebra.PCATerm.eval`,
  `PartialCombinatoryAlgebra.PCATerm.abstract`: applicative terms, evaluation, and bracket
  abstraction.
* `PartialCombinatoryAlgebra.kleeneApp`, `PartialCombinatoryAlgebra.kleeneFirstPCA`: partial
  application and Kleene's first algebra $K_1$ on `DiscretePoset ℕ`.

## Main results

* `PartialApplicativePoset.appPart_mono`, `PartialApplicativePoset.foldlApp_append`,
  `PartialApplicativePoset.foldlApp_mono_head`: monotonicity of lifted application and
  associativity/monotonicity of iterated application.
* `PartialCombinatoryAlgebra.iComb_mem`, `PartialCombinatoryAlgebra.iComb_app_le`: filter
  membership and order-theoretic identity reduction $I \cdot a \le a$.
* `PartialCombinatoryAlgebra.subsingleton_iff_kComb_eq_sComb`,
  `PartialCombinatoryAlgebra.kComb_ne_sComb`: degeneracy characterization (`Subsingleton P ↔
  kComb = sComb`) and separation $K \ne S$ in nontrivial PCAs.
* `PartialCombinatoryAlgebra.PCATerm.eval_abstract_dom`,
  `PartialCombinatoryAlgebra.PCATerm.eval_abstract_app_le`,
  `PartialCombinatoryAlgebra.PCATerm.eval_abstract_mem_filter`,
  `PartialCombinatoryAlgebra.PCATerm.combinatory_completeness`: single-variable and multivariable
  combinatory completeness with filter preservation.
* `PartialCombinatoryAlgebra.kleeneFirstPCA_isDiscrete`,
  `PartialCombinatoryAlgebra.kleeneFirstPCA_isAbsolute`,
  `PartialCombinatoryAlgebra.not_isTotal_kleeneFirstPCA`,
  `PartialCombinatoryAlgebra.kleeneFirstPCA_kComb_ne_sComb`,
  `PartialCombinatoryAlgebra.exists_total_discrete_pca`,
  `PartialCombinatoryAlgebra.exists_nontotal_discrete_pca`: properties of $K_1$ and separation
  between total and strictly partial discrete PCAs.

## References

* J. van Oosten, *Realizability: An Introduction to its Categorical Side*, Studies in Logic and
  the Foundations of Mathematics 152, Elsevier, 2008, Ch. 1–2.
* H. P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, rev. ed., Studies in Logic
  and the Foundations of Mathematics 103, North-Holland, Amsterdam, 1984, ISBN 0-444-87508-5.
* P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural Numbers*,
  Studies in Logic and the Foundations of Mathematics 125, Elsevier, New York, 1989,
  ISBN 9780444872951.
* M. M. Carneiro, *Formalizing Computability Theory via Partial Recursive Functions*, ITP 2019,
  LIPIcs 141, 2019, 12:1–12:17, doi:10.4230/LIPIcs.ITP.2019.12.
* E. Engeler, *Algebras and combinators*, Algebra Universalis 13 (1981), 389–392.
* Benno van den Berg, Marcus Briet, *Arrow algebras*, arXiv:2308.14096 (2023) (source licensed
  under CC BY 4.0).

## Tags

partial combinatory algebra, partial applicative poset, applicative filter, bracket abstraction,
combinatory completeness, Kleene first algebra
-/

public section

universe u v

/-- A partial applicative poset on `P : Type u` equips a partial order with a partial operation
`app : P → P → Part P` whose domain is downward closed and whose defined values are monotone. -/
class PartialApplicativePoset (P : Type u) : Type u extends PartialOrder P where
  /-- Partial binary application on `P`. -/
  app : P → P → Part P
  /-- Downward closure of the domain of `app`. -/
  app_dom_mono : ∀ {a a' b b' : P}, a ≤ a' → b ≤ b' → (app a' b').Dom → (app a b).Dom
  /-- Monotonicity of defined outputs of `app`. -/
  app_get_le : ∀ {a a' b b' : P} (ha : a ≤ a') (hb : b ≤ b') (h' : (app a' b').Dom),
    (app a b).get (app_dom_mono ha hb h') ≤ (app a' b').get h'

namespace PartialApplicativePoset

/-- Wrapper equipping any type `α : Type u` with the discrete equality partial order `x ≤ y ↔
x = y`. -/
@[ext]
structure DiscretePoset (α : Type u) : Type u where
  /-- Constructs a `DiscretePoset α` element from a value in `α`. -/
  of ::
  /-- Extracts the underlying value from `DiscretePoset α`. -/
  val : α

namespace DiscretePoset

/-- Extracting `val` after `of` recovers the underlying element. -/
@[simp]
lemma val_of {α : Type u} (a : α) : (of a).val = a := by rfl

/-- Applying `of` to `x.val` recovers `x`. -/
@[simp]
lemma of_val {α : Type u} (x : DiscretePoset α) : of x.val = x := by rfl

/-- Equivalence between `DiscretePoset α` and `α`. -/
def equiv (α : Type u) : DiscretePoset α ≃ α :=
  ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional expansion of `DiscretePoset.equiv`. -/
lemma equiv_def (α : Type u) : equiv α = ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- Forward application of `DiscretePoset.equiv` extracts `val`. -/
@[simp, grind =]
lemma equiv_apply {α : Type u} (x : DiscretePoset α) : equiv α x = x.val := by rfl

/-- Inverse application of `DiscretePoset.equiv` wraps via `of`. -/
@[simp, grind =]
lemma equiv_symm_apply {α : Type u} (a : α) : (equiv α).symm a = of a := by rfl

/-- Discrete equality partial order on `DiscretePoset α` (`x ≤ y ↔ x = y`). -/
instance instPartialOrder {α : Type u} : PartialOrder (DiscretePoset α) where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

/-- Order characterization on `DiscretePoset α`: `x ≤ y ↔ x = y`. -/
@[simp, grind =]
lemma le_iff {α : Type u} {x y : DiscretePoset α} : x ≤ y ↔ x = y := by rfl

/-- Strict inequality never holds in `DiscretePoset α`. -/
@[simp]
lemma not_lt {α : Type u} {x y : DiscretePoset α} : ¬ x < y := by
  rw [lt_iff_le_not_ge, le_iff, le_iff]
  rintro ⟨rfl, h⟩
  exact h rfl

/-- `DiscretePoset α` inherits `Inhabited` from `α`. -/
instance instInhabited {α : Type u} [Inhabited α] : Inhabited (DiscretePoset α) :=
  ⟨of default⟩

/-- `DiscretePoset α` inherits `Nonempty` from `α`. -/
instance instNonempty {α : Type u} [Nonempty α] : Nonempty (DiscretePoset α) :=
  Nonempty.map of ‹Nonempty α›

/-- `DiscretePoset α` inherits `Nontrivial` from `α`. -/
instance instNontrivial {α : Type u} [Nontrivial α] : Nontrivial (DiscretePoset α) :=
  (equiv α).symm.injective.nontrivial

end DiscretePoset

/-- A partial applicative poset `P` is total if `app a b` is defined for all `a, b ∈ P`. -/
def IsTotal (P : Type u) [PartialApplicativePoset P] : Prop :=
  ∀ a b : P, (app a b).Dom

/-- Definitional expansion of `IsTotal`. -/
lemma isTotal_def (P : Type u) [PartialApplicativePoset P] :
    IsTotal P = ∀ a b : P, (app a b).Dom := by rfl

/-- Unfolding equivalence for `IsTotal`. -/
lemma isTotal_iff {P : Type u} [PartialApplicativePoset P] :
    IsTotal P ↔ ∀ a b : P, (app a b).Dom := by rfl

/-- A partial applicative poset `P` is discrete if `a ≤ b → a = b` for all `a, b ∈ P`. -/
def IsDiscrete (P : Type u) [PartialApplicativePoset P] : Prop :=
  ∀ a b : P, a ≤ b → a = b

/-- Definitional expansion of `IsDiscrete`. -/
lemma isDiscrete_def (P : Type u) [PartialApplicativePoset P] :
    IsDiscrete P = ∀ a b : P, a ≤ b → a = b := by rfl

/-- Unfolding equivalence for `IsDiscrete`. -/
lemma isDiscrete_iff {P : Type u} [PartialApplicativePoset P] :
    IsDiscrete P ↔ ∀ a b : P, a ≤ b → a = b := by rfl

/-- Any `PartialApplicativePoset` on `DiscretePoset α` with the discrete order is discrete. -/
theorem isDiscrete_discretePoset {α : Type u} (inst : PartialApplicativePoset (DiscretePoset α))
    (hord : inst.toPartialOrder = DiscretePoset.instPartialOrder) :
    @IsDiscrete (DiscretePoset α) inst := fun a b hab ↦ by
  change @LE.le (DiscretePoset α) inst.toPartialOrder.toLE a b at hab
  rw [hord] at hab
  exact DiscretePoset.le_iff.mp hab

section

variable {P : Type u} [PartialApplicativePoset P]

/-- Lifted partial application `x.bind fun a ↦ y.bind fun b ↦ app a b` on `Part P`. -/
def appPart (x y : Part P) : Part P :=
  x.bind fun a ↦ y.bind fun b ↦ app a b

/-- Definitional expansion of `appPart`. -/
lemma appPart_def (x y : Part P) :
    appPart x y = x.bind fun a ↦ y.bind fun b ↦ app a b := by rfl

/-- Membership characterization for lifted partial application `appPart`. -/
@[simp, grind =]
lemma mem_appPart_iff {x y : Part P} {z : P} :
    z ∈ appPart x y ↔ ∃ a ∈ x, ∃ b ∈ y, z ∈ app a b := by
  simp only [appPart_def, Part.mem_bind_iff]

/-- Definedness characterization for lifted partial application `appPart`. -/
lemma dom_appPart_iff {x y : Part P} :
    (appPart x y).Dom ↔ ∃ (hx : x.Dom) (hy : y.Dom), (app (x.get hx) (y.get hy)).Dom := by
  rw [Part.dom_iff_mem]
  simp only [mem_appPart_iff]
  refine ⟨fun ⟨_, a, ha, b, hb, hz⟩ ↦ ⟨ha.1, hb.1, ?_⟩, fun ⟨hx, hy, hxy⟩ ↦
      ⟨_, x.get hx, Part.get_mem hx, y.get hy, Part.get_mem hy, Part.get_mem hxy⟩⟩
  rw [Part.get_eq_of_mem ha ha.1, Part.get_eq_of_mem hb hb.1]
  exact hz.1

/-- Lifted partial application on two defined `Part.some` values reduces to `app`. -/
@[simp, grind =]
lemma appPart_some_some (a b : P) :
    appPart (Part.some a) (Part.some b) = app a b := by
  simp only [appPart_def, Part.bind_some]

/-- Lifted partial application with `Part.none` on the left yields `Part.none`. -/
@[simp]
lemma appPart_none_left (y : Part P) : appPart Part.none y = Part.none := by
  simp only [appPart_def, Part.bind_none]

/-- Lifted partial application with `Part.none` on the right yields `Part.none`. -/
@[simp]
lemma appPart_none_right (x : Part P) : appPart x Part.none = Part.none := by
  ext z
  simp only [mem_appPart_iff, Part.notMem_none, false_and, exists_false, and_false]

/-- Value extraction for `appPart x y` in terms of `app (x.get hx) (y.get hy)`. -/
lemma appPart_get_eq {x y : Part P} (hx : x.Dom) (hy : y.Dom)
    (hxy : (app (x.get hx) (y.get hy)).Dom) (h : (appPart x y).Dom) :
    (appPart x y).get h = (app (x.get hx) (y.get hy)).get hxy :=
  Part.get_eq_of_mem (mem_appPart_iff.mpr
    ⟨x.get hx, Part.get_mem hx, y.get hy, Part.get_mem hy, Part.get_mem hxy⟩) h

end

/-- Kleene-order inequality `PartLe x y`: whenever `y` is defined, `x` is defined and `x ≤ y`. -/
def PartLe {P : Type u} [PartialOrder P] (x y : Part P) : Prop :=
  ∀ hy : y.Dom, ∃ hx : x.Dom, x.get hx ≤ y.get hy

/-- Definitional expansion of `PartLe`. -/
lemma partLe_def {P : Type u} [PartialOrder P] (x y : Part P) :
    PartLe x y = ∀ hy : y.Dom, ∃ hx : x.Dom, x.get hx ≤ y.get hy := by rfl

/-- Unfolding equivalence for `PartLe`. -/
lemma partLe_iff {P : Type u} [PartialOrder P] {x y : Part P} :
    PartLe x y ↔ ∀ hy : y.Dom, ∃ hx : x.Dom, x.get hx ≤ y.get hy := by rfl

/-- Reflexivity of the Kleene order `PartLe`. -/
theorem partLe_refl {P : Type u} [PartialOrder P] (x : Part P) : PartLe x x :=
  fun hx ↦ ⟨hx, le_rfl⟩

/-- Transitivity of the Kleene order `PartLe`. -/
theorem partLe_trans {P : Type u} [PartialOrder P] {x y z : Part P}
    (hxy : PartLe x y) (hyz : PartLe y z) : PartLe x z := fun hz ↦ by
  obtain ⟨hy, h₂⟩ := hyz hz
  obtain ⟨hx, h₁⟩ := hxy hy
  exact ⟨hx, h₁.trans h₂⟩

/-- The Kleene order `PartLe` on defined elements coincides with the partial order on `P`. -/
@[grind =]
lemma partLe_some_some {P : Type u} [PartialOrder P] {a b : P} :
    PartLe (Part.some a) (Part.some b) ↔ a ≤ b :=
  ⟨fun h ↦ (h (Part.some_dom b)).2, fun h _ ↦ ⟨Part.some_dom a, h⟩⟩

section

variable {P : Type u} [PartialApplicativePoset P]

/-- Monotonicity of `appPart` with respect to `PartLe`. -/
theorem appPart_mono {x x' y y' : Part P} (hx : PartLe x x') (hy : PartLe y y') :
    PartLe (appPart x y) (appPart x' y') := fun h' ↦ by
  obtain ⟨hx', hy', hxy'⟩ := dom_appPart_iff.mp h'
  obtain ⟨hx₀, hlex⟩ := hx hx'
  obtain ⟨hy₀, hley⟩ := hy hy'
  have hxy₀ := app_dom_mono hlex hley hxy'
  have hdom := dom_appPart_iff.mpr ⟨hx₀, hy₀, hxy₀⟩
  refine ⟨hdom, ?_⟩
  rw [appPart_get_eq hx₀ hy₀ hxy₀ hdom, appPart_get_eq hx' hy' hxy' h']
  exact app_get_le hlex hley hxy'

/-- Left-associated partial application of `f : P` to a list of arguments `as : List P`. -/
def foldlApp : P → List P → Part P
  | f, [] => Part.some f
  | f, a :: as => (app f a).bind fun f' ↦ foldlApp f' as

/-- Base case of `foldlApp` on the empty list. -/
@[simp, grind =]
lemma foldlApp_nil (f : P) : foldlApp f [] = Part.some f := by rfl

/-- Recursive equation of `foldlApp` on `a :: as`. -/
@[simp, grind =]
lemma foldlApp_cons (f a : P) (as : List P) :
    foldlApp f (a :: as) = (app f a).bind fun f' ↦ foldlApp f' as := by rfl

/-- Concatenation associativity for `foldlApp`. -/
theorem foldlApp_append : ∀ (f : P) (as bs : List P),
    foldlApp f (as ++ bs) = (foldlApp f as).bind fun f' ↦ foldlApp f' bs
  | f, [], bs => by simp only [List.nil_append, foldlApp_nil, Part.bind_some]
  | f, a :: as, bs => by
    simp only [List.cons_append, foldlApp_cons, Part.bind_assoc]
    congr 1
    funext f'
    exact foldlApp_append f' as bs

/-- Domain and order monotonicity of `foldlApp` in the head element. -/
theorem foldlApp_mono_head :
    ∀ (as : List P) {f f' : P}, f ≤ f' → PartLe (foldlApp f as) (foldlApp f' as)
  | [], _, _, hff' => by simpa only [foldlApp_nil, partLe_some_some] using hff'
  | a :: as, f, f', hff' => fun h' ↦ by
    simp only [foldlApp_cons, Part.bind_dom] at h' ⊢
    obtain ⟨hfa', hrest'⟩ := h'
    obtain ⟨hrest, hres⟩ := foldlApp_mono_head as (app_get_le hff' le_rfl hfa') hrest'
    exact ⟨⟨app_dom_mono hff' le_rfl hfa', hrest⟩, hres⟩

/-- A subset `F ⊆ P` is an applicative filter if it is closed under defined application and
upward closed under `≤`. -/
def IsApplicativeFilter (F : Set P) : Prop :=
  (∀ {a b : P} (h : (app a b).Dom), a ∈ F → b ∈ F → (app a b).get h ∈ F) ∧
    (∀ {a b : P}, a ≤ b → a ∈ F → b ∈ F)

/-- Definitional expansion of `IsApplicativeFilter`. -/
lemma isApplicativeFilter_def (F : Set P) : IsApplicativeFilter F =
    ((∀ {a b : P} (h : (app a b).Dom), a ∈ F → b ∈ F → (app a b).get h ∈ F) ∧
      (∀ {a b : P}, a ≤ b → a ∈ F → b ∈ F)) := by rfl

/-- Unfolding equivalence for `IsApplicativeFilter`. -/
lemma isApplicativeFilter_iff {F : Set P} : IsApplicativeFilter F ↔
    (∀ {a b : P} (h : (app a b).Dom), a ∈ F → b ∈ F → (app a b).get h ∈ F) ∧
      (∀ {a b : P}, a ≤ b → a ∈ F → b ∈ F) := by rfl

/-- Closure of an applicative filter under defined binary application. -/
theorem IsApplicativeFilter.app_mem {F : Set P} (hF : IsApplicativeFilter F)
    {a b : P} (h : (app a b).Dom) (ha : a ∈ F) (hb : b ∈ F) : (app a b).get h ∈ F :=
  hF.1 h ha hb

/-- Upward closure of an applicative filter under `≤`. -/
theorem IsApplicativeFilter.mem_of_le {F : Set P} (hF : IsApplicativeFilter F)
    {a b : P} (hab : a ≤ b) (ha : a ∈ F) : b ∈ F :=
  hF.2 hab ha

/-- Closure of an applicative filter under defined lifted partial application `appPart`. -/
theorem IsApplicativeFilter.appPart_mem {F : Set P} (hF : IsApplicativeFilter F)
    {x y : Part P} (hx : x.Dom) (hy : y.Dom) (hxF : x.get hx ∈ F) (hyF : y.get hy ∈ F)
    (hxy : (appPart x y).Dom) : (appPart x y).get hxy ∈ F := by
  obtain ⟨a, ha, b, hb, hab⟩ := mem_appPart_iff.mp (Part.get_mem hxy)
  obtain rfl : a = x.get hx := (Part.get_eq_of_mem ha hx).symm
  obtain rfl : b = y.get hy := (Part.get_eq_of_mem hb hy).symm
  rw [← Part.get_eq_of_mem hab hab.1]
  exact hF.app_mem hab.1 hxF hyF

/-- Closure of an applicative filter under defined iterated list application `foldlApp`. -/
theorem IsApplicativeFilter.foldlApp_mem {F : Set P} (hF : IsApplicativeFilter F) :
    ∀ {f : P} {as : List P}, f ∈ F → (∀ a ∈ as, a ∈ F) →
      ∀ h : (foldlApp f as).Dom, (foldlApp f as).get h ∈ F
  | _, [], hf, _, _ => hf
  | f, a :: as, hf, has, h => by
    simp only [foldlApp_cons, Part.bind_dom] at h
    obtain ⟨hfa, hrest⟩ := h
    exact hF.foldlApp_mem (hF.app_mem hfa hf (has a List.mem_cons_self))
      (fun b hb ↦ has b (List.mem_cons_of_mem a hb)) hrest

/-- The universal subset `Set.univ` is an applicative filter. -/
theorem isApplicativeFilter_univ : IsApplicativeFilter (Set.univ : Set P) :=
  ⟨fun _ _ _ ↦ Set.mem_univ _, fun _ _ ↦ Set.mem_univ _⟩

end

/-- A filter `F ⊆ P` is absolute if it equals `Set.univ`. -/
def IsAbsoluteFilter {P : Type u} (F : Set P) : Prop :=
  F = Set.univ

/-- Definitional expansion of `IsAbsoluteFilter`. -/
lemma isAbsoluteFilter_def {P : Type u} (F : Set P) :
    IsAbsoluteFilter F = (F = Set.univ) := by rfl

/-- Unfolding equivalence for `IsAbsoluteFilter`. -/
@[simp, grind =]
lemma isAbsoluteFilter_iff {P : Type u} {F : Set P} :
    IsAbsoluteFilter F ↔ F = Set.univ := by rfl

/-- `Set.univ` is an absolute filter. -/
theorem isAbsoluteFilter_univ {P : Type u} : IsAbsoluteFilter (Set.univ : Set P) :=
  isAbsoluteFilter_iff.mpr rfl

end PartialApplicativePoset

open PartialApplicativePoset

/-- An order-theoretic partial combinatory algebra (PCA) on `P : Type u` extends a partial
applicative poset with an applicative filter `filter ⊆ P` and distinguished combinators `kComb,
sComb ∈ filter` satisfying the $K$ and $S$ reduction axioms. Note that `kComb_app` enforces
strict equality $(K a) b = a$ (rather than $\le a$), which rules out constant-$\bot$ models
and yields the degeneracy characterization `Subsingleton P ↔ kComb = sComb`. -/
class PartialCombinatoryAlgebra (P : Type u) : Type u extends PartialApplicativePoset P where
  /-- The distinguished applicative filter of the PCA. -/
  filter : Set P
  /-- Proof that `filter` is an applicative filter. -/
  isFilter : IsApplicativeFilter filter
  /-- The constant combinator $K \in P$. -/
  kComb : P
  /-- The substitution combinator $S \in P$. -/
  sComb : P
  /-- Membership of $K$ in `filter`. -/
  kComb_mem : kComb ∈ filter
  /-- Membership of $S$ in `filter`. -/
  sComb_mem : sComb ∈ filter
  /-- Total unary definedness $K a \downarrow$. -/
  kComb_dom₁ : ∀ a : P, (app kComb a).Dom
  /-- Total binary definedness $(K a) b \downarrow$. -/
  kComb_dom₂ : ∀ a b : P, (app ((app kComb a).get (kComb_dom₁ a)) b).Dom
  /-- Strict reduction law $(K a) b = a$ (stronger than $\le a$; needed for $K \ne S$). -/
  kComb_app : ∀ a b : P, (app ((app kComb a).get (kComb_dom₁ a)) b).get (kComb_dom₂ a b) = a
  /-- Total unary definedness $S a \downarrow$. -/
  sComb_dom₁ : ∀ a : P, (app sComb a).Dom
  /-- Total binary definedness $(S a) b \downarrow$. -/
  sComb_dom₂ : ∀ a b : P, (app ((app sComb a).get (sComb_dom₁ a)) b).Dom
  /-- Conditional ternary definedness of $S$. -/
  sComb_app_dom : ∀ {a b c : P} (hac : (app a c).Dom) (hbc : (app b c).Dom),
    (app ((app a c).get hac) ((app b c).get hbc)).Dom →
    (app ((app ((app sComb a).get (sComb_dom₁ a)) b).get (sComb_dom₂ a b)) c).Dom
  /-- Order-theoretic reduction law $((S a) b) c \le (a c)(b c)$ when defined. -/
  sComb_app_le : ∀ {a b c : P} (hac : (app a c).Dom) (hbc : (app b c).Dom)
    (habc : (app ((app a c).get hac) ((app b c).get hbc)).Dom),
    (app ((app ((app sComb a).get (sComb_dom₁ a)) b).get (sComb_dom₂ a b)) c).get
      (sComb_app_dom hac hbc habc) ≤ (app ((app a c).get hac) ((app b c).get hbc)).get habc

namespace PartialCombinatoryAlgebra

section DerivedIdentityAndDegeneracy

variable {P : Type u} [PartialCombinatoryAlgebra P]

/-- Every partial combinatory algebra is nonempty, witnessed by `kComb`. -/
instance instNonempty {Q : Type u} [PartialCombinatoryAlgebra Q] : Nonempty Q :=
  ⟨kComb⟩

/-- The derived identity combinator $I = (S K) K \in P$. -/
def iComb : P :=
  (app ((app (sComb : P) kComb).get (sComb_dom₁ kComb)) kComb).get (sComb_dom₂ kComb kComb)

/-- Definitional expansion of `iComb`. -/
lemma iComb_def : (iComb : P) = (app ((app (sComb : P) kComb).get
    (sComb_dom₁ kComb)) kComb).get (sComb_dom₂ kComb kComb) := by rfl

/-- The derived identity combinator `iComb` belongs to the distinguished filter. -/
theorem iComb_mem : (iComb : P) ∈ (filter : Set P) :=
  isFilter.app_mem (sComb_dom₂ kComb kComb)
    (isFilter.app_mem (sComb_dom₁ kComb) sComb_mem kComb_mem) kComb_mem

/-- Total unary definedness $I a \downarrow$ for every $a \in P$. -/
theorem iComb_dom (a : P) : (app (iComb : P) a).Dom :=
  sComb_app_dom (kComb_dom₁ a) (kComb_dom₁ a)
    (kComb_dom₂ a ((app (kComb : P) a).get (kComb_dom₁ a)))

/-- Order-theoretic identity law $I a \le a$ for every $a \in P$. -/
theorem iComb_app_le (a : P) : (app (iComb : P) a).get (iComb_dom a) ≤ a := by
  have hle := sComb_app_le (kComb_dom₁ a) (kComb_dom₁ a)
    (kComb_dom₂ a ((app (kComb : P) a).get (kComb_dom₁ a)))
  rwa [kComb_app] at hle

/-- Degeneracy characterization for any PCA `P`: `P` has at most one element iff $K = S$. -/
theorem subsingleton_iff_kComb_eq_sComb : Subsingleton P ↔ (kComb : P) = sComb := by
  refine ⟨fun h ↦ h.elim kComb sComb, fun hKS ↦ ⟨fun x y ↦ ?_⟩⟩
  -- Step 1: Under `K = S`, `I = (K K) K = K`, so `K b = I b ≤ b` for every `b : P`.
  have hik : (iComb : P) = kComb := by
    have h1 := Part.get_eq_get_of_eq (app (sComb : P) kComb) (sComb_dom₁ kComb) (by rw [← hKS])
    have hm : (iComb : P) ∈ app ((app (kComb : P) kComb).get (kComb_dom₁ kComb)) kComb := by
      rw [← h1]
      exact Part.get_mem (sComb_dom₂ kComb kComb)
    exact (Part.get_eq_of_mem hm (kComb_dom₂ kComb kComb)).symm.trans (kComb_app kComb kComb)
  have hu_le : ∀ b : P, (app (kComb : P) b).get (kComb_dom₁ b) ≤ b := fun b ↦ by
    have hm : (app (iComb : P) b).get (iComb_dom b) ∈ app (kComb : P) b := by
      rw [← hik]
      exact Part.get_mem (iComb_dom b)
    simpa [Part.get_eq_of_mem hm (kComb_dom₁ b)] using iComb_app_le b
  -- Step 2: Set `uk = K K`; monotonicity from `uk ≤ K` forces `K ≤ K b` and hence `uk = K`.
  let uk : P := (app (kComb : P) kComb).get (kComb_dom₁ kComb)
  have hk_le : ∀ b : P, (kComb : P) ≤ (app (kComb : P) b).get (kComb_dom₁ b) := fun b ↦ by
    have hle := app_get_le (hu_le kComb) (le_refl b) (kComb_dom₁ b)
    rwa [Part.get_eq_of_mem (Part.get_mem (kComb_dom₂ kComb b)), kComb_app] at hle
  have huk : uk = kComb := le_antisymm (hu_le kComb) (hk_le kComb)
  -- Step 3: Conclude every `b : P` equals `K` via `(K b) K = b` and `uk = K`.
  have hall : ∀ b : P, b = kComb := fun b ↦ by
    have hmk : (kComb : P) ∈ app uk b := by
      have hm := Part.get_mem (kComb_dom₂ kComb b)
      rwa [kComb_app] at hm
    have hub : (app (kComb : P) b).get (kComb_dom₁ b) = kComb :=
      Part.get_eq_of_mem (huk ▸ hmk) (kComb_dom₁ b)
    have hmb : b ∈ app (kComb : P) kComb := by
      have hm := Part.get_mem (kComb_dom₂ b kComb)
      rwa [kComb_app, hub] at hm
    exact (Part.get_eq_of_mem hmb (kComb_dom₁ kComb)).symm.trans huk
  exact (hall x).trans (hall y).symm

/-- In any nontrivial partial combinatory algebra `P`, $K$ and $S$ are distinct. -/
theorem kComb_ne_sComb [Nontrivial P] : (kComb : P) ≠ sComb := fun hKS ↦
  @false_of_nontrivial_of_subsingleton P inferInstance
    (subsingleton_iff_kComb_eq_sComb.mpr hKS)

end DerivedIdentityAndDegeneracy

section TotalBridge

/-- Canonical partial combinatory algebra induced on `DiscretePoset A` by a total
`CombinatoryAlgebra A`, with total application and absolute filter `Set.univ`. -/
@[instance_reducible]
instance ofCombinatoryAlgebra (A : Type u) [CombinatoryAlgebra A] :
    PartialCombinatoryAlgebra (DiscretePoset A) :=
  let pa : PartialApplicativePoset (DiscretePoset A) :=
    { app := fun x y ↦ Part.some (DiscretePoset.of (x.val * y.val))
      app_dom_mono := fun _ _ _ ↦ trivial
      app_get_le := fun ha hb _ ↦ by
        obtain rfl := DiscretePoset.le_iff.mp ha
        obtain rfl := DiscretePoset.le_iff.mp hb
        exact le_rfl }
  { toPartialApplicativePoset := pa
    filter := Set.univ
    isFilter := @isApplicativeFilter_univ _ pa
    kComb := DiscretePoset.of CombinatoryAlgebra.kComb
    sComb := DiscretePoset.of CombinatoryAlgebra.sComb
    kComb_mem := Set.mem_univ _
    sComb_mem := Set.mem_univ _
    kComb_dom₁ := fun _ ↦ trivial
    kComb_dom₂ := fun _ _ ↦ trivial
    kComb_app := fun a b ↦ DiscretePoset.ext (CombinatoryAlgebra.kComb_mul_mul a.val b.val)
    sComb_dom₁ := fun _ ↦ trivial
    sComb_dom₂ := fun _ _ ↦ trivial
    sComb_app_dom := fun _ _ _ ↦ trivial
    sComb_app_le := fun _ _ _ ↦
      DiscretePoset.le_iff.mpr (DiscretePoset.ext (CombinatoryAlgebra.sComb_mul_mul_mul _ _ _)) }

/-- Partial application in `ofCombinatoryAlgebra A` evaluates to `Part.some` of multiplication. -/
@[simp, grind =]
lemma ofCombinatoryAlgebra_app (A : Type u) [CombinatoryAlgebra A]
    (x y : DiscretePoset A) : app x y = Part.some (DiscretePoset.of (x.val * y.val)) := by rfl

/-- The PCA `ofCombinatoryAlgebra A` induced by a total combinatory algebra is total. -/
theorem ofCombinatoryAlgebra_isTotal (A : Type u) [CombinatoryAlgebra A] :
    IsTotal (DiscretePoset A) := fun _ _ ↦ trivial

/-- The PCA `ofCombinatoryAlgebra A` induced by a total combinatory algebra is discrete. -/
theorem ofCombinatoryAlgebra_isDiscrete (A : Type u) [CombinatoryAlgebra A] :
    IsDiscrete (DiscretePoset A) := isDiscrete_discretePoset _ rfl

/-- The distinguished filter of `ofCombinatoryAlgebra A` is absolute (`Set.univ`). -/
theorem ofCombinatoryAlgebra_isAbsoluteFilter (A : Type u) [CombinatoryAlgebra A] :
    IsAbsoluteFilter (filter : Set (DiscretePoset A)) :=
  isAbsoluteFilter_iff.mpr rfl

end TotalBridge

section TermsAndCompleteness

/-- Applicative terms over a PCA carrier `P : Type u` with variable symbols `V : Type v`. -/
inductive PCATerm (P : Type u) (V : Type v) : Type (max u v)
  /-- A constant element of `P`. -/
  | const : P → PCATerm P V
  /-- A variable indexed by `V`. -/
  | var : V → PCATerm P V
  /-- Formal binary application `s · t`. -/
  | app : PCATerm P V → PCATerm P V → PCATerm P V

namespace PCATerm

section

variable {P : Type u} {V : Type v}

/-- Set of constants from `P` occurring in a `PCATerm P V`. -/
def constSet : PCATerm P V → Set P
  | .const p => {p}
  | .var _ => ∅
  | .app s t => s.constSet ∪ t.constSet

/-- Constant set of a `const` term. -/
@[simp, grind =]
lemma constSet_const (p : P) : (const p : PCATerm P V).constSet = {p} := by rfl

/-- Constant set of a `var` term. -/
@[simp, grind =]
lemma constSet_var (v : V) : (var v : PCATerm P V).constSet = ∅ := by rfl

/-- Constant set of an `app` term. -/
@[simp, grind =]
lemma constSet_app (s t : PCATerm P V) :
    (app s t).constSet = s.constSet ∪ t.constSet := by rfl

/-- Set of free variables in `V` occurring in a `PCATerm P V`. -/
def freeVars : PCATerm P V → Set V
  | .const _ => ∅
  | .var v => {v}
  | .app s t => s.freeVars ∪ t.freeVars

/-- Free variables of a `const` term. -/
@[simp, grind =]
lemma freeVars_const (p : P) : (const p : PCATerm P V).freeVars = ∅ := by rfl

/-- Free variables of a `var` term. -/
@[simp, grind =]
lemma freeVars_var (v : V) : (var v : PCATerm P V).freeVars = {v} := by rfl

/-- Free variables of an `app` term. -/
@[simp, grind =]
lemma freeVars_app (s t : PCATerm P V) :
    (app s t).freeVars = s.freeVars ∪ t.freeVars := by rfl

private def envFin [DecidableEq V] : ∀ {n : ℕ}, (Fin n → V) → (Fin n → P) → (V → P) → V → P
  | 0, _, _, ρ => ρ
  | _ + 1, xs, a, ρ =>
    envFin (xs ∘ Fin.succ) (a ∘ Fin.succ) (Function.update ρ (xs 0) (a 0))

private lemma envFin_not_mem [DecidableEq V] :
    ∀ {n : ℕ} (xs : Fin n → V) (a : Fin n → P) (ρ : V → P) {v : V},
      (∀ i, xs i ≠ v) → envFin xs a ρ v = ρ v
  | 0, _, _, _, _, _ => rfl
  | _ + 1, xs, a, ρ, v, hv => by
    change envFin (xs ∘ Fin.succ) (a ∘ Fin.succ) (Function.update ρ (xs 0) (a 0)) v = ρ v
    rw [envFin_not_mem (xs ∘ Fin.succ) (a ∘ Fin.succ) _ (fun i ↦ hv i.succ),
      Function.update_of_ne (Ne.symm (hv 0))]

private lemma envFin_apply [DecidableEq V] :
    ∀ {n : ℕ} (xs : Fin n → V), Function.Injective xs → ∀ (a : Fin n → P) (ρ : V → P)
      (i : Fin n), envFin xs a ρ (xs i) = a i
  | 0, _, _, _, _, i => Fin.elim0 i
  | _ + 1, xs, hxs, a, ρ, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change envFin (xs ∘ Fin.succ) (a ∘ Fin.succ) (Function.update ρ (xs 0) (a 0)) (xs 0) = a 0
      rw [envFin_not_mem (xs ∘ Fin.succ) (a ∘ Fin.succ) _ (fun j ↦ hxs.ne (Fin.succ_ne_zero j)),
        Function.update_self]
    · exact envFin_apply (xs ∘ Fin.succ) (hxs.comp (Fin.succ_injective _)) (a ∘ Fin.succ) _ j

end

section

variable {P : Type u} {V : Type v} [PartialApplicativePoset P]

/-- Partial evaluation of `PCATerm P V` in a `PartialApplicativePoset P` under `ρ : V → P`. -/
def eval (ρ : V → P) : PCATerm P V → Part P
  | .const p => Part.some p
  | .var v => Part.some (ρ v)
  | .app s t => appPart (s.eval ρ) (t.eval ρ)

/-- Evaluation of a `const` term under `ρ`. -/
@[simp, grind =]
lemma eval_const (ρ : V → P) (p : P) :
    (const p : PCATerm P V).eval ρ = Part.some p := by rfl

/-- Evaluation of a `var` term under `ρ`. -/
@[simp, grind =]
lemma eval_var (ρ : V → P) (v : V) :
    (var v : PCATerm P V).eval ρ = Part.some (ρ v) := by rfl

/-- Evaluation of an `app` term under `ρ`. -/
@[simp, grind =]
lemma eval_app (ρ : V → P) (s t : PCATerm P V) :
    (app s t).eval ρ = appPart (s.eval ρ) (t.eval ρ) := by rfl

/-- Evaluation of `PCATerm P V` depends only on `ρ` restricted to `freeVars`. -/
theorem eval_congr {ρ₁ ρ₂ : V → P} :
    ∀ (t : PCATerm P V), (∀ v ∈ t.freeVars, ρ₁ v = ρ₂ v) → t.eval ρ₁ = t.eval ρ₂
  | .const _, _ => rfl
  | .var v, h => by simp only [eval_var, h v (Set.mem_singleton v)]
  | .app s t, h => by
    simp only [eval_app]
    rw [eval_congr s (fun v hv ↦ h v (Set.mem_union_left _ hv)),
      eval_congr t (fun v hv ↦ h v (Set.mem_union_right _ hv))]

/-- Defined evaluation of a term whose constants and active variables lie in `F` stays in `F`. -/
theorem eval_mem_filter {F : Set P} (hF : IsApplicativeFilter F) (ρ : V → P) :
    ∀ (t : PCATerm P V), t.constSet ⊆ F → (∀ v ∈ t.freeVars, ρ v ∈ F) →
      ∀ h : (t.eval ρ).Dom, (t.eval ρ).get h ∈ F
  | .const p, hc, _, _ => hc (Set.mem_singleton p)
  | .var v, _, hv, _ => hv v (Set.mem_singleton v)
  | .app s t, hc, hv, h => by
    obtain ⟨hs, ht, _⟩ := dom_appPart_iff.mp h
    exact hF.appPart_mem hs ht
      (eval_mem_filter hF ρ s (fun _ hx ↦ hc (Or.inl hx)) (fun v hv' ↦ hv v (Or.inl hv')) hs)
      (eval_mem_filter hF ρ t (fun _ hx ↦ hc (Or.inr hx)) (fun v hv' ↦ hv v (Or.inr hv')) ht) h

end

section

variable {P : Type u} {V : Type v} [PartialCombinatoryAlgebra P] [DecidableEq V]

/-- Bracket abstraction $\lambda^* x.\; t$ eliminating `x : V` from `t : PCATerm P V`. -/
def abstract (x : V) : PCATerm P V → PCATerm P V
  | .var v =>
    if v = x then .app (.app (.const sComb) (.const kComb)) (.const kComb)
    else .app (.const kComb) (.var v)
  | .const p => .app (.const kComb) (.const p)
  | .app s t => .app (.app (.const sComb) (s.abstract x)) (t.abstract x)

/-- Bracket abstraction of the abstracted variable `x` yields `(S · K) · K`. -/
@[simp, grind =]
lemma abstract_var_self (x : V) : (var x : PCATerm P V).abstract x =
    .app (.app (.const sComb) (.const kComb)) (.const kComb) := by
  simp only [abstract, ↓reduceIte]

/-- Bracket abstraction of a distinct variable `v ≠ x` yields `K · v`. -/
@[simp, grind =]
lemma abstract_var_of_ne {x v : V} (h : v ≠ x) :
    (var v : PCATerm P V).abstract x = .app (.const kComb) (.var v) := by
  simp only [abstract, h, ↓reduceIte]

/-- Bracket abstraction of a constant `p` yields `K · p`. -/
@[simp, grind =]
lemma abstract_const (x : V) (p : P) :
    (const p : PCATerm P V).abstract x = .app (.const kComb) (.const p) := by rfl

/-- Bracket abstraction of an application `s · t` yields `(S · λ* x. s) · (λ* x. t)`. -/
@[simp, grind =]
lemma abstract_app (x : V) (s t : PCATerm P V) :
    (app s t).abstract x = .app (.app (.const sComb) (s.abstract x)) (t.abstract x) := by rfl

/-- Bracket abstraction eliminates `x` from `freeVars`. -/
theorem freeVars_abstract (x : V) : ∀ t : PCATerm P V, (t.abstract x).freeVars ⊆ t.freeVars \ {x}
  | .var v => by by_cases hv : v = x <;> simp [hv]
  | .const _ => by simp only [abstract_const, freeVars_app, freeVars_const, Set.empty_union,
    Set.empty_sdiff, Set.Subset.rfl]
  | .app s t => fun v hv ↦ by
    simp only [abstract_app, freeVars_app, freeVars_const, Set.empty_union, Set.mem_union] at hv
    rcases hv with h | h
    · exact ⟨Set.mem_union_left _ (freeVars_abstract x s h).1, (freeVars_abstract x s h).2⟩
    · exact ⟨Set.mem_union_right _ (freeVars_abstract x t h).1, (freeVars_abstract x t h).2⟩

/-- Constants introduced by bracket abstraction lie in `t.constSet ∪ {kComb, sComb}`. -/
theorem constSet_abstract (x : V) :
    ∀ t : PCATerm P V, (t.abstract x).constSet ⊆ t.constSet ∪ {kComb, sComb}
  | .var v => fun _ hc ↦ by
    by_cases hv : v = x
    · subst hv
      simp only [abstract_var_self, constSet_app, constSet_const, Set.mem_union,
        Set.mem_singleton_iff] at hc
      rcases hc with (rfl | rfl) | rfl <;> simp
    · simp only [abstract_var_of_ne hv, constSet_app, constSet_const, constSet_var,
        Set.union_empty, Set.mem_singleton_iff] at hc
      subst hc
      simp
  | .const p => fun _ hc ↦ by
    simp only [abstract_const, constSet_app, constSet_const, Set.mem_union,
      Set.mem_singleton_iff] at hc ⊢
    rcases hc with rfl | rfl <;> simp
  | .app s t => fun _ hc ↦ by
    simp only [abstract_app, constSet_app, constSet_const, Set.mem_union] at hc ⊢
    rcases hc with (rfl | h) | h
    · exact Or.inr (Or.inr rfl)
    · rcases constSet_abstract x s h with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr h'
    · rcases constSet_abstract x t h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'

/-- Evaluating `t.abstract x` under any total assignment `ρ : V → P` is always defined. -/
theorem eval_abstract_dom (x : V) : ∀ (t : PCATerm P V) (ρ : V → P), ((t.abstract x).eval ρ).Dom
  | .var v, ρ => by
    by_cases hv : v = x
    · subst hv
      simp only [abstract_var_self, eval_app, eval_const, appPart_some_some]
      exact dom_appPart_iff.mpr ⟨sComb_dom₁ kComb, Part.some_dom kComb, sComb_dom₂ kComb kComb⟩
    · simp only [abstract_var_of_ne hv, eval_app, eval_const, eval_var, appPart_some_some]
      exact kComb_dom₁ (ρ v)
  | .const p, _ => by
    simp only [abstract_const, eval_app, eval_const, appPart_some_some]
    exact kComb_dom₁ p
  | .app s t, ρ => by
    have hs := eval_abstract_dom x s ρ
    have ht := eval_abstract_dom x t ρ
    simp only [abstract_app, eval_app, eval_const]
    refine dom_appPart_iff.mpr
      ⟨dom_appPart_iff.mpr ⟨Part.some_dom sComb, hs, sComb_dom₁ _⟩, ht, ?_⟩
    rw [appPart_get_eq (Part.some_dom sComb) hs (sComb_dom₁ _)]
    exact sComb_dom₂ _ _

private lemma partLe_app_of_eq {u b v : P} {x : Part P} (hmem : u ∈ x)
    (hd : (PartialApplicativePoset.app u b).Dom)
    (hle : (PartialApplicativePoset.app u b).get hd ≤ v) :
    PartLe (PartialApplicativePoset.app (x.get hmem.1) b) (Part.some v) := fun _ ↦ by
  have hm : (PartialApplicativePoset.app u b).get hd ∈
      PartialApplicativePoset.app (x.get hmem.1) b := by
    rw [Part.get_eq_of_mem hmem hmem.1]
    exact Part.get_mem hd
  refine ⟨hm.1, ?_⟩
  rwa [Part.get_eq_of_mem hm hm.1]

private lemma eval_abstract_app_aux (x : V) (t : PCATerm P V) (ρ : V → P) (b : P)
    (ht : (t.eval (Function.update ρ x b)).Dom) :
    PartLe (PartialApplicativePoset.app
        (((t.abstract x).eval ρ).get (eval_abstract_dom x t ρ)) b)
      (t.eval (Function.update ρ x b)) := by
  induction t with
  | var v =>
    by_cases hv : v = x
    · subst hv
      have h1 : (PartialApplicativePoset.app (sComb : P) kComb).get (sComb_dom₁ kComb) ∈
          appPart (Part.some sComb) (Part.some kComb) := by
        rw [appPart_some_some]
        exact Part.get_mem (sComb_dom₁ kComb)
      have hm : (iComb : P) ∈ ((var v : PCATerm P V).abstract v).eval ρ := by
        rw [abstract_var_self, eval_app, eval_app, eval_const]
        exact mem_appPart_iff.mpr
          ⟨_, h1, kComb, Part.mem_some _, Part.get_mem (sComb_dom₂ kComb kComb)⟩
      simpa only [eval_var, Function.update_self] using
        partLe_app_of_eq hm (iComb_dom b) (iComb_app_le b)
    · have hm : (PartialApplicativePoset.app kComb (ρ v)).get (kComb_dom₁ (ρ v)) ∈
          ((var v : PCATerm P V).abstract x).eval ρ := by
        simp only [abstract_var_of_ne hv, eval_app, eval_const, eval_var, appPart_some_some]
        exact Part.get_mem (kComb_dom₁ (ρ v))
      simpa only [eval_var, Function.update_of_ne hv] using
        partLe_app_of_eq hm (kComb_dom₂ (ρ v) b) (le_of_eq (kComb_app (ρ v) b))
  | const p =>
    have hm : (PartialApplicativePoset.app kComb p).get (kComb_dom₁ p) ∈
        ((const p : PCATerm P V).abstract x).eval ρ := by
      simp only [abstract_const, eval_app, eval_const, appPart_some_some]
      exact Part.get_mem (kComb_dom₁ p)
    simpa only [eval_const] using
      partLe_app_of_eq hm (kComb_dom₂ p b) (le_of_eq (kComb_app p b))
  | app s t ihs iht =>
    obtain ⟨hs, ht', hst_app⟩ := dom_appPart_iff.mp ht
    obtain ⟨hsu, hsu_le⟩ := ihs hs hs
    obtain ⟨htu, htu_le⟩ := iht ht' ht'
    have hst_u := app_dom_mono hsu_le htu_le hst_app
    let us := ((s.abstract x).eval ρ).get (eval_abstract_dom x s ρ)
    let ut := ((t.abstract x).eval ρ).get (eval_abstract_dom x t ρ)
    have hm : (PartialApplicativePoset.app
        ((PartialApplicativePoset.app sComb us).get (sComb_dom₁ us)) ut).get
          (sComb_dom₂ us ut) ∈ ((app s t).abstract x).eval ρ := by
      simp only [abstract_app, eval_app, eval_const, mem_appPart_iff, Part.mem_some_iff,
        exists_eq_left]
      exact ⟨_, ⟨_, Part.get_mem (eval_abstract_dom x s ρ), Part.get_mem (sComb_dom₁ us)⟩,
        ut, Part.get_mem (eval_abstract_dom x t ρ), Part.get_mem (sComb_dom₂ us ut)⟩
    have hp := partLe_app_of_eq hm (sComb_app_dom hsu htu hst_u)
      ((sComb_app_le hsu htu hst_u).trans (app_get_le hsu_le htu_le hst_app))
    intro hst
    obtain ⟨hd, hle⟩ := hp (Part.some_dom _)
    exact ⟨hd, hle.trans (le_of_eq (appPart_get_eq hs ht' hst_app hst).symm)⟩

/-- Definedness part of single-variable combinatory completeness. -/
theorem eval_abstract_app_dom (x : V) (t : PCATerm P V) (ρ : V → P) (b : P)
    (ht : (t.eval (Function.update ρ x b)).Dom) :
    (PartialApplicativePoset.app (((t.abstract x).eval ρ).get (eval_abstract_dom x t ρ)) b).Dom :=
  (eval_abstract_app_aux x t ρ b ht ht).1

/-- Single-variable combinatory completeness inequality: `((t.abstract x).eval ρ) · b ≤
t.eval (Function.update ρ x b)` whenever the right-hand side is defined. -/
theorem eval_abstract_app_le (x : V) (t : PCATerm P V) (ρ : V → P) (b : P)
    (ht : (t.eval (Function.update ρ x b)).Dom) :
    (PartialApplicativePoset.app
        (((t.abstract x).eval ρ).get (eval_abstract_dom x t ρ)) b).get
        (eval_abstract_app_dom x t ρ b ht) ≤ (t.eval (Function.update ρ x b)).get ht :=
  (eval_abstract_app_aux x t ρ b ht ht).2

/-- Filter preservation for bracket abstraction. -/
theorem eval_abstract_mem_filter (x : V) (t : PCATerm P V) (ρ : V → P)
    (hc : t.constSet ⊆ filter) (hρ : ∀ v ∈ t.freeVars \ {x}, ρ v ∈ filter) :
    ((t.abstract x).eval ρ).get (eval_abstract_dom x t ρ) ∈ (filter : Set P) := by
  refine eval_mem_filter isFilter ρ (t.abstract x) ?_ ?_ (eval_abstract_dom x t ρ)
  · intro c hc'
    rcases constSet_abstract x t hc' with h | h
    · exact hc h
    · rcases h with rfl | rfl
      · exact kComb_mem
      · exact sComb_mem
  · exact fun v hv ↦ hρ v (freeVars_abstract x t hv)

private def abstractFin : ∀ {n : ℕ}, (Fin n → V) → PCATerm P V → PCATerm P V
  | 0, _, t => t
  | _ + 1, xs, t => (abstractFin (xs ∘ Fin.succ) t).abstract (xs 0)

private lemma freeVars_abstractFin : ∀ {n : ℕ} (xs : Fin n → V) (t : PCATerm P V),
    (abstractFin xs t).freeVars ⊆ t.freeVars \ Set.range xs
  | 0, _, t => by simp [abstractFin, Set.range_eq_empty]
  | _ + 1, xs, t => fun v hv ↦ by
    have hv' := freeVars_abstract (xs 0) (abstractFin (xs ∘ Fin.succ) t) hv
    simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hv'
    have hsub := freeVars_abstractFin (xs ∘ Fin.succ) t hv'.1
    refine ⟨hsub.1, ?_⟩
    rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact hv'.2 rfl
    | succ j => exact hsub.2 ⟨j, rfl⟩

private lemma constSet_abstractFin : ∀ {n : ℕ} (xs : Fin n → V) (t : PCATerm P V),
    (abstractFin xs t).constSet ⊆ t.constSet ∪ {kComb, sComb}
  | 0, _, _ => Set.subset_union_left
  | _ + 1, xs, t => fun _ hc ↦ (constSet_abstract (xs 0) _ hc).elim
    (fun h ↦ constSet_abstractFin (xs ∘ Fin.succ) t h) (fun h ↦ Set.mem_union_right _ h)

private lemma abstractFin_foldlApp :
    ∀ {n : ℕ} (xs : Fin n → V) (a : Fin n → P) (s : PCATerm P V)
      (hs : ∀ ρ', (s.eval ρ').Dom) (ρ : V → P),
      ∃ h₁ : ((abstractFin xs s).eval ρ).Dom,
        ∃ h₂ : (foldlApp (((abstractFin xs s).eval ρ).get h₁) (List.ofFn a)).Dom,
          (foldlApp (((abstractFin xs s).eval ρ).get h₁) (List.ofFn a)).get h₂ ≤
            (s.eval (envFin xs a ρ)).get (hs _)
  | 0, _, _, _, hs, ρ => ⟨hs ρ, trivial, le_rfl⟩
  | _ + 1, xs, a, s, hs, ρ => by
    obtain ⟨h_abs, h_fold, h_le⟩ :=
      abstractFin_foldlApp (xs ∘ Fin.succ) (a ∘ Fin.succ) s hs (Function.update ρ (xs 0) (a 0))
    have h₁ := eval_abstract_dom (xs 0) (abstractFin (xs ∘ Fin.succ) s) ρ
    have h_app := eval_abstract_app_dom (xs 0) (abstractFin (xs ∘ Fin.succ) s) ρ (a 0) h_abs
    obtain ⟨h_fold', h_le'⟩ := foldlApp_mono_head (List.ofFn (a ∘ Fin.succ))
      (eval_abstract_app_le (xs 0) (abstractFin (xs ∘ Fin.succ) s) ρ (a 0) h_abs) h_fold
    simp only [List.ofFn_succ]
    exact ⟨h₁, ⟨h_app, h_fold'⟩, h_le'.trans h_le⟩

end

/-- Multivariable combinatory completeness for any partial combinatory algebra `P`. -/
theorem combinatory_completeness {P : Type u} {V : Type v} [PartialCombinatoryAlgebra P]
    {n : ℕ} (xs : Fin n → V) (hxs : Function.Injective xs) (y : V) (hy : ∀ i, xs i ≠ y)
    (t : PCATerm P V) (ht : t.freeVars ⊆ Set.range xs ∪ {y}) :
    ∃ f : P, (∀ a : Fin n → P, (foldlApp f (List.ofFn a)).Dom) ∧
      (∀ (a : Fin n → P) (b : P) (ρ : V → P), (∀ i, ρ (xs i) = a i) → ρ y = b →
        ∀ (hfold : (foldlApp f (List.ofFn a)).Dom) (ht_dom : (t.eval ρ).Dom),
          ∃ happ : (PartialApplicativePoset.app ((foldlApp f (List.ofFn a)).get hfold) b).Dom,
            (PartialApplicativePoset.app ((foldlApp f (List.ofFn a)).get hfold) b).get happ ≤
              (t.eval ρ).get ht_dom) ∧ (t.constSet ⊆ filter → f ∈ filter) := by
  classical
  -- Step 1: Build the closed iterated bracket abstraction `termF` and evaluate at `ρ₀ ≡ kComb`.
  let ρ₀ : V → P := fun _ ↦ kComb
  let s := t.abstract y
  have hs : ∀ ρ', (s.eval ρ').Dom := eval_abstract_dom y t
  let termF := abstractFin xs s
  have hterm_dom : (termF.eval ρ₀).Dom := (abstractFin_foldlApp xs (fun _ ↦ kComb) s hs ρ₀).1
  let f : P := (termF.eval ρ₀).get hterm_dom
  refine ⟨f, fun a ↦ (abstractFin_foldlApp xs a s hs ρ₀).2.1, ?_, ?_⟩
  -- Step 2: Match `t.eval (Function.update (envFin xs a ρ₀) y b)` with `t.eval ρ` via congruence.
  · intro a b ρ hρx hρy hfold ht_dom
    let ρ₁ := envFin xs a ρ₀
    obtain ⟨_, _, hle_u⟩ := abstractFin_foldlApp xs a s hs ρ₀
    have heq_t : t.eval (Function.update ρ₁ y b) = t.eval ρ := by
      refine eval_congr t fun v hv ↦ ?_
      rcases ht hv with ⟨i, rfl⟩ | rfl
      · dsimp only [ρ₁]
        rw [Function.update_of_ne (hy i), envFin_apply xs hxs a ρ₀ i, hρx i]
      · simp only [Function.update_self, hρy]
    have ht_dom₁ : (t.eval (Function.update ρ₁ y b)).Dom := by rwa [heq_t]
    have h_abs := eval_abstract_app_dom y t ρ₁ b ht_dom₁
    refine ⟨app_dom_mono hle_u le_rfl h_abs, (app_get_le hle_u (le_refl b) h_abs).trans
      ((eval_abstract_app_le y t ρ₁ b ht_dom₁).trans
        (le_of_eq (Part.get_eq_get_of_eq _ _ heq_t)))⟩
  -- Step 3: Filter closure holds since `termF` is closed with constants in `filter`.
  · intro hc
    refine eval_mem_filter isFilter ρ₀ termF ?_ ?_ hterm_dom
    · intro c hc'
      rcases constSet_abstractFin xs s hc' with h | h
      · rcases constSet_abstract y t h with h' | h'
        · exact hc h'
        · rcases h' with rfl | rfl
          · exact kComb_mem
          · exact sComb_mem
      · rcases h with rfl | rfl
        · exact kComb_mem
        · exact sComb_mem
    · intro v hv
      exfalso
      have hv₁ := freeVars_abstractFin xs s hv
      have hv₂ := freeVars_abstract y t hv₁.1
      simp only [Set.mem_sdiff, Set.mem_singleton_iff] at hv₂
      rcases ht hv₂.1 with ⟨i, rfl⟩ | rfl
      · exact hv₁.2 ⟨i, rfl⟩
      · exact hv₂.2 rfl

end PCATerm

end TermsAndCompleteness

section KleeneFirstAlgebra

/-- Partial application on `DiscretePoset ℕ` defining Kleene's first algebra $K_1$. -/
def kleeneApp (m n : DiscretePoset ℕ) : Part (DiscretePoset ℕ) :=
  ((Denumerable.ofNat Nat.Partrec.Code m.val).eval n.val).map DiscretePoset.of

/-- Definitional expansion of `kleeneApp`. -/
lemma kleeneApp_def (m n : DiscretePoset ℕ) : kleeneApp m n =
    ((Denumerable.ofNat Nat.Partrec.Code m.val).eval n.val).map DiscretePoset.of := by rfl

private noncomputable def codeOfComp {f : ℕ → ℕ} (hf : Computable f) : Nat.Partrec.Code :=
  (Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf)).choose

private lemma eval_codeOfComp {f : ℕ → ℕ} (hf : Computable f) (a : ℕ) :
    Nat.Partrec.Code.eval (codeOfComp hf) a = Part.some (f a) :=
  congrFun (Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf)).choose_spec a

private noncomputable def kleeneKCode : Nat.Partrec.Code :=
  codeOfComp (Primrec.encode.comp Nat.Partrec.Code.primrec_const).to_comp

private noncomputable def kleeneSPhi (p : ℕ) : Part ℕ :=
  (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code p.unpair.1.unpair.1)
    p.unpair.2).bind fun x ↦
    (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code p.unpair.1.unpair.2)
      p.unpair.2).bind fun y ↦ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code x) y

private lemma partrec_kleeneSPhi : Nat.Partrec kleeneSPhi := by
  refine Partrec.nat_iff.mp ?_
  have ha : Computable fun p : ℕ ↦ p.unpair.1.unpair.1 :=
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp
  have hb : Computable fun p : ℕ ↦ p.unpair.1.unpair.2 :=
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp
  have hc : Computable fun p : ℕ ↦ p.unpair.2 := (Primrec.snd.comp Primrec.unpair).to_comp
  exact Partrec.bind (Nat.Partrec.Code.eval_part.comp ((Computable.ofNat _).comp ha) hc)
    (Partrec.bind (Nat.Partrec.Code.eval_part.comp
        ((Computable.ofNat _).comp (hb.comp Computable.fst)) (hc.comp Computable.fst))
      (Nat.Partrec.Code.eval_part.comp
        ((Computable.ofNat _).comp (Computable.snd.comp Computable.fst)) Computable.snd))

private noncomputable def kleeneSPhiCode : Nat.Partrec.Code :=
  (Nat.Partrec.Code.exists_code.mp partrec_kleeneSPhi).choose

private lemma kleeneSPhiCode_spec (p : ℕ) :
    Nat.Partrec.Code.eval kleeneSPhiCode p = kleeneSPhi p :=
  congrFun (Nat.Partrec.Code.exists_code.mp partrec_kleeneSPhi).choose_spec p

private lemma computable_encode_curry (c : Nat.Partrec.Code) :
    Computable fun p : ℕ ↦ Encodable.encode (Nat.Partrec.Code.curry c p) :=
  (Primrec.encode.comp
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.id)).to_comp

private noncomputable def kleeneSG₂Code : Nat.Partrec.Code :=
  codeOfComp (computable_encode_curry kleeneSPhiCode)

private noncomputable def kleeneSCode : Nat.Partrec.Code :=
  codeOfComp (computable_encode_curry kleeneSG₂Code)

private lemma kleeneK_mem₁ (a : DiscretePoset ℕ) :
    DiscretePoset.of (Encodable.encode (Nat.Partrec.Code.const a.val)) ∈
      kleeneApp (DiscretePoset.of (Encodable.encode kleeneKCode)) a := by
  simp only [kleeneApp_def, Denumerable.ofNat_encode, kleeneKCode, eval_codeOfComp,
    Part.map_some, Part.mem_some_iff]

private lemma kleeneS_mem₁ (a : DiscretePoset ℕ) :
    DiscretePoset.of (Encodable.encode (Nat.Partrec.Code.curry kleeneSG₂Code a.val)) ∈
      kleeneApp (DiscretePoset.of (Encodable.encode kleeneSCode)) a := by
  simp only [kleeneApp_def, Denumerable.ofNat_encode, kleeneSCode, eval_codeOfComp,
    Part.map_some, Part.mem_some_iff]

private lemma kleeneS_mem₂ (a b : DiscretePoset ℕ)
    (h : (kleeneApp (DiscretePoset.of (Encodable.encode kleeneSCode)) a).Dom) :
    DiscretePoset.of
        (Encodable.encode (Nat.Partrec.Code.curry kleeneSPhiCode (Nat.pair a.val b.val))) ∈
      kleeneApp ((kleeneApp (DiscretePoset.of (Encodable.encode kleeneSCode)) a).get h) b := by
  rw [Part.get_eq_of_mem (kleeneS_mem₁ a) h]
  simp only [kleeneApp_def, Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry,
    kleeneSG₂Code, eval_codeOfComp, Part.map_some, Part.mem_some_iff]

/-- Kleene's first partial combinatory algebra $K_1$ on `DiscretePoset ℕ`. -/
@[instance_reducible]
noncomputable def kleeneFirstPCA : PartialCombinatoryAlgebra (DiscretePoset ℕ) :=
  let pa : PartialApplicativePoset (DiscretePoset ℕ) :=
    { app := kleeneApp
      app_dom_mono := fun ha hb h' ↦ by
        obtain rfl := DiscretePoset.le_iff.mp ha
        obtain rfl := DiscretePoset.le_iff.mp hb
        exact h'
      app_get_le := fun ha hb _ ↦ by
        obtain rfl := DiscretePoset.le_iff.mp ha
        obtain rfl := DiscretePoset.le_iff.mp hb
        exact le_rfl }
  { toPartialApplicativePoset := pa
    filter := Set.univ
    isFilter := @isApplicativeFilter_univ _ pa
    kComb := DiscretePoset.of (Encodable.encode kleeneKCode)
    sComb := DiscretePoset.of (Encodable.encode kleeneSCode)
    kComb_mem := Set.mem_univ _
    sComb_mem := Set.mem_univ _
    kComb_dom₁ := fun a ↦ (kleeneK_mem₁ a).1
    kComb_dom₂ := fun a b ↦ by
      change (kleeneApp ((kleeneApp _ a).get _) b).Dom
      rw [Part.get_eq_of_mem (kleeneK_mem₁ a)]
      simp only [kleeneApp_def, Denumerable.ofNat_encode, Nat.Partrec.Code.eval_const,
        Part.map_some, Part.some_dom]
    kComb_app := fun a b ↦ by
      change (kleeneApp ((kleeneApp _ a).get _) b).get _ = a
      have hm : a ∈ kleeneApp ((kleeneApp _ a).get (kleeneK_mem₁ a).1) b := by
        rw [Part.get_eq_of_mem (kleeneK_mem₁ a)]
        simp only [kleeneApp_def, Denumerable.ofNat_encode, Nat.Partrec.Code.eval_const,
          Part.map_some, Part.mem_some_iff, DiscretePoset.of_val]
      exact Part.get_eq_of_mem hm _
    sComb_dom₁ := fun a ↦ (kleeneS_mem₁ a).1
    sComb_dom₂ := fun a b ↦ (kleeneS_mem₂ a b (kleeneS_mem₁ a).1).1
    sComb_app_dom := fun {a b c} hac hbc habc ↦ by
      change (kleeneApp ((kleeneApp ((kleeneApp _ a).get _) b).get _) c).Dom
      rw [Part.get_eq_of_mem (kleeneS_mem₂ a b _)]
      simp only [kleeneApp_def, Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry,
        kleeneSPhiCode_spec, kleeneSPhi, Nat.unpair_pair]
      exact ⟨hac, hbc, habc⟩
    sComb_app_le := fun {a b c} hac hbc habc ↦ by
      have hm : (kleeneApp ((kleeneApp a c).get hac) ((kleeneApp b c).get hbc)).get habc ∈
          kleeneApp ((kleeneApp ((kleeneApp _ a).get (kleeneS_mem₁ a).1) b).get
            (kleeneS_mem₂ a b (kleeneS_mem₁ a).1).1) c := by
        rw [Part.get_eq_of_mem (kleeneS_mem₂ a b (kleeneS_mem₁ a).1)]
        simp only [kleeneApp_def, Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry,
          kleeneSPhiCode_spec, kleeneSPhi, Nat.unpair_pair, Part.mem_map_iff, Part.mem_bind_iff]
        refine ⟨_, ⟨_, Part.get_mem (show ((Denumerable.ofNat Nat.Partrec.Code a.val).eval
          c.val).Dom from hac), _, Part.get_mem (show ((Denumerable.ofNat Nat.Partrec.Code
            b.val).eval c.val).Dom from hbc), ?_⟩, rfl⟩
        exact Part.get_mem (show ((Denumerable.ofNat Nat.Partrec.Code
          ((kleeneApp a c).get hac).val).eval ((kleeneApp b c).get hbc).val).Dom from habc)
      exact DiscretePoset.le_iff.mpr (Part.get_eq_of_mem hm _) }

/-- Partial application in `kleeneFirstPCA` coincides with `kleeneApp`. -/
@[simp, grind =]
lemma kleeneFirstPCA_app (m n : DiscretePoset ℕ) :
    @app (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset m n = kleeneApp m n := by rfl

/-- Kleene's first algebra $K_1$ is discrete. -/
theorem kleeneFirstPCA_isDiscrete :
    @IsDiscrete (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset :=
  isDiscrete_discretePoset _ rfl

/-- The distinguished filter of Kleene's first algebra $K_1$ is absolute (`Set.univ`). -/
theorem kleeneFirstPCA_isAbsolute : IsAbsoluteFilter kleeneFirstPCA.filter :=
  isAbsoluteFilter_iff.mpr rfl

/-- Kleene's first algebra $K_1$ is strictly partial (`¬ IsTotal`), witnessed by
`Nat.Partrec.Code.rfind' (Nat.Partrec.Code.const 1)`. -/
theorem not_isTotal_kleeneFirstPCA :
    ¬ @IsTotal (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset := by
  intro htot
  let cDiv := Nat.Partrec.Code.rfind' (Nat.Partrec.Code.const 1)
  have hdom : (@app (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset
      (DiscretePoset.of (Encodable.encode cDiv))
      (DiscretePoset.of (Encodable.encode cDiv))).Dom := htot _ _
  obtain ⟨_, hy⟩ := Part.dom_iff_mem.mp (show (kleeneApp _ _).Dom from hdom)
  simp only [kleeneApp_def, Denumerable.ofNat_encode, Part.mem_map_iff, cDiv,
    Nat.Partrec.Code.eval, Nat.unpaired, Nat.Partrec.Code.eval_const] at hy
  rcases hy with ⟨_, ⟨n, ⟨h1, _⟩, _⟩, _⟩
  obtain ⟨m, hm⟩ := Part.dom_iff_mem.mp h1
  have hspec := Nat.rfind_spec hm
  simp only [Part.map_eq_map, Part.map_some, one_ne_zero, decide_false, Part.mem_some_iff,
    Bool.true_eq_false] at hspec

/-- The combinators $K$ and $S$ of Kleene's first algebra $K_1$ are distinct. -/
theorem kleeneFirstPCA_kComb_ne_sComb : kleeneFirstPCA.kComb ≠ kleeneFirstPCA.sComb :=
  @kComb_ne_sComb (DiscretePoset ℕ) kleeneFirstPCA inferInstance

open scoped EngelerBasis in
/-- Positive witness: there exists a nontrivial, total, discrete PCA with an absolute filter. -/
theorem exists_total_discrete_pca :
    ∃ (P : Type) (inst : PartialCombinatoryAlgebra P),
      Nontrivial P ∧ @IsTotal P inst.toPartialApplicativePoset ∧
        @IsDiscrete P inst.toPartialApplicativePoset ∧ IsAbsoluteFilter inst.filter :=
  ⟨DiscretePoset (Set (EngelerBasis ℕ)), ofCombinatoryAlgebra _, inferInstance,
    ofCombinatoryAlgebra_isTotal _, ofCombinatoryAlgebra_isDiscrete _,
    ofCombinatoryAlgebra_isAbsoluteFilter _⟩

/-- Negative witness: there exists a nontrivial, discrete PCA with absolute filter that is not
total (`kleeneFirstPCA`). -/
theorem exists_nontotal_discrete_pca :
    ∃ (P : Type) (inst : PartialCombinatoryAlgebra P),
      Nontrivial P ∧ ¬ @IsTotal P inst.toPartialApplicativePoset ∧
        @IsDiscrete P inst.toPartialApplicativePoset ∧ IsAbsoluteFilter inst.filter :=
  ⟨DiscretePoset ℕ, kleeneFirstPCA, inferInstance, not_isTotal_kleeneFirstPCA,
    kleeneFirstPCA_isDiscrete, kleeneFirstPCA_isAbsolute⟩

end KleeneFirstAlgebra

end PartialCombinatoryAlgebra
