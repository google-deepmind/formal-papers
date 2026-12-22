/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.ModelTheory.ElementaryMaps
public import PaperLib.Order.BooleanAlgebra.Atomic

/-!
# First-Order Language of Boolean Algebras and Tarski's Atomic Theorem

This module defines the first-order language of Boolean algebras, proves the Givant–Halmos
characterization of atomic Boolean algebras, and establishes Tarski's Ehrenfeucht–Fraïssé
back-and-forth theorem for atomic Boolean algebras, yielding elementary embeddings and elementary
equivalence criteria in terms of atom counts. All results are proved under standard Lean axioms.

## Main definitions

- `FirstOrder.BooleanAlgebraFunc`, `FirstOrder.Language.booleanAlgebra`: the algebraic first-order
  signature `(⊥, ⊤, ᶜ, ⊓, ⊔)` of Boolean algebras.
- `FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra`,
  `FirstOrder.BooleanAlgebra.compatibleBooleanAlgebraOfBooleanAlgebra`: compatibility between a
  `BooleanAlgebra` instance and a `FirstOrder.Language.booleanAlgebra.Structure` instance.
- `FirstOrder.BooleanAlgebra.botTerm`, `FirstOrder.BooleanAlgebra.topTerm`,
  `FirstOrder.BooleanAlgebra.complTerm`, `FirstOrder.BooleanAlgebra.infTerm`,
  `FirstOrder.BooleanAlgebra.supTerm`, `FirstOrder.BooleanAlgebra.leFormula`: term and order
  constructors in `FirstOrder.Language.booleanAlgebra`.
- `FirstOrder.BooleanAlgebra.languageHomOfBoundedLatticeHom`,
  `FirstOrder.BooleanAlgebra.languageEquivOfOrderIso`: first-order homomorphisms and isomorphisms
  induced by bounded lattice homomorphisms and order isomorphisms.
- `FirstOrder.BooleanAlgebra.termMinterms`, `FirstOrder.BooleanAlgebra.quantifierDepth`:
  canonical minterm DNF index sets for terms and quantifier depth of bounded formulas.
- `BooleanAlgebra.atomCount`, `BooleanAlgebra.MintermAtomEquiv`: extended-natural atom count
  below an element and Tarski's `k`-step truncated atom-count equivalence on tuples.
- `BooleanAlgebra.elementaryEmbeddingOfAtomCountEq`,
  `BooleanAlgebra.elementaryEmbeddingOfMapIsAtom`,
  `BooleanAlgebra.elementaryEmbeddingOfAtomCountLeIff`, `BooleanAlgebra.atomSetHom`,
  `BooleanAlgebra.atomSetElementaryEmbedding`: elementary embeddings constructed from atom-count
  preservation and the canonical embedding into the power set of atoms.

## Main results

- `FirstOrder.BooleanAlgebra.card_booleanAlgebra`: the symbol set of
  `FirstOrder.Language.booleanAlgebra` has cardinality `5`.
- `FirstOrder.BooleanAlgebra.realize_term_eq_sup_minterm`,
  `FirstOrder.BooleanAlgebra.exists_finset_realize_eq_sup_minterm`: universal disjunctive normal
  form for Boolean algebra terms over minterms.
- `BooleanAlgebra.isAtomic_tfae`, `BooleanAlgebra.isLUB_atoms_le`,
  `BooleanAlgebra.isLUB_atoms_top`: Givant–Halmos characterizations of atomic Boolean
  algebras via least upper bounds of atoms.
- `BooleanAlgebra.exists_le_atomCount_eq`, `BooleanAlgebra.exists_split_of_atomCount_add`,
  `BooleanAlgebra.atomCount_map_eq_of_map_isAtom`: extended-natural atom splitting and
  preservation under atom-preserving bounded lattice homomorphisms.
- `BooleanAlgebra.exists_snoc_mintermAtomEquiv`,
  `BooleanAlgebra.realize_boundedFormula_iff_of_mintermAtomEquiv`: Tarski's back-and-forth
  extension lemma and invariance of bounded formulas of quantifier depth at most `k`.
- `BooleanAlgebra.elementarilyEquivalent_of_atomCount_top_eq`: Tarski's elementary equivalence
  criterion for atomic Boolean algebras in terms of `BooleanAlgebra.atomCount ⊤`.

## References

* S. Givant and P. Halmos, *Introduction to Boolean Algebras*, Undergraduate Texts in Mathematics,
  Springer, New York, 2009, doi:10.1007/978-0-387-68436-9.
* W. Hodges, *A Shorter Model Theory*, Cambridge University Press, 1997, ISBN 0-521-58713-1.
* S. Koppelberg, *Handbook of Boolean Algebras*, North-Holland, Amsterdam, 1989.
* Paola D'Aquino, Angus Macintyre, *Commutative unital rings elementarily equivalent to
  prescribed product rings*, arXiv:2307.10465 (2023) (source licensed under CC BY 4.0).

## Tags

Boolean algebra, first-order logic, atomic Boolean algebra, Tarski, Ehrenfeucht–Fraïssé,
elementary embedding, elementary equivalence
-/

public section

open scoped FirstOrder

/-! ### First-Order Language of Boolean Algebras -/

namespace FirstOrder

/-- The function symbols for the first-order language of Boolean algebras:
bottom (`0`-ary), top (`0`-ary), complement (`1`-ary), meet (`2`-ary), and join (`2`-ary). -/
inductive BooleanAlgebraFunc : ℕ → Type
  | bot : BooleanAlgebraFunc 0
  | top : BooleanAlgebraFunc 0
  | compl : BooleanAlgebraFunc 1
  | inf : BooleanAlgebraFunc 2
  | sup : BooleanAlgebraFunc 2
  deriving DecidableEq

/-- The algebraic first-order language of Boolean algebras with operations
`(⊥, ⊤, ᶜ, ⊓, ⊔)` and no relation symbols. -/
@[expose] def Language.booleanAlgebra : Language :=
  { Functions := BooleanAlgebraFunc
    Relations := fun _ ↦ Empty }
  deriving Language.IsAlgebraic

namespace BooleanAlgebra

open BooleanAlgebraFunc Language

/-- The `0`-ary bottom function symbol in `FirstOrder.Language.booleanAlgebra`. -/
abbrev botFunc : Language.booleanAlgebra.Functions 0 := bot

/-- The `0`-ary top function symbol in `FirstOrder.Language.booleanAlgebra`. -/
abbrev topFunc : Language.booleanAlgebra.Functions 0 := top

/-- The `1`-ary complement function symbol in `FirstOrder.Language.booleanAlgebra`. -/
abbrev complFunc : Language.booleanAlgebra.Functions 1 := compl

/-- The `2`-ary meet function symbol in `FirstOrder.Language.booleanAlgebra`. -/
abbrev infFunc : Language.booleanAlgebra.Functions 2 := inf

/-- The `2`-ary join function symbol in `FirstOrder.Language.booleanAlgebra`. -/
abbrev supFunc : Language.booleanAlgebra.Functions 2 := sup

/-- Equivalence between `Language.booleanAlgebra.Symbols` and `Fin 5`. -/
private def symbolsEquivFinFive : Language.booleanAlgebra.Symbols ≃ Fin 5 where
  toFun
    | Sum.inl ⟨_, .bot⟩ => 0
    | Sum.inl ⟨_, .top⟩ => 1
    | Sum.inl ⟨_, .compl⟩ => 2
    | Sum.inl ⟨_, .inf⟩ => 3
    | Sum.inl ⟨_, .sup⟩ => 4
    | Sum.inr ⟨_, r⟩ => r.elim
  invFun
    | ⟨0, _⟩ => Sum.inl ⟨0, .bot⟩
    | ⟨1, _⟩ => Sum.inl ⟨0, .top⟩
    | ⟨2, _⟩ => Sum.inl ⟨1, .compl⟩
    | ⟨3, _⟩ => Sum.inl ⟨2, .inf⟩
    | ⟨4, _⟩ => Sum.inl ⟨2, .sup⟩
  left_inv x := by
    rcases x with ⟨_, f⟩ | ⟨_, r⟩
    · cases f <;> rfl
    · exact r.elim
  right_inv i := by
    fin_cases i <;> rfl

/-- The symbol set of `Language.booleanAlgebra` is finite of cardinality `5`. -/
instance instFintypeSymbols : Fintype Language.booleanAlgebra.Symbols :=
  Fintype.ofEquiv (Fin 5)
    { toFun
        | ⟨0, _⟩ => Sum.inl ⟨0, .bot⟩
        | ⟨1, _⟩ => Sum.inl ⟨0, .top⟩
        | ⟨2, _⟩ => Sum.inl ⟨1, .compl⟩
        | ⟨3, _⟩ => Sum.inl ⟨2, .inf⟩
        | ⟨4, _⟩ => Sum.inl ⟨2, .sup⟩
      invFun
        | Sum.inl ⟨_, .bot⟩ => 0
        | Sum.inl ⟨_, .top⟩ => 1
        | Sum.inl ⟨_, .compl⟩ => 2
        | Sum.inl ⟨_, .inf⟩ => 3
        | Sum.inl ⟨_, .sup⟩ => 4
        | Sum.inr ⟨_, r⟩ => r.elim
      left_inv i := by fin_cases i <;> rfl
      right_inv x := by
        rcases x with ⟨_, f⟩ | ⟨_, r⟩
        · cases f <;> rfl
        · exact r.elim }

/-- `FirstOrder.Language.booleanAlgebra` has cardinality `5`. -/
@[simp]
theorem card_booleanAlgebra : Language.booleanAlgebra.card = 5 := by
  have hcard : Fintype.card Language.booleanAlgebra.Symbols = 5 := by
    rw [Fintype.card_congr symbolsEquivFinFive, Fintype.card_fin]
  simp [Language.card, hcard]

/-- The constant term representing `⊥`. -/
def botTerm {α : Type*} : Language.booleanAlgebra.Term α :=
  Constants.term botFunc

/-- Unfolding identity for `botTerm`. -/
theorem botTerm_def {α : Type*} :
    (botTerm : Language.booleanAlgebra.Term α) = Constants.term botFunc := by rfl

/-- The constant term representing `⊤`. -/
def topTerm {α : Type*} : Language.booleanAlgebra.Term α :=
  Constants.term topFunc

/-- Unfolding identity for `topTerm`. -/
theorem topTerm_def {α : Type*} :
    (topTerm : Language.booleanAlgebra.Term α) = Constants.term topFunc := by rfl

/-- The unary term representing the complement `tᶜ`. -/
def complTerm {α : Type*} (t : Language.booleanAlgebra.Term α) :
    Language.booleanAlgebra.Term α :=
  complFunc.apply₁ t

/-- Unfolding identity for `complTerm`. -/
theorem complTerm_def {α : Type*} (t : Language.booleanAlgebra.Term α) :
    complTerm t = complFunc.apply₁ t := by rfl

/-- The binary term representing the meet `t₁ ⊓ t₂`. -/
def infTerm {α : Type*} (t₁ t₂ : Language.booleanAlgebra.Term α) :
    Language.booleanAlgebra.Term α :=
  infFunc.apply₂ t₁ t₂

/-- Unfolding identity for `infTerm`. -/
theorem infTerm_def {α : Type*} (t₁ t₂ : Language.booleanAlgebra.Term α) :
    infTerm t₁ t₂ = infFunc.apply₂ t₁ t₂ := by rfl

/-- The binary term representing the join `t₁ ⊔ t₂`. -/
def supTerm {α : Type*} (t₁ t₂ : Language.booleanAlgebra.Term α) :
    Language.booleanAlgebra.Term α :=
  supFunc.apply₂ t₁ t₂

/-- Unfolding identity for `supTerm`. -/
theorem supTerm_def {α : Type*} (t₁ t₂ : Language.booleanAlgebra.Term α) :
    supTerm t₁ t₂ = supFunc.apply₂ t₁ t₂ := by rfl

/-- The atomic bounded formula expressing `t₁ ≤ t₂` as `t₁ ⊓ t₂ = t₁`. -/
def leFormula {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.booleanAlgebra.Term (α ⊕ Fin n)) :
    Language.booleanAlgebra.BoundedFormula α n :=
  (infTerm t₁ t₂).bdEqual t₁

/-- Unfolding identity for `leFormula`. -/
theorem leFormula_def {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.booleanAlgebra.Term (α ⊕ Fin n)) :
    leFormula t₁ t₂ = (infTerm t₁ t₂).bdEqual t₁ := by rfl

open Structure

/-- Compatibility class asserting that a `Language.booleanAlgebra.Structure` on a Boolean algebra
`B` agrees with the `BooleanAlgebra B` operations `⊥, ⊤, ᶜ, ⊓, ⊔`. -/
class CompatibleBooleanAlgebra (B : Type*) [_root_.BooleanAlgebra B]
    extends Language.booleanAlgebra.Structure B where
  /-- Interpretation of the bottom constant symbol. -/
  funMap_bot : ∀ x, funMap (botFunc : Language.booleanAlgebra.Constants) x = (⊥ : B)
  /-- Interpretation of the top constant symbol. -/
  funMap_top : ∀ x, funMap (topFunc : Language.booleanAlgebra.Constants) x = (⊤ : B)
  /-- Interpretation of the complement function symbol. -/
  funMap_compl : ∀ x, funMap complFunc x = (x 0)ᶜ
  /-- Interpretation of the meet function symbol. -/
  funMap_inf : ∀ x, funMap infFunc x = x 0 ⊓ x 1
  /-- Interpretation of the join function symbol. -/
  funMap_sup : ∀ x, funMap supFunc x = x 0 ⊔ x 1

attribute [simp] CompatibleBooleanAlgebra.funMap_bot CompatibleBooleanAlgebra.funMap_top
  CompatibleBooleanAlgebra.funMap_compl CompatibleBooleanAlgebra.funMap_inf
  CompatibleBooleanAlgebra.funMap_sup

/-- Construct a `CompatibleBooleanAlgebra B` structure from any `BooleanAlgebra B` instance.
This is a `def` rather than a global `instance` to avoid structure diamonds, following
`FirstOrder.Ring.compatibleRingOfRing`. -/
@[instance_reducible]
def compatibleBooleanAlgebraOfBooleanAlgebra (B : Type*) [_root_.BooleanAlgebra B] :
    CompatibleBooleanAlgebra B where
  funMap {n} f :=
    match n, f with
    | _, .bot => fun _ ↦ ⊥
    | _, .top => fun _ ↦ ⊤
    | _, .compl => fun x ↦ (x 0)ᶜ
    | _, .inf => fun x ↦ x 0 ⊓ x 1
    | _, .sup => fun x ↦ x 0 ⊔ x 1
  funMap_bot _ := rfl
  funMap_top _ := rfl
  funMap_compl _ := rfl
  funMap_inf _ := rfl
  funMap_sup _ := rfl

section Realize

variable {α : Type*} {B : Type*} [_root_.BooleanAlgebra B] [CompatibleBooleanAlgebra B]

@[simp]
theorem realize_botTerm (v : α → B) :
    (botTerm : Language.booleanAlgebra.Term α).realize v = ⊥ := by
  simp [botTerm_def, constantMap]

@[simp]
theorem realize_topTerm (v : α → B) :
    (topTerm : Language.booleanAlgebra.Term α).realize v = ⊤ := by
  simp [topTerm_def, constantMap]

@[simp]
theorem realize_complTerm (t : Language.booleanAlgebra.Term α) (v : α → B) :
    (complTerm t).realize v = (t.realize v)ᶜ := by
  simp [complTerm_def]

@[simp]
theorem realize_infTerm (t₁ t₂ : Language.booleanAlgebra.Term α) (v : α → B) :
    (infTerm t₁ t₂).realize v = t₁.realize v ⊓ t₂.realize v := by
  simp [infTerm_def]

@[simp]
theorem realize_supTerm (t₁ t₂ : Language.booleanAlgebra.Term α) (v : α → B) :
    (supTerm t₁ t₂).realize v = t₁.realize v ⊔ t₂.realize v := by
  simp [supTerm_def]

@[simp]
theorem realize_leFormula {n : ℕ} (t₁ t₂ : Language.booleanAlgebra.Term (α ⊕ Fin n))
    (v : α → B) (xs : Fin n → B) :
    (leFormula t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) ≤ t₂.realize (Sum.elim v xs) := by
  simp [leFormula_def, inf_eq_left]

end Realize

/-- A bounded lattice homomorphism between Boolean algebras induces a first-order homomorphism in
`Language.booleanAlgebra`. -/
def languageHomOfBoundedLatticeHom {B₁ B₂ : Type*}
    [_root_.BooleanAlgebra B₁] [_root_.BooleanAlgebra B₂]
    [CompatibleBooleanAlgebra B₁] [CompatibleBooleanAlgebra B₂]
    (f : BoundedLatticeHom B₁ B₂) : B₁ →[Language.booleanAlgebra] B₂ where
  toFun := f
  map_fun' {n} g x := by
    cases g with
    | bot => simp [CompatibleBooleanAlgebra.funMap_bot]
    | top => simp [CompatibleBooleanAlgebra.funMap_top]
    | compl => simp [CompatibleBooleanAlgebra.funMap_compl, map_compl']
    | inf => simp [CompatibleBooleanAlgebra.funMap_inf]
    | sup => simp [CompatibleBooleanAlgebra.funMap_sup]
  map_rel' {n} r := r.elim

@[simp]
theorem languageHomOfBoundedLatticeHom_apply {B₁ B₂ : Type*}
    [_root_.BooleanAlgebra B₁] [_root_.BooleanAlgebra B₂]
    [CompatibleBooleanAlgebra B₁] [CompatibleBooleanAlgebra B₂]
    (f : BoundedLatticeHom B₁ B₂) (x : B₁) :
    languageHomOfBoundedLatticeHom f x = f x := by rfl

/-- An order isomorphism between Boolean algebras induces an isomorphism of
`Language.booleanAlgebra`-structures. -/
def languageEquivOfOrderIso {B₁ B₂ : Type*}
    [_root_.BooleanAlgebra B₁] [_root_.BooleanAlgebra B₂]
    [CompatibleBooleanAlgebra B₁] [CompatibleBooleanAlgebra B₂]
    (e : B₁ ≃o B₂) : B₁ ≃[Language.booleanAlgebra] B₂ where
  toEquiv := e.toEquiv
  map_fun' {n} g x := by
    cases g with
    | bot => simp [CompatibleBooleanAlgebra.funMap_bot]
    | top => simp [CompatibleBooleanAlgebra.funMap_top]
    | compl =>
      simp only [CompatibleBooleanAlgebra.funMap_compl]
      exact map_compl' e (x 0)
    | inf => simp [CompatibleBooleanAlgebra.funMap_inf]
    | sup => simp [CompatibleBooleanAlgebra.funMap_sup]
  map_rel' {n} r := r.elim

@[simp]
theorem languageEquivOfOrderIso_apply {B₁ B₂ : Type*}
    [_root_.BooleanAlgebra B₁] [_root_.BooleanAlgebra B₂]
    [CompatibleBooleanAlgebra B₁] [CompatibleBooleanAlgebra B₂]
    (e : B₁ ≃o B₂) (x : B₁) :
    languageEquivOfOrderIso e x = e x := by rfl

@[simp]
theorem languageEquivOfOrderIso_symm_apply {B₁ B₂ : Type*}
    [_root_.BooleanAlgebra B₁] [_root_.BooleanAlgebra B₂]
    [CompatibleBooleanAlgebra B₁] [CompatibleBooleanAlgebra B₂]
    (e : B₁ ≃o B₂) (y : B₂) :
    (languageEquivOfOrderIso e).symm y = e.symm y := by rfl

/-- The finset of Boolean assignments `σ : Fin n → Bool` whose minterms appear in the universal
disjunctive normal form of a Boolean algebra term `t`. -/
def termMinterms {n : ℕ} :
    Language.booleanAlgebra.Term (Empty ⊕ Fin n) → Finset (Fin n → Bool)
  | .var (Sum.inl e) => e.elim
  | .var (Sum.inr i) => Finset.univ.filter fun σ : Fin n → Bool ↦ σ i = true
  | .func .bot _ => ∅
  | .func .top _ => Finset.univ
  | .func .compl ts => (termMinterms (ts 0))ᶜ
  | .func .inf ts => termMinterms (ts 0) ∩ termMinterms (ts 1)
  | .func .sup ts => termMinterms (ts 0) ∪ termMinterms (ts 1)

/-- Every term in `Language.booleanAlgebra` evaluates in every compatible Boolean algebra `B` to
the join of the minterms indexed by `termMinterms t`. -/
theorem realize_term_eq_sup_minterm {n : ℕ}
    (t : Language.booleanAlgebra.Term (Empty ⊕ Fin n))
    {B : Type*} [_root_.BooleanAlgebra B] [CompatibleBooleanAlgebra B]
    (v : Fin n → B) :
    t.realize (Sum.elim Empty.elim v) = (termMinterms t).sup (_root_.BooleanAlgebra.minterm v) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · simpa [termMinterms] using _root_.BooleanAlgebra.eq_sup_filter_minterm v i
  | func f ts ih =>
    cases f with
    | bot =>
      simp [termMinterms, Term.realize, CompatibleBooleanAlgebra.funMap_bot]
    | top =>
      simp [termMinterms, Term.realize, CompatibleBooleanAlgebra.funMap_top,
        _root_.BooleanAlgebra.sup_univ_minterm]
    | compl =>
      have h0 := ih 0
      have hmap := map_compl' (_root_.BooleanAlgebra.mintermDNF v) (termMinterms (ts 0))
      rw [_root_.BooleanAlgebra.mintermDNF_apply, _root_.BooleanAlgebra.mintermDNF_apply] at hmap
      simpa [termMinterms, Term.realize, CompatibleBooleanAlgebra.funMap_compl, h0] using hmap.symm
    | inf =>
      have h0 := ih 0
      have h1 := ih 1
      have hmap : _root_.BooleanAlgebra.mintermDNF v (termMinterms (ts 0) ∩ termMinterms (ts 1)) =
          _root_.BooleanAlgebra.mintermDNF v (termMinterms (ts 0)) ⊓
          _root_.BooleanAlgebra.mintermDNF v (termMinterms (ts 1)) :=
        (_root_.BooleanAlgebra.mintermDNF v).map_inf' (termMinterms (ts 0)) (termMinterms (ts 1))
      rw [_root_.BooleanAlgebra.mintermDNF_apply, _root_.BooleanAlgebra.mintermDNF_apply,
        _root_.BooleanAlgebra.mintermDNF_apply] at hmap
      simpa [termMinterms, Term.realize, CompatibleBooleanAlgebra.funMap_inf, h0, h1] using
        hmap.symm
    | sup =>
      have h0 := ih 0
      have h1 := ih 1
      have hmap : _root_.BooleanAlgebra.mintermDNF v (termMinterms (ts 0) ∪ termMinterms (ts 1)) =
          _root_.BooleanAlgebra.mintermDNF v (termMinterms (ts 0)) ⊔
          _root_.BooleanAlgebra.mintermDNF v (termMinterms (ts 1)) :=
        (_root_.BooleanAlgebra.mintermDNF v).map_sup' (termMinterms (ts 0)) (termMinterms (ts 1))
      rw [_root_.BooleanAlgebra.mintermDNF_apply, _root_.BooleanAlgebra.mintermDNF_apply,
        _root_.BooleanAlgebra.mintermDNF_apply] at hmap
      simpa [termMinterms, Term.realize, CompatibleBooleanAlgebra.funMap_sup, h0, h1] using
        hmap.symm

/-- Universal minterm representation for terms in `Language.booleanAlgebra`: there exists a single
finset of truth assignments `S` independent of the Boolean algebra `B` such that `t` realizes as
`S.sup (minterm v)` in every compatible Boolean algebra `B`. -/
theorem exists_finset_realize_eq_sup_minterm {n : ℕ}
    (t : Language.booleanAlgebra.Term (Empty ⊕ Fin n)) :
    ∃ S : Finset (Fin n → Bool),
      ∀ {B : Type*} [_root_.BooleanAlgebra B] [CompatibleBooleanAlgebra B] (v : Fin n → B),
        t.realize (Sum.elim Empty.elim v) = S.sup (_root_.BooleanAlgebra.minterm v) :=
  ⟨termMinterms t, fun v ↦ realize_term_eq_sup_minterm t v⟩

/-- Quantifier depth of a bounded formula in `Language.booleanAlgebra`. -/
def quantifierDepth {α : Type*} :
    {n : ℕ} → Language.booleanAlgebra.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel r _ => r.elim
  | _, .imp φ ψ => max (quantifierDepth φ) (quantifierDepth ψ)
  | _, .all φ => quantifierDepth φ + 1

@[simp]
theorem quantifierDepth_falsum {α : Type*} {n : ℕ} :
    quantifierDepth (.falsum : Language.booleanAlgebra.BoundedFormula α n) = 0 := by rfl

@[simp]
theorem quantifierDepth_equal {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.booleanAlgebra.Term (α ⊕ Fin n)) :
    quantifierDepth (t₁.bdEqual t₂) = 0 := by rfl

@[simp]
theorem quantifierDepth_imp {α : Type*} {n : ℕ}
    (φ ψ : Language.booleanAlgebra.BoundedFormula α n) :
    quantifierDepth (φ.imp ψ) = max (quantifierDepth φ) (quantifierDepth ψ) := by rfl

@[simp]
theorem quantifierDepth_all {α : Type*} {n : ℕ}
    (φ : Language.booleanAlgebra.BoundedFormula α (n + 1)) :
    quantifierDepth φ.all = quantifierDepth φ + 1 := by rfl

end BooleanAlgebra

end FirstOrder

/-! ### Characterization of Atomic Boolean Algebras -/

namespace BooleanAlgebra

/-- Givant–Halmos characterization of atomic Boolean algebras: a Boolean algebra `B` is atomic if
and only if every element is the least upper bound of the atoms below it, if and only if `⊤` is the
least upper bound of all atoms. -/
theorem isAtomic_tfae (B : Type*) [BooleanAlgebra B] :
    List.TFAE
      [IsAtomic B,
       ∀ b : B, IsLUB {a : B | IsAtom a ∧ a ≤ b} b,
       IsLUB {a : B | IsAtom a} (⊤ : B)] := by
  tfae_have 1 → 2 := by
    intro hAt b
    refine ⟨fun a ha ↦ ha.2, fun u hu ↦ ?_⟩
    rw [← sdiff_eq_bot_iff]
    rcases hAt.eq_bot_or_exists_atom_le (b \ u) with hbot | ⟨a, ha, habu⟩
    · exact hbot
    · exfalso
      have hab : a ≤ b := habu.trans sdiff_le
      have hau : a ≤ u := hu ⟨ha, hab⟩
      have hauc : a ≤ uᶜ := habu.trans (by rw [sdiff_eq]; exact inf_le_right)
      exact ha.ne_bot (le_bot_iff.mp ((le_inf hau hauc).trans (by simp)))
  tfae_have 2 → 3 := by
    intro h
    simpa using h ⊤
  tfae_have 3 → 1 := by
    intro htop
    refine ⟨fun b ↦ ?_⟩
    by_contra h
    push Not at h
    rcases h with ⟨hb, hno⟩
    have hub : bᶜ ∈ upperBounds {a : B | IsAtom a} := by
      intro a ha
      rcases (BooleanAlgebra.isAtom_iff_le_or_le_compl (a := a)).mp ha |>.2 b with hab | habc
      · exact (hno a ha hab).elim
      · exact habc
    have htop_le : (⊤ : B) ≤ bᶜ := htop.2 hub
    have hbc : bᶜ = ⊤ := top_unique htop_le
    exact hb (by simpa using congrArg compl hbc)
  tfae_finish

/-- In an atomic Boolean algebra, every element is the least upper bound of the atoms below it. -/
theorem isLUB_atoms_le {B : Type*} [BooleanAlgebra B] [IsAtomic B] (b : B) :
    IsLUB {a : B | IsAtom a ∧ a ≤ b} b := by
  have h : ∀ c : B, IsLUB {a : B | IsAtom a ∧ a ≤ c} c :=
    ((isAtomic_tfae B).out 1 2).mp ‹IsAtomic B›
  exact h b

/-- In an atomic Boolean algebra, `⊤` is the least upper bound of all atoms. -/
theorem isLUB_atoms_top {B : Type*} [BooleanAlgebra B] [IsAtomic B] :
    IsLUB {a : B | IsAtom a} (⊤ : B) :=
  ((isAtomic_tfae B).out 1 3).mp ‹IsAtomic B›

/-! ### Atom Count and Splitting -/

/-- The extended natural number of atoms below an element `x` of a Boolean algebra. -/
noncomputable def atomCount {B : Type*} [BooleanAlgebra B] (x : B) : ℕ∞ :=
  {a : B | IsAtom a ∧ a ≤ x}.encard

/-- Unfolding identity for `atomCount`. -/
theorem atomCount_def {B : Type*} [BooleanAlgebra B] (x : B) :
    atomCount x = {a : B | IsAtom a ∧ a ≤ x}.encard := by rfl

@[simp]
theorem atomCount_bot {B : Type*} [BooleanAlgebra B] :
    atomCount (⊥ : B) = 0 := by
  rw [atomCount_def, Set.encard_eq_zero]
  ext a
  simp only [Set.mem_ofPred_eq, le_bot_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun ha ↦ ha.ne_bot

@[simp]
theorem atomCount_of_isAtom {B : Type*} [BooleanAlgebra B] {a : B} (ha : IsAtom a) :
    atomCount a = 1 := by
  rw [atomCount_def]
  have hset : {c : B | IsAtom c ∧ c ≤ a} = {a} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨hc, hca⟩ ↦ (ha.le_iff_eq hc.ne_bot).mp hca, fun h ↦ h.symm ▸ ⟨ha, le_rfl⟩⟩
  rw [hset, Set.encard_singleton]

/-- In an atomic Boolean algebra, an element has zero atom count iff it equals `⊥`. -/
theorem atomCount_eq_zero_iff {B : Type*} [BooleanAlgebra B] [IsAtomic B] {x : B} :
    atomCount x = 0 ↔ x = ⊥ := by
  rw [atomCount_def, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ?_, fun h a ⟨ha, hax⟩ ↦ ha.ne_bot (le_bot_iff.mp (h ▸ hax))⟩
  rcases ‹IsAtomic B›.eq_bot_or_exists_atom_le x with rfl | ⟨a, ha, hax⟩
  · rfl
  · exact (h a ⟨ha, hax⟩).elim

/-- Monotonicity of `atomCount` with respect to the Boolean algebra order. -/
@[gcongr]
theorem atomCount_le_of_le {B : Type*} [BooleanAlgebra B] {x y : B} (h : x ≤ y) :
    atomCount x ≤ atomCount y :=
  Set.encard_le_encard fun _ ⟨ha, hax⟩ ↦ ⟨ha, hax.trans h⟩

/-- Finite additivity of `atomCount` on disjoint elements. -/
theorem atomCount_sup_of_disjoint {B : Type*} [BooleanAlgebra B] {x y : B} (h : Disjoint x y) :
    atomCount (x ⊔ y) = atomCount x + atomCount y := by
  rw [atomCount_def, atomCount_def, atomCount_def]
  have hunion :
      {a : B | IsAtom a ∧ a ≤ x ⊔ y} =
        {a : B | IsAtom a ∧ a ≤ x} ∪ {a : B | IsAtom a ∧ a ≤ y} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun ⟨ha, hle⟩ ↦ ((BooleanAlgebra.isAtom_le_sup_iff ha).mp hle).imp
        (fun hx ↦ ⟨ha, hx⟩) (fun hy ↦ ⟨ha, hy⟩),
      fun hxy ↦ hxy.elim (fun ⟨ha, hx⟩ ↦ ⟨ha, hx.trans le_sup_left⟩)
        (fun ⟨ha, hy⟩ ↦ ⟨ha, hy.trans le_sup_right⟩)⟩
  have hdisj : Disjoint {a : B | IsAtom a ∧ a ≤ x} {a : B | IsAtom a ∧ a ≤ y} := by
    rw [Set.disjoint_left]
    rintro a ⟨ha, hax⟩ ⟨_, hay⟩
    exact ha.ne_bot (le_bot_iff.mp ((le_inf hax hay).trans h.le_bot))
  rw [hunion, Set.encard_union_eq hdisj]

/-- Complement additivity of `atomCount` for `y ≤ x`. -/
theorem atomCount_sdiff_add {B : Type*} [BooleanAlgebra B] {x y : B} (h : y ≤ x) :
    atomCount (x \ y) + atomCount y = atomCount x := by
  rw [← atomCount_sup_of_disjoint disjoint_sdiff_self_left, sdiff_sup_cancel h]

/-- The atom count of a finite supremum of atoms equals the cardinality of the finset. -/
theorem atomCount_finset_sup_isAtom {B : Type*} [BooleanAlgebra B]
    {s : Finset B} (hs : ∀ a ∈ s, IsAtom a) :
    atomCount (s.sup id) = s.card := by
  rw [atomCount_def]
  have hset : {a : B | IsAtom a ∧ a ≤ s.sup id} = (s : Set B) := by
    ext a
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    refine ⟨fun ⟨ha, hle⟩ ↦ ?_, fun has ↦ ⟨hs a has, Finset.le_sup (f := id) has⟩⟩
    rcases (BooleanAlgebra.isAtom_le_finset_sup_iff ha).mp hle with ⟨b, hbs, hab⟩
    have heq : a = b := ((hs b hbs).le_iff_eq ha.ne_bot).mp hab
    exact heq ▸ hbs
  rw [hset, Set.encard_coe_eq_coe_finsetCard]

/-- If `x` has at least `n` atoms below it, there exists `y ≤ x` with exactly `n` atoms below it. -/
theorem exists_le_atomCount_eq {B : Type*} [BooleanAlgebra B]
    (x : B) (n : ℕ) (hn : (n : ℕ∞) ≤ atomCount x) :
    ∃ y : B, y ≤ x ∧ atomCount y = n := by
  classical
  rw [atomCount_def] at hn
  rcases Set.exists_subset_encard_eq hn with ⟨t, htsub, htcard⟩
  have htfin : t.Finite := Set.finite_of_encard_eq_coe htcard
  let s : Finset B := htfin.toFinset
  have hs_atom : ∀ a ∈ s, IsAtom a := fun a ha ↦ (htsub (htfin.mem_toFinset.mp ha)).1
  have hs_le : ∀ a ∈ s, a ≤ x := fun a ha ↦ (htsub (htfin.mem_toFinset.mp ha)).2
  refine ⟨s.sup id, Finset.sup_le hs_le, ?_⟩
  rw [atomCount_finset_sup_isAtom hs_atom]
  have hcard : (s.card : ℕ∞) = t.encard := (htfin.encard_eq_coe_toFinset_card).symm
  rw [hcard, htcard]

/-- Splitting an element with atom count `m + r` (where `m` is finite) into a part below it of
atom count `m` and its relative complement of atom count `r`. -/
theorem exists_split_of_atomCount_add {B : Type*} [BooleanAlgebra B]
    (x : B) (m : ℕ) (r : ℕ∞) (h : atomCount x = (m : ℕ∞) + r) :
    ∃ y : B, y ≤ x ∧ atomCount y = m ∧ atomCount (x \ y) = r := by
  have hm : (m : ℕ∞) ≤ atomCount x := h ▸ le_self_add
  rcases exists_le_atomCount_eq x m hm with ⟨y, hyx, hym⟩
  refine ⟨y, hyx, hym, ?_⟩
  have hadd := atomCount_sdiff_add hyx
  rw [hym, h, add_comm (m : ℕ∞) r] at hadd
  exact WithTop.add_right_cancel (ENat.natCast_ne_top m) hadd

/-- Two extended natural numbers are equal iff they satisfy the same finite upper bounds. -/
theorem atomCount_eq_iff_forall_le_nat {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (x : B₁) (y : B₂) :
    atomCount x = atomCount y ↔ ∀ n : ℕ, atomCount x ≤ n ↔ atomCount y ≤ n := by
  refine ⟨fun h n ↦ by rw [h], fun h ↦ ?_⟩
  cases hx : atomCount x with
  | top =>
    cases hy : atomCount y with
    | top => rfl
    | coe m =>
      have := (h m).mpr (by rw [hy])
      rw [hx] at this
      exact absurd this (not_le.mpr (ENat.natCast_lt_top m))
  | coe k =>
    cases hy : atomCount y with
    | top =>
      have := (h k).mp (by rw [hx])
      rw [hy] at this
      exact absurd this (not_le.mpr (ENat.natCast_lt_top k))
    | coe m =>
      have h1 : (m : ℕ∞) ≤ k := by simpa [hx, hy] using (h k).mp (by rw [hx])
      have h2 : (k : ℕ∞) ≤ m := by simpa [hx, hy] using (h m).mpr (by rw [hy])
      exact le_antisymm h2 h1

/-- Any bounded lattice homomorphism out of an atomic Boolean algebra that maps atoms to atoms
preserves `atomCount` on every element. -/
theorem atomCount_map_eq_of_map_isAtom {B₁ B₂ : Type*}
    [BooleanAlgebra B₁] [IsAtomic B₁] [BooleanAlgebra B₂]
    (f : BoundedLatticeHom B₁ B₂) (hf : ∀ a : B₁, IsAtom a → IsAtom (f a)) (x : B₁) :
    atomCount (f x) = atomCount x := by
  classical
  let S : Set B₁ := {a : B₁ | IsAtom a ∧ a ≤ x}
  let T : Set B₂ := {b : B₂ | IsAtom b ∧ b ≤ f x}
  have hinj : Set.InjOn f S := by
    intro a₁ ha₁ a₂ ha₂ heq
    by_contra hne
    have hdisj : a₁ ⊓ a₂ = ⊥ := ha₁.1.inf_eq_bot_of_ne ha₂.1 hne
    have hbot : f a₁ = ⊥ := by
      calc f a₁ = f a₁ ⊓ f a₂ := by rw [heq, inf_idem]
        _ = f (a₁ ⊓ a₂) := (map_inf f a₁ a₂).symm
        _ = f ⊥ := by rw [hdisj]
        _ = ⊥ := map_bot f
    exact (hf a₁ ha₁.1).ne_bot hbot
  have hmaps : f '' S ⊆ T := by
    rintro _ ⟨a, ⟨ha, hax⟩, rfl⟩
    exact ⟨hf a ha, OrderHomClass.mono f hax⟩
  by_cases hfin : S.Finite
  · let s : Finset B₁ := hfin.toFinset
    have hs_lub : IsLUB S (s.sup id) := by
      refine ⟨fun a ha ↦ Finset.le_sup (f := id) (hfin.mem_toFinset.mpr ha), fun u hu ↦ ?_⟩
      exact Finset.sup_le fun a ha ↦ hu (hfin.mem_toFinset.mp ha)
    have hx_eq : x = s.sup id := (isLUB_atoms_le x).unique hs_lub
    have hfx : f x = (s.image f).sup id := by
      rw [hx_eq, map_finset_sup, Finset.sup_image]
      rfl
    have himg_atom : ∀ b ∈ s.image f, IsAtom b := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
      exact hf a (hfin.mem_toFinset.mp ha).1
    have hinj_s : Set.InjOn f (s : Set B₁) := by
      intro a₁ ha₁ a₂ ha₂ heq
      exact hinj (hfin.mem_toFinset.mp ha₁) (hfin.mem_toFinset.mp ha₂) heq
    rw [hfx, atomCount_finset_sup_isAtom himg_atom, Finset.card_image_of_injOn hinj_s,
      atomCount_def, hfin.encard_eq_coe_toFinset_card]
  · have hSinf : S.Infinite := hfin
    have hTinf : T.Infinite := (hSinf.image hinj).mono hmaps
    rw [atomCount_def, atomCount_def, hSinf.encard_eq, hTinf.encard_eq]

/-! ### Tarski's Back-and-Forth Relation and Elementary Embeddings -/

/-- Tarski's `k`-step back-and-forth relation on `n`-tuples in Boolean algebras: corresponding
minterms have the same atom count truncated at `2 ^ k`. -/
def MintermAtomEquiv {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (k : ℕ) {n : ℕ} (a : Fin n → B₁) (b : Fin n → B₂) : Prop :=
  ∀ σ : Fin n → Bool,
    min (atomCount (minterm a σ)) (2 ^ k : ℕ∞) =
    min (atomCount (minterm b σ)) (2 ^ k : ℕ∞)

/-- Unfolding identity for `MintermAtomEquiv`. -/
theorem mintermAtomEquiv_def {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    (k : ℕ) {n : ℕ} (a : Fin n → B₁) (b : Fin n → B₂) :
    MintermAtomEquiv k a b ↔
      ∀ σ : Fin n → Bool,
        min (atomCount (minterm a σ)) (2 ^ k : ℕ∞) =
        min (atomCount (minterm b σ)) (2 ^ k : ℕ∞) := by rfl

/-- Symmetry of `MintermAtomEquiv`. -/
theorem MintermAtomEquiv.symm {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    {k n : ℕ} {a : Fin n → B₁} {b : Fin n → B₂} (h : MintermAtomEquiv k a b) :
    MintermAtomEquiv k b a :=
  fun σ ↦ (h σ).symm

/-- Monotonicity of `MintermAtomEquiv` with respect to the quantifier-depth bound `k`. -/
theorem MintermAtomEquiv.mono {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) {a : Fin n → B₁} {b : Fin n → B₂}
    (h : MintermAtomEquiv k₂ a b) :
    MintermAtomEquiv k₁ a b := by
  intro σ
  have hpow : (2 ^ k₁ : ℕ∞) ≤ (2 ^ k₂ : ℕ∞) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have h1 : min (min (atomCount (minterm a σ)) (2 ^ k₂ : ℕ∞)) (2 ^ k₁ : ℕ∞) =
      min (atomCount (minterm a σ)) (2 ^ k₁ : ℕ∞) := by
    rw [min_assoc, min_eq_right hpow]
  have h2 : min (min (atomCount (minterm b σ)) (2 ^ k₂ : ℕ∞)) (2 ^ k₁ : ℕ∞) =
      min (atomCount (minterm b σ)) (2 ^ k₁ : ℕ∞) := by
    rw [min_assoc, min_eq_right hpow]
  rw [← h1, h σ, h2]

/-- Base case `k = 0`: `MintermAtomEquiv 0` implies identical vanishing of all minterms. -/
theorem minterm_eq_bot_iff_of_mintermAtomEquiv_zero
    {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    [IsAtomic B₁] [IsAtomic B₂] {n : ℕ} {a : Fin n → B₁} {b : Fin n → B₂}
    (h : MintermAtomEquiv 0 a b) (σ : Fin n → Bool) :
    minterm a σ = ⊥ ↔ minterm b σ = ⊥ := by
  have hσ := h σ
  simp only [pow_zero] at hσ
  have h1 : min (atomCount (minterm a σ)) 1 = 0 ↔ minterm a σ = ⊥ := by
    rw [← nonpos_iff_eq_zero, min_le_iff]
    simp [atomCount_eq_zero_iff]
  have h2 : min (atomCount (minterm b σ)) 1 = 0 ↔ minterm b σ = ⊥ := by
    rw [← nonpos_iff_eq_zero, min_le_iff]
    simp [atomCount_eq_zero_iff]
  rw [← h1, ← h2, hσ]

/-- Auxiliary cancellation helper for `exists_split_min_eq`. -/
private lemma min_eq_of_add_eq_nat {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    {x : B₁} {y : B₂} {K : ℕ}
    (hxy : min (atomCount x) ((K + K : ℕ) : ℕ∞) = min (atomCount y) ((K + K : ℕ) : ℕ∞))
    {p q : ℕ∞} {m : ℕ} (hpm : p + (m : ℕ∞) = atomCount x)
    (hqm : q + (m : ℕ∞) = atomCount y) (hmK : m < K) :
    min p (K : ℕ∞) = min q (K : ℕ∞) := by
  by_cases hpK : p < (K : ℕ∞)
  · have hx_lt : atomCount x < ((K + K : ℕ) : ℕ∞) := by
      rw [← hpm, Nat.cast_add]
      have hm_lt : (m : ℕ∞) < (K : ℕ∞) := by exact_mod_cast hmK
      exact WithTop.add_lt_add hpK hm_lt
    have hminy : min (atomCount y) ((K + K : ℕ) : ℕ∞) = atomCount x := by
      rw [← hxy, min_eq_left hx_lt.le]
    have hy_eq : atomCount y = atomCount x := by
      rcases min_cases (atomCount y) ((K + K : ℕ) : ℕ∞) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1.symm.trans hminy
      · exact absurd (h1.symm.trans hminy) hx_lt.ne'
    have hpq : p = q :=
      WithTop.add_right_cancel (ENat.natCast_ne_top m) (hpm.trans (hy_eq.symm.trans hqm.symm))
    rw [hpq]
  · push Not at hpK
    have hKm_le_x : (K : ℕ∞) + (m : ℕ∞) ≤ atomCount x := by
      rw [← hpm]; exact add_le_add_left hpK _
    have hKm_le_2K : (K : ℕ∞) + (m : ℕ∞) ≤ ((K + K : ℕ) : ℕ∞) := by
      rw [Nat.cast_add]
      exact add_le_add_right (by exact_mod_cast hmK.le) _
    have hKm_le_y : (K : ℕ∞) + (m : ℕ∞) ≤ atomCount y := by
      have h1 : (K : ℕ∞) + (m : ℕ∞) ≤ min (atomCount x) ((K + K : ℕ) : ℕ∞) :=
        le_min hKm_le_x hKm_le_2K
      rw [hxy] at h1
      exact h1.trans (min_le_left _ _)
    rw [← hqm] at hKm_le_y
    have hKq : (K : ℕ∞) ≤ q :=
      (WithTop.add_le_add_iff_right (ENat.natCast_ne_top m)).mp hKm_le_y
    rw [min_eq_right hpK, min_eq_right hKq]

/-- Splitting helper when the first summand has atom count strictly below `K`. -/
private lemma exists_split_of_fst_lt {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    {x : B₁} {y : B₂} {K : ℕ}
    (hxy : min (atomCount x) ((K + K : ℕ) : ℕ∞) = min (atomCount y) ((K + K : ℕ) : ℕ∞))
    {u v : B₁} (hadd : atomCount u + atomCount v = atomCount x)
    (hu : atomCount u < (K : ℕ∞)) :
    ∃ d : B₂, d ≤ y ∧
      min (atomCount u) (K : ℕ∞) = min (atomCount d) (K : ℕ∞) ∧
      min (atomCount v) (K : ℕ∞) = min (atomCount (y \ d)) (K : ℕ∞) := by
  have hu_ne_top : atomCount u ≠ ⊤ := ne_top_of_lt (hu.trans (ENat.natCast_lt_top K))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, atomCount u = m := Option.ne_none_iff_exists'.mp hu_ne_top
  have hmK : m < K := by
    have : (m : ℕ∞) < (K : ℕ∞) := hm ▸ hu
    exact_mod_cast this
  have hm_le_y : (m : ℕ∞) ≤ atomCount y := by
    have hm_le_x : (m : ℕ∞) ≤ atomCount x := by rw [← hadd, hm]; exact le_self_add
    have hm_le_2K : (m : ℕ∞) ≤ ((K + K : ℕ) : ℕ∞) := by
      exact_mod_cast (hmK.le.trans (Nat.le_add_right K K))
    have h1 : (m : ℕ∞) ≤ min (atomCount x) ((K + K : ℕ) : ℕ∞) := le_min hm_le_x hm_le_2K
    rw [hxy] at h1
    exact h1.trans (min_le_left _ _)
  rcases exists_le_atomCount_eq y m hm_le_y with ⟨d, hdy, hdm⟩
  refine ⟨d, hdy, by rw [hm, hdm], ?_⟩
  exact min_eq_of_add_eq_nat hxy (by rw [add_comm, ← hm, hadd])
    (by rw [← hdm, atomCount_sdiff_add hdy]) hmK

/-- Single-minterm splitting step in `ℕ∞`: if `atomCount x` and `atomCount y` agree up to `K + K`,
then any split of `x` by `c` can be matched up to `K` by some `d ≤ y`. -/
private lemma exists_split_min_eq {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    {x : B₁} {y : B₂} (c : B₁) (K : ℕ)
    (hxy : min (atomCount x) ((K + K : ℕ) : ℕ∞) = min (atomCount y) ((K + K : ℕ) : ℕ∞)) :
    ∃ d : B₂, d ≤ y ∧
      min (atomCount (x ⊓ c)) (K : ℕ∞) = min (atomCount d) (K : ℕ∞) ∧
      min (atomCount (x \ c)) (K : ℕ∞) = min (atomCount (y \ d)) (K : ℕ∞) := by
  have hx_sup : (x ⊓ c) ⊔ (x \ c) = x := by
    rw [sdiff_eq, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]
  have hx_add : atomCount (x ⊓ c) + atomCount (x \ c) = atomCount x := by
    rw [← atomCount_sup_of_disjoint disjoint_inf_sdiff, hx_sup]
  -- Case 1: `atomCount (x ⊓ c) < K`.
  rcases lt_or_ge (atomCount (x ⊓ c)) (K : ℕ∞) with hpK | hKp
  · exact exists_split_of_fst_lt hxy hx_add hpK
  -- Case 2: `atomCount (x \ c) < K` (symmetric via `d := y \ e`).
  · rcases lt_or_ge (atomCount (x \ c)) (K : ℕ∞) with hqK | hKq
    · rcases exists_split_of_fst_lt hxy (by rw [add_comm, hx_add]) hqK with ⟨e, hey, he1, he2⟩
      have hye : y \ (y \ e) = e := by rw [sdiff_sdiff_right_self, inf_eq_right.mpr hey]
      exact ⟨y \ e, sdiff_le, he2, by rw [hye]; exact he1⟩
    -- Case 3: both parts have at least `K` atoms, so `atomCount y ≥ 2 * K`.
    · have h2K_le_x : ((K + K : ℕ) : ℕ∞) ≤ atomCount x := by
        rw [Nat.cast_add, ← hx_add]
        exact add_le_add hKp hKq
      have h2K_le_y : ((K + K : ℕ) : ℕ∞) ≤ atomCount y := by
        have h1 : min (atomCount x) ((K + K : ℕ) : ℕ∞) = ((K + K : ℕ) : ℕ∞) :=
          min_eq_right h2K_le_x
        rw [hxy] at h1
        exact h1 ▸ min_le_left _ _
      have hK_le_y : (K : ℕ∞) ≤ atomCount y :=
        (by exact_mod_cast Nat.le_add_right K K : (K : ℕ∞) ≤ ((K + K : ℕ) : ℕ∞)).trans h2K_le_y
      rcases exists_le_atomCount_eq y K hK_le_y with ⟨d, hdy, hdK⟩
      have hK_le_yd : (K : ℕ∞) ≤ atomCount (y \ d) := by
        have hadd := atomCount_sdiff_add hdy
        rw [hdK] at hadd
        rw [← hadd, Nat.cast_add] at h2K_le_y
        exact (WithTop.add_le_add_iff_right (ENat.natCast_ne_top K)).mp h2K_le_y
      exact ⟨d, hdy, by rw [min_eq_right hKp, hdK, min_self],
        by rw [min_eq_right hKq, min_eq_right hK_le_yd]⟩

/-- Minterm decomposition under `Fin.snoc`. -/
private lemma minterm_snoc {B : Type*} [BooleanAlgebra B] {n : ℕ}
    (a : Fin n → B) (c : B) (τ : Fin (n + 1) → Bool) :
    minterm (Fin.snoc a c) τ =
      minterm a (τ ∘ Fin.castSucc) ⊓ polarize c (τ (Fin.last n)) := by
  rw [minterm_def, minterm_def]
  have huniv :
      (Finset.univ : Finset (Fin (n + 1))) =
        insert (Fin.last n) (Finset.univ.image Fin.castSucc) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    exact Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
  rw [huniv, Finset.inf_insert, Finset.inf_image, inf_comm]
  simp only [Fin.snoc_last]
  congr 1
  refine Finset.inf_congr rfl fun j _ ↦ ?_
  simp [Fin.snoc_castSucc]

/-- Distributivity of binary meet over a finite join in a Boolean algebra. -/
private lemma inf_finset_sup {ι B : Type*} [BooleanAlgebra B]
    (s : Finset ι) (x : B) (f : ι → B) :
    x ⊓ s.sup f = s.sup (fun i ↦ x ⊓ f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => simp [Finset.sup_insert, inf_sup_left, ih]

/-- Back-and-forth extension step for `MintermAtomEquiv`: from level `k + 1` to level `k`, any
element `c : B₁` can be matched by some `d : B₂`. -/
theorem exists_snoc_mintermAtomEquiv {B₁ B₂ : Type*}
    [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    {k n : ℕ} {a : Fin n → B₁} {b : Fin n → B₂}
    (h : MintermAtomEquiv (k + 1) a b) (c : B₁) :
    ∃ d : B₂, MintermAtomEquiv k (Fin.snoc a c) (Fin.snoc b d) := by
  classical
  have hchoice : ∀ σ : Fin n → Bool,
      ∃ dσ : B₂, dσ ≤ minterm b σ ∧
        min (atomCount (minterm a σ ⊓ c)) (2 ^ k : ℕ∞) =
          min (atomCount dσ) (2 ^ k : ℕ∞) ∧
        min (atomCount (minterm a σ \ c)) (2 ^ k : ℕ∞) =
          min (atomCount (minterm b σ \ dσ)) (2 ^ k : ℕ∞) := by
    intro σ
    have hσ := h σ
    have hpow : (2 ^ (k + 1) : ℕ∞) = ((2 ^ k + 2 ^ k : ℕ) : ℕ∞) := by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
      exact_mod_cast this
    rw [hpow] at hσ
    have hres := exists_split_min_eq c (2 ^ k) hσ
    simpa [Nat.cast_pow] using hres
  choose dpart hd_le hd_pos hd_neg using hchoice
  let d : B₂ := Finset.univ.sup dpart
  have hinf_d : ∀ σ : Fin n → Bool, minterm b σ ⊓ d = dpart σ := by
    intro σ
    dsimp [d]
    rw [inf_finset_sup]
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun τ _ ↦ ?_
      by_cases hτσ : τ = σ
      · subst hτσ
        exact inf_le_right
      · have hdisj : Disjoint (minterm b σ) (minterm b τ) :=
          disjoint_minterm_of_ne b (Ne.symm hτσ)
        have : minterm b σ ⊓ dpart τ = ⊥ :=
          le_bot_iff.mp ((inf_le_inf_left _ (hd_le τ)).trans hdisj.le_bot)
        rw [this]
        exact _root_.bot_le
    · calc dpart σ = minterm b σ ⊓ dpart σ := (inf_eq_right.mpr (hd_le σ)).symm
        _ ≤ Finset.univ.sup (fun τ ↦ minterm b σ ⊓ dpart τ) :=
          Finset.le_sup (f := fun τ ↦ minterm b σ ⊓ dpart τ) (Finset.mem_univ σ)
  have hsdiff_d : ∀ σ : Fin n → Bool, minterm b σ \ d = minterm b σ \ dpart σ := by
    intro σ
    rw [← hinf_d σ, sdiff_inf_self_left]
  refine ⟨d, fun τ ↦ ?_⟩
  rw [minterm_snoc, minterm_snoc]
  set σ : Fin n → Bool := τ ∘ Fin.castSucc
  cases hlast : τ (Fin.last n) with
  | true =>
    simp only [polarize_true, hinf_d σ]
    exact hd_pos σ
  | false =>
    simp only [polarize_false, ← sdiff_eq, hsdiff_d σ]
    exact hd_neg σ

/-- Order comparison of finite joins of minterms via vanishing of unmatched minterms. -/
private lemma sup_minterm_le_iff {B : Type*} [BooleanAlgebra B] {n : ℕ}
    (v : Fin n → B) (A C : Finset (Fin n → Bool)) :
    A.sup (minterm v) ≤ C.sup (minterm v) ↔ ∀ σ ∈ A \ C, minterm v σ = ⊥ := by
  refine ⟨fun hle σ hσ ↦ ?_, fun hvan ↦ Finset.sup_le fun σ hσ ↦ ?_⟩
  · rcases Finset.mem_sdiff.mp hσ with ⟨hA, hC⟩
    have h1 : minterm v σ ≤ C.sup (minterm v) := (Finset.le_sup hA).trans hle
    have h2 : minterm v σ ⊓ C.sup (minterm v) = ⊥ := by
      rw [inf_finset_sup, Finset.sup_eq_bot_iff]
      intro τ hτ
      have hne : σ ≠ τ := fun heq ↦ hC (heq ▸ hτ)
      exact le_bot_iff.mp (disjoint_minterm_of_ne v hne).le_bot
    simpa [inf_eq_left.mpr h1] using h2
  · by_cases hC : σ ∈ C
    · exact Finset.le_sup hC
    · rw [hvan σ (Finset.mem_sdiff.mpr ⟨hσ, hC⟩)]
      exact _root_.bot_le

/-- Equality of finite joins of minterms via vanishing on the symmetric difference. -/
private lemma sup_minterm_eq_iff {B : Type*} [BooleanAlgebra B] {n : ℕ}
    (v : Fin n → B) (S₁ S₂ : Finset (Fin n → Bool)) :
    S₁.sup (minterm v) = S₂.sup (minterm v) ↔
      ∀ σ ∈ symmDiff S₁ S₂, minterm v σ = ⊥ := by
  rw [le_antisymm_iff, sup_minterm_le_iff v S₁ S₂, sup_minterm_le_iff v S₂ S₁]
  simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
  exact ⟨fun ⟨h1, h2⟩ σ hσ ↦ hσ.elim (fun ⟨a, b⟩ ↦ h1 σ ⟨a, b⟩) (fun ⟨a, b⟩ ↦ h2 σ ⟨a, b⟩),
    fun h ↦ ⟨fun σ ⟨a, b⟩ ↦ h σ (Or.inl ⟨a, b⟩), fun σ ⟨a, b⟩ ↦ h σ (Or.inr ⟨a, b⟩)⟩⟩

/-- Atomic formula preservation under `MintermAtomEquiv 0`. -/
private lemma realize_term_eq_iff_of_mintermAtomEquiv_zero
    {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    [IsAtomic B₁] [IsAtomic B₂]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₁]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₂]
    {n : ℕ} (t₁ t₂ : FirstOrder.Language.booleanAlgebra.Term (Empty ⊕ Fin n))
    {a : Fin n → B₁} {b : Fin n → B₂}
    (h : MintermAtomEquiv 0 a b) :
    t₁.realize (Sum.elim Empty.elim a) = t₂.realize (Sum.elim Empty.elim a) ↔
      t₁.realize (Sum.elim Empty.elim b) = t₂.realize (Sum.elim Empty.elim b) := by
  rw [FirstOrder.BooleanAlgebra.realize_term_eq_sup_minterm t₁ a,
    FirstOrder.BooleanAlgebra.realize_term_eq_sup_minterm t₂ a,
    FirstOrder.BooleanAlgebra.realize_term_eq_sup_minterm t₁ b,
    FirstOrder.BooleanAlgebra.realize_term_eq_sup_minterm t₂ b,
    sup_minterm_eq_iff a, sup_minterm_eq_iff b]
  exact forall₂_congr fun σ _ ↦ minterm_eq_bot_iff_of_mintermAtomEquiv_zero h σ

/-- Tarski's back-and-forth theorem for atomic Boolean algebras: tuples related by
`MintermAtomEquiv k` satisfy the exact same first-order bounded formulas of quantifier depth at
most `k`. -/
theorem realize_boundedFormula_iff_of_mintermAtomEquiv
    {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    [IsAtomic B₁] [IsAtomic B₂]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₁]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₂]
    {n : ℕ} (φ : FirstOrder.Language.booleanAlgebra.BoundedFormula Empty n) :
    ∀ {k : ℕ}, FirstOrder.BooleanAlgebra.quantifierDepth φ ≤ k →
      ∀ {a : Fin n → B₁} {b : Fin n → B₂}, MintermAtomEquiv k a b →
        (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b) := by
  induction φ with
  | falsum =>
    intro _ _ _ _ _
    simp [FirstOrder.Language.BoundedFormula.Realize]
  | equal t₁ t₂ =>
    intro k _ a b hab
    simp only [FirstOrder.Language.BoundedFormula.Realize]
    exact realize_term_eq_iff_of_mintermAtomEquiv_zero t₁ t₂ (hab.mono (Nat.zero_le k))
  | rel r _ =>
    exact r.elim
  | imp φ ψ ihφ ihψ =>
    intro k hk a b hab
    simp only [FirstOrder.BooleanAlgebra.quantifierDepth_imp, max_le_iff] at hk
    simp only [FirstOrder.Language.BoundedFormula.realize_imp]
    rw [ihφ hk.1 hab, ihψ hk.2 hab]
  | all φ ih =>
    intro k hk a b hab
    simp only [FirstOrder.BooleanAlgebra.quantifierDepth_all] at hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hk' : FirstOrder.BooleanAlgebra.quantifierDepth φ ≤ k' := Nat.le_of_succ_le_succ hk
    simp only [FirstOrder.Language.BoundedFormula.realize_all]
    refine ⟨fun h1 y ↦ ?_, fun h2 x ↦ ?_⟩
    · rcases exists_snoc_mintermAtomEquiv hab.symm y with ⟨x, hxy⟩
      exact (ih hk' hxy.symm).mp (h1 x)
    · rcases exists_snoc_mintermAtomEquiv hab x with ⟨y, hxy⟩
      exact (ih hk' hxy).mpr (h2 y)

/-- Tarski's elementary embedding criterion for atomic Boolean algebras: any bounded lattice
homomorphism preserving `atomCount` is an elementary embedding in
`FirstOrder.Language.booleanAlgebra`. -/
noncomputable def elementaryEmbeddingOfAtomCountEq
    {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    [IsAtomic B₁] [IsAtomic B₂]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₁]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₂]
    (f : BoundedLatticeHom B₁ B₂)
    (hf : ∀ x : B₁, atomCount (f x) = atomCount x) :
    B₁ ↪ₑ[FirstOrder.Language.booleanAlgebra] B₂ where
  toFun := f
  map_formula' {n} φ x := by
    let ψ : FirstOrder.Language.booleanAlgebra.BoundedFormula Empty n :=
      FirstOrder.Language.BoundedFormula.relabel Sum.inr φ
    have h1 : ψ.Realize Empty.elim (f ∘ x) ↔ φ.Realize (f ∘ x) :=
      FirstOrder.Language.Formula.realize_relabel_sumInr φ
    have h2 : ψ.Realize Empty.elim x ↔ φ.Realize x :=
      FirstOrder.Language.Formula.realize_relabel_sumInr φ
    rw [← h1, ← h2]
    refine realize_boundedFormula_iff_of_mintermAtomEquiv ψ le_rfl ?_
    intro σ
    rw [← map_minterm f x σ, hf (minterm x σ)]

@[simp]
theorem elementaryEmbeddingOfAtomCountEq_apply
    {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    [IsAtomic B₁] [IsAtomic B₂]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₁]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₂]
    (f : BoundedLatticeHom B₁ B₂)
    (hf : ∀ x : B₁, atomCount (f x) = atomCount x) (x : B₁) :
    elementaryEmbeddingOfAtomCountEq f hf x = f x := by rfl

/-- Any bounded lattice homomorphism between atomic Boolean algebras that maps atoms to atoms is
an elementary embedding. -/
noncomputable def elementaryEmbeddingOfMapIsAtom
    {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    [IsAtomic B₁] [IsAtomic B₂]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₁]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₂]
    (f : BoundedLatticeHom B₁ B₂)
    (hf : ∀ a : B₁, IsAtom a → IsAtom (f a)) :
    B₁ ↪ₑ[FirstOrder.Language.booleanAlgebra] B₂ :=
  elementaryEmbeddingOfAtomCountEq f (atomCount_map_eq_of_map_isAtom f hf)

@[simp]
theorem elementaryEmbeddingOfMapIsAtom_apply
    {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    [IsAtomic B₁] [IsAtomic B₂]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₁]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₂]
    (f : BoundedLatticeHom B₁ B₂)
    (hf : ∀ a : B₁, IsAtom a → IsAtom (f a)) (x : B₁) :
    elementaryEmbeddingOfMapIsAtom f hf x = f x := by rfl

/-- Any bounded lattice homomorphism between atomic Boolean algebras that preserves every finite
atom-count bound `atomCount x ≤ n` is an elementary embedding. -/
noncomputable def elementaryEmbeddingOfAtomCountLeIff
    {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    [IsAtomic B₁] [IsAtomic B₂]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₁]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₂]
    (f : BoundedLatticeHom B₁ B₂)
    (hf : ∀ (n : ℕ) (x : B₁), atomCount x ≤ n ↔ atomCount (f x) ≤ n) :
    B₁ ↪ₑ[FirstOrder.Language.booleanAlgebra] B₂ :=
  elementaryEmbeddingOfAtomCountEq f fun x ↦
    ((atomCount_eq_iff_forall_le_nat (f x) x).mpr fun n ↦ (hf n x).symm)

@[simp]
theorem elementaryEmbeddingOfAtomCountLeIff_apply
    {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    [IsAtomic B₁] [IsAtomic B₂]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₁]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₂]
    (f : BoundedLatticeHom B₁ B₂)
    (hf : ∀ (n : ℕ) (x : B₁), atomCount x ≤ n ↔ atomCount (f x) ≤ n) (x : B₁) :
    elementaryEmbeddingOfAtomCountLeIff f hf x = f x := by rfl

/-- The canonical bounded lattice homomorphism from a Boolean algebra `B` to the power-set Boolean
algebra of its atoms, sending `x ↦ {a | a.1 ≤ x}`. -/
def atomSetHom (B : Type*) [BooleanAlgebra B] :
    BoundedLatticeHom B (Set {a : B // IsAtom a}) where
  toFun x := {a | a.val ≤ x}
  map_sup' x y := by
    ext a
    exact isAtom_le_sup_iff a.property
  map_inf' x y := by
    ext a
    exact le_inf_iff
  map_top' := by
    ext a
    simp
  map_bot' := by
    ext a
    simp [a.property.ne_bot]

@[simp]
theorem atomSetHom_apply {B : Type*} [BooleanAlgebra B] (x : B) :
    atomSetHom B x = {a : {a : B // IsAtom a} | a.val ≤ x} := by rfl

/-- Every atomic Boolean algebra embeds elementarily into the power-set Boolean algebra of its
atoms via `x ↦ {a | a.1 ≤ x}`. -/
noncomputable def atomSetElementaryEmbedding (B : Type*) [BooleanAlgebra B] [IsAtomic B]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra (Set {a : B // IsAtom a})] :
    B ↪ₑ[FirstOrder.Language.booleanAlgebra] Set {a : B // IsAtom a} :=
  elementaryEmbeddingOfMapIsAtom (atomSetHom B) fun a ha ↦ by
    have hset : atomSetHom B a = {⟨a, ha⟩} := by
      ext c
      simp only [atomSetHom_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff]
      exact ⟨fun hca ↦ (ha.le_iff_eq c.property.ne_bot).mp hca, fun h ↦ h ▸ le_rfl⟩
    rw [hset]
    exact Set.isAtom_singleton (⟨a, ha⟩ : {a : B // IsAtom a})

@[simp]
theorem atomSetElementaryEmbedding_apply {B : Type*} [BooleanAlgebra B] [IsAtomic B]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra (Set {a : B // IsAtom a})] (x : B) :
    atomSetElementaryEmbedding B x = {a : {a : B // IsAtom a} | a.val ≤ x} := by rfl

/-- Tarski's elementary equivalence theorem for atomic Boolean algebras: any two atomic Boolean
algebras with the same extended-natural number of atoms (either the same finite number or both
infinitely many) are elementarily equivalent in `FirstOrder.Language.booleanAlgebra`. -/
theorem elementarilyEquivalent_of_atomCount_top_eq
    {B₁ B₂ : Type*} [BooleanAlgebra B₁] [BooleanAlgebra B₂]
    [IsAtomic B₁] [IsAtomic B₂]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₁]
    [FirstOrder.BooleanAlgebra.CompatibleBooleanAlgebra B₂]
    (h : atomCount (⊤ : B₁) = atomCount (⊤ : B₂)) :
    B₁ ≅[FirstOrder.Language.booleanAlgebra] B₂ := by
  rw [FirstOrder.Language.elementarilyEquivalent_iff]
  intro φ
  have h1 : (B₁ ⊨ φ) ↔
      FirstOrder.Language.BoundedFormula.Realize (M := B₁) φ Empty.elim Fin.elim0 := by
    have hsub : (default : Empty → B₁) = Empty.elim := Subsingleton.elim _ _
    have hsub0 : (default : Fin 0 → B₁) = Fin.elim0 := Subsingleton.elim _ _
    simp [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize, hsub, hsub0]
  have h2 : (B₂ ⊨ φ) ↔
      FirstOrder.Language.BoundedFormula.Realize (M := B₂) φ Empty.elim Fin.elim0 := by
    have hsub : (default : Empty → B₂) = Empty.elim := Subsingleton.elim _ _
    have hsub0 : (default : Fin 0 → B₂) = Fin.elim0 := Subsingleton.elim _ _
    simp [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize, hsub, hsub0]
  rw [h1, h2]
  refine realize_boundedFormula_iff_of_mintermAtomEquiv φ le_rfl ?_
  intro σ
  rw [minterm_zero, minterm_zero, h]

end BooleanAlgebra

end
