module

public import PaperLib.SetTheory.CumulativeHierarchy.RelativeHierarchy
public import PaperLib.SetTheory.InnerModel.Defs

import Mathlib.Tactic.FinCases

/-!
# First-Order $\mathrm{ZFC}^-$ Theory, Definability Combinators, and Internal Set Operations

This module defines the first-order theory `FirstOrder.Language.zfcMinusTheory` ($\mathrm{ZFC}$
without Foundation) in `FirstOrder.Language.set` ($\mathcal{L}_\in$), proves that `ZFSet.{u}` and
every second-order `SetTheory.SatisfiesZFMinus` + `SetTheory.SatisfiesAC` universe model
`zfcMinusTheory`, develops bound-variable reindexing and uniform/parameterized first-order
definability combinators (`FirstOrder.Language.UniformFODef`, `FirstOrder.Language.FODefOn`), and
constructs internal set-forming operations (empty set, unordered pairs, unions, powersets,
definable separation, definable replacement, Kuratowski pairs, Cartesian products, and functions) in
any model `V ⊨ zfcMinusTheory`.

## Main declarations

* `FirstOrder.Language.BoundedFormula.reindexBound`,
  `FirstOrder.Language.BoundedFormula.realize_reindexBound`: bound-variable reindexing on
  `Language.set.BoundedFormula`.
* `FirstOrder.Language.zfcMinusTheory`, `FirstOrder.Language.mk_model_zfcMinusTheory`:
  first-order $\mathrm{ZFC}^-$ theory in `Language.set` (Extensionality, Empty Set, Pairing,
  Union, Powerset, Infinity, first-order Separation, first-order Replacement, and Choice) and its
  direct model constructor.
* `FirstOrder.Language.UniformFODef`, `FirstOrder.Language.FODefOn`: parameter-free and
  parameterized first-order definability combinators over `zfcMinusTheory`.
* `FirstOrder.Language.emptySet`, `pairSet`, `singletonSet`, `sUnionSet`, `unionSet`, `interSet`,
  `sdiffSet`, `succSet`, `powersetSet`, `sepFormulaSet`, `imageFormulaSet`, `kuratowskiPair`,
  `cartProd`, `IsFn`, `IsMapInto`, `IsRelOn`, `fnApp`: internal set operations inside any
  `V ⊨ zfcMinusTheory`.
* `FirstOrder.Language.BoundedFormula.bdAllB`, `bdExB`, `plug1`, `plug2`, `plug3`, `isEmptyB`,
  `isSubsetB`, `isPairSetB`, `isSuccB`, `isSUnionB`, `isUnionB`, `isPowersetB`, `isTripleB`,
  `isAppliedB`, `isFnB`, `isMapIntoB`: parameterized syntactic formula combinators.
* `ZFSet.model_zfcMinusTheory`: `ZFSet.{u} ⊨ zfcMinusTheory`.

## References

* Daheng Ju, *A new kind of anti-foundation axioms*, arXiv:2608.21682 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe u

open FirstOrder

namespace FirstOrder.Language

open Structure

/-! ### 1. Bound-variable reindexing on `Language.set` -/

namespace BoundedFormula

/-- Reindex the bound variables of a `Language.set.BoundedFormula` along `f : Fin m → Fin n`. -/
def reindexBound {α : Type*} : ∀ {m n : ℕ}, (Fin m → Fin n) →
    Language.set.BoundedFormula α m → Language.set.BoundedFormula α n
  | _, _, _, .falsum => .falsum
  | _, _, f, .equal t₁ t₂ =>
      .equal (t₁.relabel (Sum.map id f)) (t₂.relabel (Sum.map id f))
  | _, _, f, .rel R ts => .rel R (fun i ↦ (ts i).relabel (Sum.map id f))
  | _, _, f, .imp φ₁ φ₂ => .imp (reindexBound f φ₁) (reindexBound f φ₂)
  | _, _, f, .all φ => .all (reindexBound (Fin.snoc (Fin.castSucc ∘ f) (Fin.last _)) φ)

private theorem realize_relabel_sumMap_id {α M : Type*} [Language.set.Structure M] {m n : ℕ}
    (f : Fin m → Fin n) (t : Language.set.Term (α ⊕ Fin m)) (v : α → M) (xs : Fin n → M) :
    (t.relabel (Sum.map id f)).realize (Sum.elim v xs) = t.realize (Sum.elim v (xs ∘ f)) := by
  rw [Term.realize_relabel]
  exact congrArg t.realize (funext fun x ↦ by cases x <;> rfl)

@[simp]
theorem realize_reindexBound {α M : Type*} [Language.set.Structure M] {m n : ℕ}
    (f : Fin m → Fin n) (φ : Language.set.BoundedFormula α m) (v : α → M) (xs : Fin n → M) :
    (reindexBound f φ).Realize v xs ↔ φ.Realize v (xs ∘ f) := by
  induction φ generalizing n with
  | falsum => rfl
  | equal t₁ t₂ => simp only [reindexBound, Realize, realize_relabel_sumMap_id]
  | rel R ts =>
    simp only [reindexBound, Realize]
    exact iff_of_eq (congrArg (Structure.RelMap R)
      (funext fun i ↦ realize_relabel_sumMap_id f (ts i) v xs))
  | imp _ _ ih₁ ih₂ => simp [reindexBound, ih₁, ih₂]
  | all ψ ih =>
    simp only [reindexBound, realize_all]
    refine forall_congr' fun a ↦
      (ih (Fin.snoc (Fin.castSucc ∘ f) (Fin.last _)) (Fin.snoc xs a)).trans ?_
    exact iff_of_eq (congrArg (Realize ψ v)
      (funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i))

end BoundedFormula

/-! ### 2. First-order $\mathrm{ZFC}^-$ theory in `Language.set` -/

/-- Ambient membership relation induced by a `Language.set.Structure`. -/
def setMem {V : Type u} [Language.set.Structure V] (a b : V) : Prop :=
  Structure.RelMap (L := Language.set) memSymb ![a, b]

@[inherit_doc]
scoped infix:50 " ∈ₛ " => setMem

@[grind =]
theorem setMem_iff {V : Type u} [Language.set.Structure V] (a b : V) :
    a ∈ₛ b ↔ Structure.RelMap (L := Language.set) memSymb ![a, b] :=
  Iff.rfl

private abbrev bv {n : ℕ} (i : Fin n) : Language.set.Term (Empty ⊕ Fin n) :=
  Term.var (Sum.inr i)

/-- Atomic membership formula between bound variables `i` and `j`. -/
def bmem {n : ℕ} (i j : Fin n) : Language.set.BoundedFormula Empty n :=
  (Term.var (Sum.inr i)).bdMem (Term.var (Sum.inr j))

/-- Atomic equality formula between bound variables `i` and `j`. -/
def beq {n : ℕ} (i j : Fin n) : Language.set.BoundedFormula Empty n :=
  (Term.var (Sum.inr i)).bdEqual (Term.var (Sum.inr j))

/-- Formula asserting `p` is the Kuratowski ordered pair `{{a}, {a, b}}` in bound variables. -/
def isPairB {n : ℕ} (p a b : Fin n) : Language.set.BoundedFormula Empty n :=
  (((((bmem (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc).iff
        (beq (Fin.last (n + 2)) a.castSucc.castSucc.castSucc)).all) ⊓
    (((bmem (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc).iff
        (beq (Fin.last (n + 2)) a.castSucc.castSucc.castSucc ⊔
          beq (Fin.last (n + 2)) b.castSucc.castSucc.castSucc)).all) ⊓
    (((bmem (Fin.last (n + 2)) p.castSucc.castSucc.castSucc).iff
        (beq (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc ⊔
          beq (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc)).all)).ex).ex

private lemma realize_isPairB_iff {V : Type u} [Language.set.Structure V] {n : ℕ}
    (p a b : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isPairB p a b).Realize v xs ↔
      ∃ s t : V,
        (∀ z : V, z ∈ₛ s ↔ z = xs a) ∧
        (∀ z : V, z ∈ₛ t ↔ z = xs a ∨ z = xs b) ∧
        (∀ z : V, z ∈ₛ xs p ↔ z = s ∨ z = t) := by
  simp only [isPairB, bmem, beq, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    Term.realize_bdMem, BoundedFormula.realize_bdEqual, Term.realize_var,
    Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, setMem_iff, and_assoc]

/-- First-order Axiom of Extensionality in `Language.set`. -/
def extensionalitySentence : Language.set.Sentence :=
  (((((bmem (2 : Fin 3) 0).iff (bmem (2 : Fin 3) 1)).all).imp (beq (0 : Fin 2) 1)).all).all

/-- First-order Axiom of Empty Set in `Language.set`. -/
def emptySentence : Language.set.Sentence :=
  ((bmem (1 : Fin 2) 0).not.all).ex

/-- First-order Axiom of Pairing in `Language.set`. -/
def pairingSentence : Language.set.Sentence :=
  (((((bmem (3 : Fin 4) 2).iff (beq (3 : Fin 4) 0 ⊔ beq (3 : Fin 4) 1)).all).ex).all).all

/-- First-order Axiom of Union in `Language.set`. -/
def unionSentence : Language.set.Sentence :=
  ((((bmem (2 : Fin 3) 1).iff ((bmem (3 : Fin 4) 0 ⊓ bmem (2 : Fin 4) 3).ex)).all).ex).all

/-- First-order Axiom of Powerset in `Language.set`. -/
def powersetSentence : Language.set.Sentence :=
  ((((bmem (2 : Fin 3) 1).iff
    (((bmem (3 : Fin 4) 2).imp (bmem (3 : Fin 4) 0)).all)).all).ex).all

/-- First-order Axiom of Infinity in `Language.set`. -/
def infinitySentence : Language.set.Sentence :=
  (((bmem (1 : Fin 2) 0 ⊓ (bmem (2 : Fin 3) 1).not.all).ex) ⊓
    (((bmem (1 : Fin 2) 0).imp
      ((bmem (2 : Fin 3) 0 ⊓
        ((bmem (3 : Fin 4) 2).iff (bmem (3 : Fin 4) 1 ⊔ beq (3 : Fin 4) 1)).all).ex)).all)).ex

/-- First-order Axiom of Choice in `Language.set`. -/
def choiceSentence : Language.set.Sentence :=
  ((((bmem (1 : Fin 2) 0).imp (bmem (2 : Fin 3) 1).ex).all).imp
    (((((bmem (2 : Fin 3) 1).imp
          ((bmem (3 : Fin 4) 0 ⊓ (bmem (4 : Fin 5) 3 ⊓ isPairB 2 3 4).ex).ex)).all) ⊓
      (((bmem (2 : Fin 3) 0).imp
          ((bmem (3 : Fin 4) 2 ⊓ (bmem (4 : Fin 5) 1 ⊓ isPairB 4 2 3).ex).ex)).all) ⊓
      ((((((bmem (5 : Fin 7) 1).imp
          ((bmem (6 : Fin 7) 1).imp
            ((isPairB (5 : Fin 7) 2 3).imp
              ((isPairB (6 : Fin 7) 2 4).imp (beq (3 : Fin 7) 4))))).all).all).all).all).all).ex)
    ).all

/-- Bound-variable reindexing map used in `separationSentence`. -/
def sepMap (n : ℕ) : Fin (n + 2) → Fin (n + 3) :=
  Fin.snoc (fun i : Fin (n + 1) ↦ i.castSucc.castSucc) (Fin.last (n + 2))

/-- First-order Axiom Schema of Separation for a bounded formula `φ` with `n` parameters. -/
def separationSentence (n : ℕ) (φ : Language.set.BoundedFormula Empty (n + 2)) :
    Language.set.Sentence :=
  ((((bmem (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc).iff
      (bmem (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc ⊓
        φ.reindexBound (sepMap n))).all).ex).alls

/-- First bound-variable reindexing map for Replacement uniqueness hypothesis. -/
def repUniqMap₁ (n : ℕ) : Fin (n + 2) → Fin (n + 4) :=
  Fin.snoc (Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc.castSucc.castSucc)
    (Fin.last (n + 1)).castSucc.castSucc) (Fin.last (n + 2)).castSucc

/-- Second bound-variable reindexing map for Replacement uniqueness hypothesis. -/
def repUniqMap₂ (n : ℕ) : Fin (n + 2) → Fin (n + 4) :=
  Fin.snoc (Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc.castSucc.castSucc)
    (Fin.last (n + 1)).castSucc.castSucc) (Fin.last (n + 3))

/-- Bound-variable reindexing map for Replacement existence conclusion. -/
def repExMap (n : ℕ) : Fin (n + 2) → Fin (n + 4) :=
  Fin.snoc (Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc.castSucc.castSucc)
    (Fin.last (n + 3))) (Fin.last (n + 2)).castSucc

/-- First-order Axiom Schema of Replacement for a bounded formula `ψ` with `n` parameters. -/
def replacementSentence (n : ℕ) (ψ : Language.set.BoundedFormula Empty (n + 2)) :
    Language.set.Sentence :=
  (((((bmem (Fin.last (n + 1)) (Fin.last n).castSucc).imp
      (((ψ.reindexBound (repUniqMap₁ n)).imp
        ((ψ.reindexBound (repUniqMap₂ n)).imp
          (beq (Fin.last (n + 2)).castSucc (Fin.last (n + 3))))).all).all).all)).imp
    ((((bmem (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc).iff
        ((bmem (Fin.last (n + 3)) (Fin.last n).castSucc.castSucc.castSucc ⊓
          ψ.reindexBound (repExMap n)).ex)).all).ex)).alls

/-- The first-order theory $\mathrm{ZFC}^-$ ($\mathrm{ZFC}$ minus the Axiom of Foundation) in
`FirstOrder.Language.set`. -/
def zfcMinusTheory : Language.set.Theory :=
  {extensionalitySentence, emptySentence, pairingSentence, unionSentence,
    powersetSentence, infinitySentence, choiceSentence} ∪
  (⋃ n : ℕ, Set.range (separationSentence n)) ∪
  (⋃ n : ℕ, Set.range (replacementSentence n))

theorem extensionalitySentence_mem_zfcMinusTheory :
    extensionalitySentence ∈ zfcMinusTheory := by
  simp [zfcMinusTheory]

theorem emptySentence_mem_zfcMinusTheory : emptySentence ∈ zfcMinusTheory := by
  simp [zfcMinusTheory]

theorem pairingSentence_mem_zfcMinusTheory : pairingSentence ∈ zfcMinusTheory := by
  simp [zfcMinusTheory]

theorem unionSentence_mem_zfcMinusTheory : unionSentence ∈ zfcMinusTheory := by
  simp [zfcMinusTheory]

theorem powersetSentence_mem_zfcMinusTheory : powersetSentence ∈ zfcMinusTheory := by
  simp [zfcMinusTheory]

theorem infinitySentence_mem_zfcMinusTheory : infinitySentence ∈ zfcMinusTheory := by
  simp [zfcMinusTheory]

theorem choiceSentence_mem_zfcMinusTheory : choiceSentence ∈ zfcMinusTheory := by
  simp [zfcMinusTheory]

theorem separationSentence_mem_zfcMinusTheory (n : ℕ)
    (φ : Language.set.BoundedFormula Empty (n + 2)) :
    separationSentence n φ ∈ zfcMinusTheory :=
  Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨n, φ, rfl⟩))

theorem replacementSentence_mem_zfcMinusTheory (n : ℕ)
    (ψ : Language.set.BoundedFormula Empty (n + 2)) :
    replacementSentence n ψ ∈ zfcMinusTheory :=
  Or.inr (Set.mem_iUnion.mpr ⟨n, ψ, rfl⟩)

section RealizeAxioms

private lemma sepMap_comp {V : Type u} {n : ℕ} (xs : Fin (n + 1) → V) (b z : V) :
    Fin.snoc (Fin.snoc xs b) z ∘ sepMap n = Fin.snoc xs z := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [sepMap]
  · simp [sepMap, Fin.snoc_castSucc]

private lemma repUniqMap₁_comp {V : Type u} {n : ℕ} (xs : Fin (n + 1) → V) (x y₁ y₂ : V) :
    Fin.snoc (Fin.snoc (Fin.snoc xs x) y₁) y₂ ∘ repUniqMap₁ n =
      Fin.snoc (Fin.snoc (Fin.init xs) x) y₁ := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [repUniqMap₁]
  · refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp [repUniqMap₁]
    · simp [repUniqMap₁, Fin.snoc_castSucc, Fin.init]

private lemma repUniqMap₂_comp {V : Type u} {n : ℕ} (xs : Fin (n + 1) → V) (x y₁ y₂ : V) :
    Fin.snoc (Fin.snoc (Fin.snoc xs x) y₁) y₂ ∘ repUniqMap₂ n =
      Fin.snoc (Fin.snoc (Fin.init xs) x) y₂ := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [repUniqMap₂]
  · refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp [repUniqMap₂]
    · simp [repUniqMap₂, Fin.snoc_castSucc, Fin.init]

private lemma repExMap_comp {V : Type u} {n : ℕ} (xs : Fin (n + 1) → V) (b y x : V) :
    Fin.snoc (Fin.snoc (Fin.snoc xs b) y) x ∘ repExMap n =
      Fin.snoc (Fin.snoc (Fin.init xs) x) y := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [repExMap]
  · refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp [repExMap]
    · simp [repExMap, Fin.snoc_castSucc, Fin.init]

variable {V : Type u} [Language.set.Structure V]

private lemma realize_extensionalitySentence_iff :
    (V ⊨ extensionalitySentence) ↔
      ∀ x y : V, (∀ z : V, z ∈ₛ x ↔ z ∈ₛ y) → x = y := by
  simp only [Sentence.Realize, extensionalitySentence, bmem, beq, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_iff,
    Term.realize_bdMem, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
    setMem_iff]
  rfl

private lemma realize_emptySentence_iff :
    (V ⊨ emptySentence) ↔ ∃ e : V, ∀ z : V, ¬ (z ∈ₛ e) := by
  simp only [Sentence.Realize, emptySentence, bmem, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_not, Term.realize_bdMem,
    Term.realize_var, Sum.elim_inr, setMem_iff]
  rfl

private lemma realize_pairingSentence_iff :
    (V ⊨ pairingSentence) ↔
      ∀ x y : V, ∃ p : V, ∀ z : V, z ∈ₛ p ↔ z = x ∨ z = y := by
  simp only [Sentence.Realize, pairingSentence, bmem, beq, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, Term.realize_bdMem, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inr, setMem_iff]
  rfl

private lemma realize_unionSentence_iff :
    (V ⊨ unionSentence) ↔
      ∀ x : V, ∃ u : V, ∀ z : V, z ∈ₛ u ↔ ∃ y : V, y ∈ₛ x ∧ z ∈ₛ y := by
  simp only [Sentence.Realize, unionSentence, bmem, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, Term.realize_bdMem, Term.realize_var, Sum.elim_inr, setMem_iff]
  rfl

private lemma realize_powersetSentence_iff :
    (V ⊨ powersetSentence) ↔
      ∀ x : V, ∃ p : V, ∀ z : V, z ∈ₛ p ↔ ∀ w : V, w ∈ₛ z → w ∈ₛ x := by
  simp only [Sentence.Realize, powersetSentence, bmem, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_imp, Term.realize_bdMem, Term.realize_var, Sum.elim_inr, setMem_iff]
  rfl

private lemma realize_infinitySentence_iff :
    (V ⊨ infinitySentence) ↔
      ∃ I : V,
        (∃ e : V, e ∈ₛ I ∧ ∀ z : V, ¬ (z ∈ₛ e)) ∧
        ∀ x : V, x ∈ₛ I → ∃ s : V, s ∈ₛ I ∧ ∀ z : V, z ∈ₛ s ↔ z ∈ₛ x ∨ z = x := by
  simp only [Sentence.Realize, infinitySentence, bmem, beq, Formula.Realize,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_not, BoundedFormula.realize_imp, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, Term.realize_bdMem, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inr, setMem_iff]
  rfl

private lemma realize_choiceSentence_iff :
    (V ⊨ choiceSentence) ↔
      ∀ x : V, (∀ y : V, y ∈ₛ x → ∃ z : V, z ∈ₛ y) →
        ∃ f : V,
          (∀ p : V, p ∈ₛ f → ∃ y : V, y ∈ₛ x ∧ ∃ z : V, z ∈ₛ y ∧
            ∃ s t : V, (∀ w : V, w ∈ₛ s ↔ w = y) ∧
              (∀ w : V, w ∈ₛ t ↔ w = y ∨ w = z) ∧ (∀ w : V, w ∈ₛ p ↔ w = s ∨ w = t)) ∧
          (∀ y : V, y ∈ₛ x → ∃ z : V, z ∈ₛ y ∧ ∃ p : V, p ∈ₛ f ∧
            ∃ s t : V, (∀ w : V, w ∈ₛ s ↔ w = y) ∧
              (∀ w : V, w ∈ₛ t ↔ w = y ∨ w = z) ∧ (∀ w : V, w ∈ₛ p ↔ w = s ∨ w = t)) ∧
          (∀ y z₁ z₂ p₁ p₂ : V, p₁ ∈ₛ f → p₂ ∈ₛ f →
            (∃ s t : V, (∀ w : V, w ∈ₛ s ↔ w = y) ∧
              (∀ w : V, w ∈ₛ t ↔ w = y ∨ w = z₁) ∧ (∀ w : V, w ∈ₛ p₁ ↔ w = s ∨ w = t)) →
            (∃ s t : V, (∀ w : V, w ∈ₛ s ↔ w = y) ∧
              (∀ w : V, w ∈ₛ t ↔ w = y ∨ w = z₂) ∧ (∀ w : V, w ∈ₛ p₂ ↔ w = s ∨ w = t)) →
            z₁ = z₂) := by
  simp only [Sentence.Realize, choiceSentence, bmem, beq, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, Term.realize_bdMem, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inr, realize_isPairB_iff, setMem_iff, and_assoc]
  rfl

private lemma realize_separationSentence_iff (n : ℕ)
    (φ : Language.set.BoundedFormula Empty (n + 2)) :
    (V ⊨ separationSentence n φ) ↔
      ∀ (ps : Fin n → V) (a : V), ∃ b : V, ∀ z : V,
        z ∈ₛ b ↔ z ∈ₛ a ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc ps a) z) := by
  have hdef : (default : Empty → V) = Empty.elim := Subsingleton.elim _ _
  rw [Sentence.Realize, separationSentence, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, bmem, Term.realize_bdMem, Term.realize_var, Sum.elim_inr,
    BoundedFormula.realize_reindexBound, sepMap_comp, setMem_iff, hdef]
  constructor
  · intro h ps a
    obtain ⟨b, hb⟩ := h (Fin.snoc ps a)
    refine ⟨b, fun z ↦ ?_⟩
    simpa [Fin.snoc_last, Fin.snoc_castSucc] using hb z
  · intro h xs
    rw [← Fin.snoc_init_self xs]
    obtain ⟨b, hb⟩ := h (Fin.init xs) (xs (Fin.last n))
    refine ⟨b, fun z ↦ ?_⟩
    simpa [Fin.snoc_last, Fin.snoc_castSucc] using hb z

private lemma realize_replacementSentence_iff (n : ℕ)
    (ψ : Language.set.BoundedFormula Empty (n + 2)) :
    (V ⊨ replacementSentence n ψ) ↔
      ∀ (ps : Fin n → V) (a : V),
        (∀ x : V, x ∈ₛ a → ∀ y₁ y₂ : V,
          ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y₁) →
          ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y₂) → y₁ = y₂) →
        ∃ b : V, ∀ y : V, y ∈ₛ b ↔
          ∃ x : V, x ∈ₛ a ∧ ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y) := by
  have hdef : (default : Empty → V) = Empty.elim := Subsingleton.elim _ _
  rw [Sentence.Realize, replacementSentence, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, bmem, beq, Term.realize_bdMem,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
    BoundedFormula.realize_reindexBound, repUniqMap₁_comp, repUniqMap₂_comp, repExMap_comp,
    setMem_iff, hdef]
  constructor
  · intro h ps a huniq
    have h1 := h (Fin.snoc ps a)
    simp only [Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc] at h1
    exact h1 huniq
  · intro h xs huniq
    rw [← Fin.snoc_init_self xs] at huniq ⊢
    simp only [Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc] at huniq ⊢
    exact h (Fin.init xs) (xs (Fin.last n)) huniq

end RealizeAxioms

/-- Predicate stating that `p` is the Kuratowski ordered pair `{{a}, {a, b}}` in `V`. -/
def IsKuratowskiPair {V : Type u} [Language.set.Structure V] (p a b : V) : Prop :=
  ∃ s t : V,
    (∀ z : V, z ∈ₛ s ↔ z = a) ∧
    (∀ z : V, z ∈ₛ t ↔ z = a ∨ z = b) ∧
    (∀ z : V, z ∈ₛ p ↔ z = s ∨ z = t)

/-- Construct `V ⊨ zfcMinusTheory` directly from the nine first-order $\mathrm{ZFC}^-$ axioms
and schemas. -/
theorem mk_model_zfcMinusTheory {V : Type u} [Language.set.Structure V]
    (hext : ∀ x y : V, (∀ z : V, z ∈ₛ x ↔ z ∈ₛ y) → x = y)
    (hempty : ∃ e : V, ∀ z : V, ¬ (z ∈ₛ e))
    (hpair : ∀ x y : V, ∃ p : V, ∀ z : V, z ∈ₛ p ↔ z = x ∨ z = y)
    (hunion : ∀ x : V, ∃ u : V, ∀ z : V, z ∈ₛ u ↔ ∃ y : V, y ∈ₛ x ∧ z ∈ₛ y)
    (hpow : ∀ x : V, ∃ p : V, ∀ z : V, z ∈ₛ p ↔ ∀ w : V, w ∈ₛ z → w ∈ₛ x)
    (hinf : ∃ I : V, (∃ e : V, e ∈ₛ I ∧ ∀ z : V, ¬ (z ∈ₛ e)) ∧
      ∀ x : V, x ∈ₛ I → ∃ s : V, s ∈ₛ I ∧ ∀ z : V, z ∈ₛ s ↔ z ∈ₛ x ∨ z = x)
    (hchoice : ∀ x : V, (∀ y : V, y ∈ₛ x → ∃ z : V, z ∈ₛ y) →
      ∃ f : V,
        (∀ p : V, p ∈ₛ f → ∃ y : V, y ∈ₛ x ∧ ∃ z : V, z ∈ₛ y ∧ IsKuratowskiPair p y z) ∧
        (∀ y : V, y ∈ₛ x → ∃ z : V, z ∈ₛ y ∧ ∃ p : V, p ∈ₛ f ∧ IsKuratowskiPair p y z) ∧
        (∀ y z₁ z₂ p₁ p₂ : V, p₁ ∈ₛ f → p₂ ∈ₛ f →
          IsKuratowskiPair p₁ y z₁ → IsKuratowskiPair p₂ y z₂ → z₁ = z₂))
    (hsep : ∀ (n : ℕ) (φ : Language.set.BoundedFormula Empty (n + 2)) (ps : Fin n → V) (a : V),
      ∃ b : V, ∀ z : V, z ∈ₛ b ↔ z ∈ₛ a ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc ps a) z))
    (hrep : ∀ (n : ℕ) (ψ : Language.set.BoundedFormula Empty (n + 2)) (ps : Fin n → V) (a : V),
      (∀ x : V, x ∈ₛ a → ∀ y₁ y₂ : V,
        ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y₁) →
        ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y₂) → y₁ = y₂) →
      ∃ b : V, ∀ y : V, y ∈ₛ b ↔
        ∃ x : V, x ∈ₛ a ∧ ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y)) :
    V ⊨ zfcMinusTheory := by
  rw [Theory.model_iff]
  intro σ hσ
  rcases hσ with (h_base | h_s) | h_r
  · rcases h_base with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact realize_extensionalitySentence_iff.mpr hext
    · exact realize_emptySentence_iff.mpr hempty
    · exact realize_pairingSentence_iff.mpr hpair
    · exact realize_unionSentence_iff.mpr hunion
    · exact realize_powersetSentence_iff.mpr hpow
    · exact realize_infinitySentence_iff.mpr hinf
    · rw [realize_choiceSentence_iff]
      intro x hx
      obtain ⟨f, hf1, hf2, hf3⟩ := hchoice x hx
      refine ⟨f, fun p hpf ↦ ?_, fun y hyx ↦ ?_, fun y z₁ z₂ p₁ p₂ hp₁ hp₂ h1 h2 ↦ ?_⟩
      · obtain ⟨y, hyx, z, hzy, hp⟩ := hf1 p hpf
        exact ⟨y, hyx, z, hzy, by simpa [IsKuratowskiPair, and_assoc] using hp⟩
      · obtain ⟨z, hzy, p, hpf, hp⟩ := hf2 y hyx
        exact ⟨z, hzy, p, hpf, by simpa [IsKuratowskiPair, and_assoc] using hp⟩
      · exact hf3 y z₁ z₂ p₁ p₂ hp₁ hp₂
          (by simpa [IsKuratowskiPair, and_assoc] using h1)
          (by simpa [IsKuratowskiPair, and_assoc] using h2)
  · obtain ⟨_, ⟨n, rfl⟩, φ, rfl⟩ := h_s
    exact (realize_separationSentence_iff n φ).mpr (hsep n φ)
  · obtain ⟨_, ⟨n, rfl⟩, ψ, rfl⟩ := h_r
    exact (realize_replacementSentence_iff n ψ).mpr (hrep n ψ)

/-- Bridge from `SetTheory.SatisfiesZFMinus` + `SetTheory.SatisfiesAC` to
`V ⊨ zfcMinusTheory`. -/
theorem model_zfcMinusTheory_of_satisfiesZFMinus {V : Type u} [Language.set.Structure V]
    [Membership V V] (hcompat : ∀ x y : V, x ∈ y ↔ x ∈ₛ y)
    (hZF : SetTheory.SatisfiesZFMinus (Set.univ : Set V))
    (hAC : SetTheory.SatisfiesAC (Set.univ : Set V)) :
    V ⊨ zfcMinusTheory := by
  rw [Theory.model_iff]
  intro σ hσ
  rcases hσ with (h_base | h_sep) | h_rep
  · rcases h_base with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [realize_extensionalitySentence_iff]
      intro x y hxy
      exact hZF.extensionality x trivial y trivial fun z _ ↦
        (hcompat z x).trans ((hxy z).trans (hcompat z y).symm)
    · rw [realize_emptySentence_iff]
      obtain ⟨e, -, he⟩ := hZF.empty
      exact ⟨e, fun z ↦ (hcompat z e).not.mp (he z trivial)⟩
    · rw [realize_pairingSentence_iff]
      intro x y
      obtain ⟨p, -, hp⟩ := hZF.pairing x trivial y trivial
      exact ⟨p, fun z ↦ (hcompat z p).symm.trans (hp z trivial)⟩
    · rw [realize_unionSentence_iff]
      intro x
      obtain ⟨u, -, hu⟩ := hZF.union x trivial
      refine ⟨u, fun z ↦ (hcompat z u).symm.trans ((hu z trivial).trans ?_)⟩
      exact ⟨fun ⟨y, _, hyx, hzy⟩ ↦ ⟨y, (hcompat y x).mp hyx, (hcompat z y).mp hzy⟩,
        fun ⟨y, hyx, hzy⟩ ↦ ⟨y, trivial, (hcompat y x).mpr hyx, (hcompat z y).mpr hzy⟩⟩
    · rw [realize_powersetSentence_iff]
      intro x
      obtain ⟨p, -, hp⟩ := hZF.powerset x trivial
      refine ⟨p, fun z ↦ (hcompat z p).symm.trans ((hp z trivial).trans ?_)⟩
      exact ⟨fun h w hwz ↦ (hcompat w x).mp (h w trivial ((hcompat w z).mpr hwz)),
        fun h w _ hwz ↦ (hcompat w x).mpr (h w ((hcompat w z).mp hwz))⟩
    · rw [realize_infinitySentence_iff]
      obtain ⟨I, -, ⟨e, -, heI, he⟩, hsucc⟩ := hZF.infinity
      refine ⟨I, ⟨e, (hcompat e I).mp heI, fun z ↦ (hcompat z e).not.mp (he z trivial)⟩,
        fun x hxI ↦ ?_⟩
      obtain ⟨s, -, hsI, hs⟩ := hsucc x trivial ((hcompat x I).mpr hxI)
      exact ⟨s, (hcompat s I).mp hsI, fun z ↦ (hcompat z s).symm.trans ((hs z trivial).trans
        (or_congr_left (hcompat z x)))⟩
    · rw [realize_choiceSentence_iff]
      intro x hx
      obtain ⟨f, -, hf1, hf2, hf3⟩ := hAC x trivial fun y _ hyx ↦
        let ⟨z, hzy⟩ := hx y ((hcompat y x).mp hyx); ⟨z, trivial, (hcompat z y).mpr hzy⟩
      have hpair_iff : ∀ {p y z : V},
          SetTheory.RelKuratowskiPair (Set.univ : Set V) p y z ↔
            ∃ s t : V, (∀ w : V, w ∈ₛ s ↔ w = y) ∧
              (∀ w : V, w ∈ₛ t ↔ w = y ∨ w = z) ∧ (∀ w : V, w ∈ₛ p ↔ w = s ∨ w = t) := by
        intro p y z
        simp only [SetTheory.relKuratowskiPair_iff, Set.mem_univ, true_and, hcompat,
          forall_true_left]
      refine ⟨f, fun p hpf ↦ ?_, fun y hyx ↦ ?_, fun y z₁ z₂ p₁ p₂ hp₁ hp₂ h1 h2 ↦ ?_⟩
      · obtain ⟨y, -, hyx, z, -, hzy, hp⟩ := hf1 p trivial ((hcompat p f).mpr hpf)
        exact ⟨y, (hcompat y x).mp hyx, z, (hcompat z y).mp hzy, hpair_iff.mp hp⟩
      · obtain ⟨z, -, hzy, p, -, hpf, hp⟩ := hf2 y trivial ((hcompat y x).mpr hyx)
        exact ⟨z, (hcompat z y).mp hzy, p, (hcompat p f).mp hpf, hpair_iff.mp hp⟩
      · exact hf3 y trivial z₁ trivial z₂ trivial p₁ trivial p₂ trivial
          ((hcompat p₁ f).mpr hp₁) ((hcompat p₂ f).mpr hp₂)
          (hpair_iff.mpr h1) (hpair_iff.mpr h2)
  · obtain ⟨_, ⟨n, rfl⟩, φ, rfl⟩ := h_sep
    rw [realize_separationSentence_iff]
    intro ps a
    obtain ⟨b, -, hb⟩ := hZF.comprehension a trivial
      (fun z ↦ φ.Realize Empty.elim (Fin.snoc (Fin.snoc ps a) z))
    exact ⟨b, fun z ↦ (hcompat z b).symm.trans ((hb z trivial).trans (and_congr_left fun _ ↦
      (hcompat z a)))⟩
  · obtain ⟨_, ⟨n, rfl⟩, ψ, rfl⟩ := h_rep
    rw [realize_replacementSentence_iff]
    intro ps a huniq
    obtain ⟨b, -, hb⟩ := hZF.replacement a trivial
      (fun x y ↦ ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y))
      (fun x _ hxa y₁ _ y₂ _ h1 h2 ↦ huniq x ((hcompat x a).mp hxa) y₁ y₂ h1 h2)
    refine ⟨b, fun y ↦ (hcompat y b).symm.trans ((hb y trivial).trans ?_)⟩
    exact ⟨fun ⟨x, _, hxa, hxy⟩ ↦ ⟨x, (hcompat x a).mp hxa, hxy⟩,
      fun ⟨x, hxa, hxy⟩ ↦ ⟨x, trivial, (hcompat x a).mpr hxa, hxy⟩⟩

namespace BoundedFormula

/-- Bounded universal quantifier over elements of bound variable `x : Fin n`. -/
def bdAllB {n : ℕ} (x : Fin n) (φ : Language.set.BoundedFormula Empty (n + 1)) :
    Language.set.BoundedFormula Empty n :=
  ((bmem (Fin.last n) x.castSucc).imp φ).all

/-- Bounded existential quantifier over elements of bound variable `x : Fin n`. -/
def bdExB {n : ℕ} (x : Fin n) (φ : Language.set.BoundedFormula Empty (n + 1)) :
    Language.set.BoundedFormula Empty n :=
  (bmem (Fin.last n) x.castSucc ⊓ φ).ex

@[simp]
theorem realize_bdAllB {V : Type u} [Language.set.Structure V] {n : ℕ} (x : Fin n)
    (φ : Language.set.BoundedFormula Empty (n + 1)) (v : Empty → V) (xs : Fin n → V) :
    (bdAllB x φ).Realize v xs ↔ ∀ z : V, z ∈ₛ xs x → φ.Realize v (Fin.snoc xs z) := by
  simp [bdAllB, bmem, setMem_iff]

@[simp]
theorem realize_bdExB {V : Type u} [Language.set.Structure V] {n : ℕ} (x : Fin n)
    (φ : Language.set.BoundedFormula Empty (n + 1)) (v : Empty → V) (xs : Fin n → V) :
    (bdExB x φ).Realize v xs ↔ ∃ z : V, z ∈ₛ xs x ∧ φ.Realize v (Fin.snoc xs z) := by
  simp [bdExB, bmem, setMem_iff]

end BoundedFormula

/-! ### 3. Basic axioms and internal set operations in `V ⊨ zfcMinusTheory` -/

section ZFCMinusModels

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

include hV in
/-- Extensionality in any model `V ⊨ zfcMinusTheory`. -/
theorem ext_of_model {x y : V} (h : ∀ z : V, z ∈ₛ x ↔ z ∈ₛ y) : x = y :=
  realize_extensionalitySentence_iff.mp
    (Theory.realize_sentence_of_mem zfcMinusTheory extensionalitySentence_mem_zfcMinusTheory) x y h

include hV in
/-- Empty-set axiom in `V ⊨ zfcMinusTheory`. -/
theorem exists_empty_of_model : ∃ e : V, ∀ z : V, ¬ (z ∈ₛ e) :=
  realize_emptySentence_iff.mp
    (Theory.realize_sentence_of_mem zfcMinusTheory emptySentence_mem_zfcMinusTheory)

include hV in
/-- Pairing axiom in `V ⊨ zfcMinusTheory`. -/
theorem exists_pairing_of_model (x y : V) : ∃ p : V, ∀ z : V, z ∈ₛ p ↔ z = x ∨ z = y :=
  realize_pairingSentence_iff.mp
    (Theory.realize_sentence_of_mem zfcMinusTheory pairingSentence_mem_zfcMinusTheory) x y

include hV in
/-- Union axiom in `V ⊨ zfcMinusTheory`. -/
theorem exists_union_of_model (x : V) :
    ∃ u : V, ∀ z : V, z ∈ₛ u ↔ ∃ y : V, y ∈ₛ x ∧ z ∈ₛ y :=
  realize_unionSentence_iff.mp
    (Theory.realize_sentence_of_mem zfcMinusTheory unionSentence_mem_zfcMinusTheory) x

include hV in
/-- Powerset axiom in `V ⊨ zfcMinusTheory`. -/
theorem exists_powerset_of_model (x : V) :
    ∃ p : V, ∀ z : V, z ∈ₛ p ↔ ∀ w : V, w ∈ₛ z → w ∈ₛ x :=
  realize_powersetSentence_iff.mp
    (Theory.realize_sentence_of_mem zfcMinusTheory powersetSentence_mem_zfcMinusTheory) x

include hV in
/-- Infinity axiom in `V ⊨ zfcMinusTheory`. -/
theorem exists_infinity_of_model :
    ∃ I : V,
      (∃ e : V, e ∈ₛ I ∧ ∀ z : V, ¬ (z ∈ₛ e)) ∧
      ∀ x : V, x ∈ₛ I → ∃ s : V, s ∈ₛ I ∧ ∀ z : V, z ∈ₛ s ↔ z ∈ₛ x ∨ z = x :=
  realize_infinitySentence_iff.mp
    (Theory.realize_sentence_of_mem zfcMinusTheory infinitySentence_mem_zfcMinusTheory)

include hV in
/-- Choice axiom in `V ⊨ zfcMinusTheory`. -/
theorem exists_choice_of_model (x : V) (hx : ∀ y : V, y ∈ₛ x → ∃ z : V, z ∈ₛ y) :
    ∃ f : V,
      (∀ p : V, p ∈ₛ f → ∃ y : V, y ∈ₛ x ∧ ∃ z : V, z ∈ₛ y ∧
        ∃ s t : V, (∀ w : V, w ∈ₛ s ↔ w = y) ∧
          (∀ w : V, w ∈ₛ t ↔ w = y ∨ w = z) ∧ (∀ w : V, w ∈ₛ p ↔ w = s ∨ w = t)) ∧
      (∀ y : V, y ∈ₛ x → ∃ z : V, z ∈ₛ y ∧ ∃ p : V, p ∈ₛ f ∧
        ∃ s t : V, (∀ w : V, w ∈ₛ s ↔ w = y) ∧
          (∀ w : V, w ∈ₛ t ↔ w = y ∨ w = z) ∧ (∀ w : V, w ∈ₛ p ↔ w = s ∨ w = t)) ∧
      (∀ y z₁ z₂ p₁ p₂ : V, p₁ ∈ₛ f → p₂ ∈ₛ f →
        (∃ s t : V, (∀ w : V, w ∈ₛ s ↔ w = y) ∧
          (∀ w : V, w ∈ₛ t ↔ w = y ∨ w = z₁) ∧ (∀ w : V, w ∈ₛ p₁ ↔ w = s ∨ w = t)) →
        (∃ s t : V, (∀ w : V, w ∈ₛ s ↔ w = y) ∧
          (∀ w : V, w ∈ₛ t ↔ w = y ∨ w = z₂) ∧ (∀ w : V, w ∈ₛ p₂ ↔ w = s ∨ w = t)) →
        z₁ = z₂) :=
  realize_choiceSentence_iff.mp
    (Theory.realize_sentence_of_mem zfcMinusTheory choiceSentence_mem_zfcMinusTheory) x hx

include hV in
/-- First-order Separation in `V ⊨ zfcMinusTheory`. -/
theorem exists_separation_of_model {n : ℕ} (φ : Language.set.BoundedFormula Empty (n + 2))
    (ps : Fin n → V) (a : V) :
    ∃ b : V, ∀ z : V,
      z ∈ₛ b ↔ z ∈ₛ a ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc ps a) z) :=
  (realize_separationSentence_iff n φ).mp
    (Theory.realize_sentence_of_mem zfcMinusTheory (separationSentence_mem_zfcMinusTheory n φ))
    ps a

include hV in
/-- First-order Replacement in `V ⊨ zfcMinusTheory`. -/
theorem exists_replacement_of_model {n : ℕ} (ψ : Language.set.BoundedFormula Empty (n + 2))
    (ps : Fin n → V) (a : V)
    (huniq : ∀ x : V, x ∈ₛ a → ∀ y₁ y₂ : V,
      ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y₁) →
      ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y₂) → y₁ = y₂) :
    ∃ b : V, ∀ y : V, y ∈ₛ b ↔
      ∃ x : V, x ∈ₛ a ∧ ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y) :=
  (realize_replacementSentence_iff n ψ).mp
    (Theory.realize_sentence_of_mem zfcMinusTheory (replacementSentence_mem_zfcMinusTheory n ψ))
    ps a huniq

/-- Empty set in `V ⊨ zfcMinusTheory`. -/
noncomputable def emptySet : V :=
  Classical.choose (exists_empty_of_model hV)

@[simp]
theorem not_setMem_emptySet (z : V) : ¬ (z ∈ₛ emptySet hV) :=
  Classical.choose_spec (exists_empty_of_model hV) z

/-- Unordered pair `{x, y}` in `V ⊨ zfcMinusTheory`. -/
noncomputable def pairSet (x y : V) : V :=
  Classical.choose (exists_pairing_of_model hV x y)

@[simp]
theorem setMem_pairSet_iff {x y z : V} : z ∈ₛ pairSet hV x y ↔ z = x ∨ z = y :=
  Classical.choose_spec (exists_pairing_of_model hV x y) z

/-- Singleton `{x}` in `V ⊨ zfcMinusTheory`. -/
noncomputable def singletonSet (x : V) : V :=
  pairSet hV x x

@[simp]
theorem setMem_singletonSet_iff {x z : V} : z ∈ₛ singletonSet hV x ↔ z = x := by
  simp [singletonSet]

/-- Unary union `⋃ x` in `V ⊨ zfcMinusTheory`. -/
noncomputable def sUnionSet (x : V) : V :=
  Classical.choose (exists_union_of_model hV x)

@[simp]
theorem setMem_sUnionSet_iff {x z : V} :
    z ∈ₛ sUnionSet hV x ↔ ∃ y : V, y ∈ₛ x ∧ z ∈ₛ y :=
  Classical.choose_spec (exists_union_of_model hV x) z

/-- Binary union `x ∪ y` in `V ⊨ zfcMinusTheory`. -/
noncomputable def unionSet (x y : V) : V :=
  sUnionSet hV (pairSet hV x y)

@[simp]
theorem setMem_unionSet_iff {x y z : V} : z ∈ₛ unionSet hV x y ↔ z ∈ₛ x ∨ z ∈ₛ y := by
  simp [unionSet]

/-- Insertion `insert x y = {x} ∪ y` in `V ⊨ zfcMinusTheory`. -/
noncomputable def insertSet (x y : V) : V :=
  unionSet hV (singletonSet hV x) y

@[simp]
theorem setMem_insertSet_iff {x y z : V} : z ∈ₛ insertSet hV x y ↔ z = x ∨ z ∈ₛ y := by
  simp [insertSet]

/-- Ordinal successor `x ∪ {x}` in `V ⊨ zfcMinusTheory`. -/
noncomputable def succSet (x : V) : V :=
  unionSet hV x (singletonSet hV x)

@[simp]
theorem setMem_succSet_iff {x z : V} : z ∈ₛ succSet hV x ↔ z ∈ₛ x ∨ z = x := by
  simp [succSet]

/-- Powerset `𝒫(x)` in `V ⊨ zfcMinusTheory`. -/
noncomputable def powersetSet (x : V) : V :=
  Classical.choose (exists_powerset_of_model hV x)

@[simp]
theorem setMem_powersetSet_iff {x z : V} :
    z ∈ₛ powersetSet hV x ↔ ∀ w : V, w ∈ₛ z → w ∈ₛ x :=
  Classical.choose_spec (exists_powerset_of_model hV x) z

/-- Kuratowski ordered pair `{{a}, {a, b}}` in `V ⊨ zfcMinusTheory`. -/
noncomputable def kuratowskiPair (a b : V) : V :=
  pairSet hV (singletonSet hV a) (pairSet hV a b)

theorem isKuratowskiPair_kuratowskiPair (a b : V) :
    IsKuratowskiPair (kuratowskiPair hV a b) a b :=
  ⟨singletonSet hV a, pairSet hV a b,
    fun _ ↦ setMem_singletonSet_iff hV,
    fun _ ↦ setMem_pairSet_iff hV,
    fun _ ↦ setMem_pairSet_iff hV⟩

theorem isKuratowskiPair_iff_eq {p a b : V} :
    IsKuratowskiPair p a b ↔ p = kuratowskiPair hV a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    have hs_eq : s = singletonSet hV a := ext_of_model hV fun z ↦ by simp [hs]
    have ht_eq : t = pairSet hV a b := ext_of_model hV fun z ↦ by simp [ht]
    exact ext_of_model hV fun z ↦ by simp [hp, hs_eq, ht_eq, kuratowskiPair]
  · rintro rfl
    exact isKuratowskiPair_kuratowskiPair hV a b

theorem kuratowskiPair_inj {a₁ b₁ a₂ b₂ : V} :
    kuratowskiPair hV a₁ b₁ = kuratowskiPair hV a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  have hs : singletonSet hV a₁ = singletonSet hV a₂ ∨ singletonSet hV a₁ = pairSet hV a₂ b₂ := by
    have hmem : singletonSet hV a₁ ∈ₛ kuratowskiPair hV a₂ b₂ :=
      h ▸ (setMem_pairSet_iff hV).mpr (Or.inl rfl)
    exact (setMem_pairSet_iff hV).mp hmem
  have ha : a₁ = a₂ := by
    rcases hs with h1 | h1
    · have : a₁ ∈ₛ singletonSet hV a₂ := h1 ▸ (setMem_singletonSet_iff hV).mpr rfl
      exact (setMem_singletonSet_iff hV).mp this
    · have ha₂ : a₂ ∈ₛ singletonSet hV a₁ := h1.symm ▸ (setMem_pairSet_iff hV).mpr (Or.inl rfl)
      exact ((setMem_singletonSet_iff hV).mp ha₂).symm
  subst ha
  refine ⟨rfl, ?_⟩
  have ht : pairSet hV a₁ b₁ = singletonSet hV a₁ ∨ pairSet hV a₁ b₁ = pairSet hV a₁ b₂ := by
    have hmem : pairSet hV a₁ b₁ ∈ₛ kuratowskiPair hV a₁ b₂ :=
      h ▸ (setMem_pairSet_iff hV).mpr (Or.inr rfl)
    exact (setMem_pairSet_iff hV).mp hmem
  rcases ht with h1 | h1
  · have hb₁ : b₁ = a₁ := (setMem_singletonSet_iff hV).mp
      (h1 ▸ (setMem_pairSet_iff hV).mpr (Or.inr rfl))
    have ht₂ : pairSet hV a₁ b₂ ∈ₛ kuratowskiPair hV a₁ b₁ :=
      h.symm ▸ (setMem_pairSet_iff hV).mpr (Or.inr rfl)
    rcases (setMem_pairSet_iff hV).mp ht₂ with h2 | h2
    · exact hb₁.trans ((setMem_singletonSet_iff hV).mp
        (h2 ▸ (setMem_pairSet_iff hV).mpr (Or.inr rfl))).symm
    · have hb₂ : b₂ ∈ₛ pairSet hV a₁ b₁ := h2 ▸ (setMem_pairSet_iff hV).mpr (Or.inr rfl)
      rcases (setMem_pairSet_iff hV).mp hb₂ with hba | hbb
      · exact hb₁.trans hba.symm
      · exact hbb.symm
  · have hmem : b₁ ∈ₛ pairSet hV a₁ b₂ := h1 ▸ (setMem_pairSet_iff hV).mpr (Or.inr rfl)
    rcases (setMem_pairSet_iff hV).mp hmem with rfl | hbb
    · have hb₂ : b₂ ∈ₛ pairSet hV b₁ b₁ := h1.symm ▸ (setMem_pairSet_iff hV).mpr (Or.inr rfl)
      rcases (setMem_pairSet_iff hV).mp hb₂ with hba | hbb
      · exact hba.symm
      · exact hbb.symm
    · exact hbb

@[simp]
theorem realize_isPairB_iff_isKuratowskiPair {n : ℕ} (p a b : Fin n) (v : Empty → V)
    (xs : Fin n → V) :
    (isPairB p a b).Realize v xs ↔ IsKuratowskiPair (xs p) (xs a) (xs b) :=
  realize_isPairB_iff p a b v xs

/-- Separation `{z ∈ a | φ(ps, a, z)}` for an explicit `Language.set.BoundedFormula`. -/
noncomputable def sepFormulaSet {n : ℕ} (φ : Language.set.BoundedFormula Empty (n + 2))
    (ps : Fin n → V) (a : V) : V :=
  Classical.choose (exists_separation_of_model hV φ ps a)

@[simp]
theorem setMem_sepFormulaSet_iff {n : ℕ} {φ : Language.set.BoundedFormula Empty (n + 2)}
    {ps : Fin n → V} {a z : V} :
    z ∈ₛ sepFormulaSet hV φ ps a ↔ z ∈ₛ a ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc ps a) z) :=
  Classical.choose_spec (exists_separation_of_model hV φ ps a) z

/-- Functional replacement `{y | ∃ x ∈ a, ψ(ps, x, y)}` for a functional formula `ψ`. -/
noncomputable def imageFormulaSet {n : ℕ} (ψ : Language.set.BoundedFormula Empty (n + 2))
    (ps : Fin n → V) (a : V)
    (huniq : ∀ x : V, x ∈ₛ a → ∀ y₁ y₂ : V,
      ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y₁) →
      ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y₂) → y₁ = y₂) : V :=
  Classical.choose (exists_replacement_of_model hV ψ ps a huniq)

@[simp]
theorem setMem_imageFormulaSet_iff {n : ℕ} {ψ : Language.set.BoundedFormula Empty (n + 2)}
    {ps : Fin n → V} {a : V}
    {huniq : ∀ x : V, x ∈ₛ a → ∀ y₁ y₂ : V,
      ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y₁) →
      ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y₂) → y₁ = y₂}
    {y : V} :
    y ∈ₛ imageFormulaSet hV ψ ps a huniq ↔
      ∃ x : V, x ∈ₛ a ∧ ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y) :=
  Classical.choose_spec (exists_replacement_of_model hV ψ ps a huniq) y

/-- Binary intersection `a ∩ b` in `V ⊨ zfcMinusTheory`. -/
noncomputable def interSet (a b : V) : V :=
  sepFormulaSet hV (bmem (Fin.last 2) 0) ![b] a

@[simp]
theorem setMem_interSet_iff {a b z : V} : z ∈ₛ interSet hV a b ↔ z ∈ₛ a ∧ z ∈ₛ b := by
  dsimp only [interSet]
  rw [setMem_sepFormulaSet_iff]
  simp [bmem, setMem_iff]

/-- Set difference `a \ b` in `V ⊨ zfcMinusTheory`. -/
noncomputable def sdiffSet (a b : V) : V :=
  sepFormulaSet hV (bmem (Fin.last 2) 0).not ![b] a

@[simp]
theorem setMem_sdiffSet_iff {a b z : V} : z ∈ₛ sdiffSet hV a b ↔ z ∈ₛ a ∧ ¬ (z ∈ₛ b) := by
  dsimp only [sdiffSet]
  rw [setMem_sepFormulaSet_iff]
  simp [bmem, setMem_iff]

/-- Cartesian product `a × b` (encoded via Kuratowski ordered pairs) in `V ⊨ zfcMinusTheory`. -/
noncomputable def cartProd (a b : V) : V :=
  let φ : Language.set.BoundedFormula Empty 4 :=
    BoundedFormula.bdExB 0
      (BoundedFormula.bdExB 1
        (isPairB (Fin.last 3).castSucc.castSucc (Fin.last 4).castSucc (Fin.last 5)))
  sepFormulaSet hV φ ![a, b] (powersetSet hV (powersetSet hV (unionSet hV a b)))

@[simp]
theorem setMem_cartProd_iff {a b p : V} :
    p ∈ₛ cartProd hV a b ↔ ∃ x y : V, x ∈ₛ a ∧ y ∈ₛ b ∧ p = kuratowskiPair hV x y := by
  dsimp only [cartProd]
  rw [setMem_sepFormulaSet_iff]
  simp only [BoundedFormula.realize_bdExB, realize_isPairB_iff_isKuratowskiPair,
    Fin.snoc_last, Fin.snoc_castSucc, isKuratowskiPair_iff_eq hV]
  constructor
  · rintro ⟨_, x, hx, y, hy, rfl⟩
    exact ⟨x, y, hx, hy, rfl⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨?_, x, hx, y, hy, rfl⟩
    rw [setMem_powersetSet_iff]
    intro w hw
    rw [setMem_powersetSet_iff]
    rcases (setMem_pairSet_iff hV).mp hw with rfl | rfl
    · intro z hz
      rw [(setMem_singletonSet_iff hV).mp hz, setMem_unionSet_iff]
      exact Or.inl hx
    · intro z hz
      rw [setMem_unionSet_iff]
      rcases (setMem_pairSet_iff hV).mp hz with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hy

/-- Predicate stating that `f : V` is an internal function (single-valued set of Kuratowski
ordered pairs) in `V`. -/
def IsFn (f : V) : Prop :=
  (∀ p : V, p ∈ₛ f → ∃ x y : V, p = kuratowskiPair hV x y) ∧
    ∀ x y₁ y₂ : V,
      kuratowskiPair hV x y₁ ∈ₛ f → kuratowskiPair hV x y₂ ∈ₛ f → y₁ = y₂

/-- Predicate stating that `f : V` is an internal total function from `a` into `b` in `V`. -/
def IsMapInto (f a b : V) : Prop :=
  (∀ p : V, p ∈ₛ f → ∃ x y : V, x ∈ₛ a ∧ y ∈ₛ b ∧ p = kuratowskiPair hV x y) ∧
    ∀ x : V, x ∈ₛ a → ∃! y : V, kuratowskiPair hV x y ∈ₛ f

/-- Predicate stating that `r : V` is an internal binary relation on `a` (subset of `a × a`). -/
def IsRelOn (r a : V) : Prop :=
  ∀ p : V, p ∈ₛ r → ∃ x y : V, x ∈ₛ a ∧ y ∈ₛ a ∧ p = kuratowskiPair hV x y

/-- Function application `f(x)` for an internal function `f : V`, returning `emptySet hV` off
domain. -/
noncomputable def fnApp (f x : V) : V :=
  @dite _ (∃ y : V, kuratowskiPair hV x y ∈ₛ f) (Classical.dec _)
    (fun h ↦ Classical.choose h)
    (fun _ ↦ emptySet hV)

theorem fnApp_eq_iff {f x y : V} (hf : IsFn hV f) (hx : ∃ z : V, kuratowskiPair hV x z ∈ₛ f) :
    fnApp hV f x = y ↔ kuratowskiPair hV x y ∈ₛ f := by
  rw [fnApp, dite_eq_left hx]
  exact ⟨fun h ↦ h ▸ Classical.choose_spec hx, fun hy ↦ hf.2 x _ _ (Classical.choose_spec hx) hy⟩

theorem fnApp_mem_of_isMapInto {f a b x : V} (hf : IsMapInto hV f a b) (hx : x ∈ₛ a) :
    kuratowskiPair hV x (fnApp hV f x) ∈ₛ f ∧ fnApp hV f x ∈ₛ b := by
  obtain ⟨y, hy, _⟩ := hf.2 x hx
  have hfn : IsFn hV f :=
    ⟨fun p hp ↦ let ⟨u, v, _, _, heq⟩ := hf.1 p hp; ⟨u, v, heq⟩,
     fun u _ _ h1 h2 ↦ (hf.2 u (let ⟨_, _, hu', _, heq⟩ := hf.1 _ h1
       (kuratowskiPair_inj hV).mp heq |>.1 ▸ hu')).unique h1 h2⟩
  have hmem : kuratowskiPair hV x (fnApp hV f x) ∈ₛ f := (fnApp_eq_iff hV hfn ⟨y, hy⟩).mp rfl
  obtain ⟨_, _, _, hvb, heq⟩ := hf.1 _ hmem
  obtain ⟨_, rfl⟩ := (kuratowskiPair_inj hV).mp heq
  exact ⟨hmem, hvb⟩

theorem isMapInto_isFn {f a b : V} (hf : IsMapInto hV f a b) : IsFn hV f :=
  ⟨fun p hp ↦ let ⟨u, v, _, _, heq⟩ := hf.1 p hp; ⟨u, v, heq⟩,
   fun u _ _ h1 h2 ↦
     let ⟨_, _, hu, _, heq⟩ := hf.1 _ h1
     (hf.2 u ((kuratowskiPair_inj hV).mp heq |>.1 ▸ hu)).unique h1 h2⟩

end ZFCMinusModels

/-! ### 4. Parameterized syntactic formula combinators -/

namespace BoundedFormula

/-- Plug one bound variable `x : Fin n` into a 1-place `Language.set.BoundedFormula`. -/
def plug1 {n : ℕ} (φ : Language.set.BoundedFormula Empty 1) (x : Fin n) :
    Language.set.BoundedFormula Empty n :=
  φ.reindexBound ![x]

/-- Plug two bound variables `x y : Fin n` into a 2-place `Language.set.BoundedFormula`. -/
def plug2 {n : ℕ} (φ : Language.set.BoundedFormula Empty 2) (x y : Fin n) :
    Language.set.BoundedFormula Empty n :=
  φ.reindexBound ![x, y]

/-- Plug three bound variables `x y z : Fin n` into a 3-place `Language.set.BoundedFormula`. -/
def plug3 {n : ℕ} (φ : Language.set.BoundedFormula Empty 3) (x y z : Fin n) :
    Language.set.BoundedFormula Empty n :=
  φ.reindexBound ![x, y, z]

@[simp]
theorem realize_plug1 {V : Type u} [Language.set.Structure V] {n : ℕ}
    (φ : Language.set.BoundedFormula Empty 1) (x : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (plug1 φ x).Realize v xs ↔ φ.Realize v ![xs x] := by
  rw [plug1, realize_reindexBound]
  exact iff_of_eq (congrArg (φ.Realize v) (funext fun i ↦ by fin_cases i; rfl))

@[simp]
theorem realize_plug2 {V : Type u} [Language.set.Structure V] {n : ℕ}
    (φ : Language.set.BoundedFormula Empty 2) (x y : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (plug2 φ x y).Realize v xs ↔ φ.Realize v ![xs x, xs y] := by
  rw [plug2, realize_reindexBound]
  exact iff_of_eq (congrArg (φ.Realize v) (funext fun i ↦ by fin_cases i <;> rfl))

@[simp]
theorem realize_plug3 {V : Type u} [Language.set.Structure V] {n : ℕ}
    (φ : Language.set.BoundedFormula Empty 3) (x y z : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (plug3 φ x y z).Realize v xs ↔ φ.Realize v ![xs x, xs y, xs z] := by
  rw [plug3, realize_reindexBound]
  exact iff_of_eq (congrArg (φ.Realize v) (funext fun i ↦ by fin_cases i <;> rfl))

/-- Formula asserting `e` is empty. -/
def isEmptyB {n : ℕ} (e : Fin n) : Language.set.BoundedFormula Empty n :=
  (bmem (Fin.last n) e.castSucc).not.all

@[simp]
theorem realize_isEmptyB {V : Type u} [Language.set.Structure V] {n : ℕ} (e : Fin n)
    (v : Empty → V) (xs : Fin n → V) :
    (isEmptyB e).Realize v xs ↔ ∀ z : V, ¬ (z ∈ₛ xs e) := by
  simp [isEmptyB, bmem, setMem_iff]

/-- Formula asserting `a ⊆ b`. -/
def isSubsetB {n : ℕ} (a b : Fin n) : Language.set.BoundedFormula Empty n :=
  bdAllB a (bmem (Fin.last n) b.castSucc)

@[simp]
theorem realize_isSubsetB {V : Type u} [Language.set.Structure V] {n : ℕ} (a b : Fin n)
    (v : Empty → V) (xs : Fin n → V) :
    (isSubsetB a b).Realize v xs ↔ ∀ z : V, z ∈ₛ xs a → z ∈ₛ xs b := by
  simp [isSubsetB, bmem, setMem_iff]

/-- Formula asserting `p = {a, b}`. -/
def isPairSetB {n : ℕ} (p a b : Fin n) : Language.set.BoundedFormula Empty n :=
  ((bmem (Fin.last n) p.castSucc).iff
    (beq (Fin.last n) a.castSucc ⊔ beq (Fin.last n) b.castSucc)).all

@[simp]
theorem realize_isPairSetB {V : Type u} [Language.set.Structure V] {n : ℕ} (p a b : Fin n)
    (v : Empty → V) (xs : Fin n → V) :
    (isPairSetB p a b).Realize v xs ↔ ∀ z : V, z ∈ₛ xs p ↔ z = xs a ∨ z = xs b := by
  simp [isPairSetB, bmem, beq, setMem_iff]

/-- Formula asserting `s = x ∪ {x}`. -/
def isSuccB {n : ℕ} (s x : Fin n) : Language.set.BoundedFormula Empty n :=
  ((bmem (Fin.last n) s.castSucc).iff
    (bmem (Fin.last n) x.castSucc ⊔ beq (Fin.last n) x.castSucc)).all

@[simp]
theorem realize_isSuccB {V : Type u} [Language.set.Structure V] {n : ℕ} (s x : Fin n)
    (v : Empty → V) (xs : Fin n → V) :
    (isSuccB s x).Realize v xs ↔ ∀ z : V, z ∈ₛ xs s ↔ z ∈ₛ xs x ∨ z = xs x := by
  simp [isSuccB, bmem, beq, setMem_iff]

/-- Formula asserting `u = ⋃ x`. -/
def isSUnionB {n : ℕ} (u x : Fin n) : Language.set.BoundedFormula Empty n :=
  ((bmem (Fin.last n) u.castSucc).iff
    (bdExB x.castSucc (bmem (Fin.last n).castSucc (Fin.last (n + 1))))).all

@[simp]
theorem realize_isSUnionB {V : Type u} [Language.set.Structure V] {n : ℕ} (u x : Fin n)
    (v : Empty → V) (xs : Fin n → V) :
    (isSUnionB u x).Realize v xs ↔ ∀ z : V, z ∈ₛ xs u ↔ ∃ y : V, y ∈ₛ xs x ∧ z ∈ₛ y := by
  simp [isSUnionB, bmem, setMem_iff]

/-- Formula asserting `u = a ∪ b`. -/
def isUnionB {n : ℕ} (u a b : Fin n) : Language.set.BoundedFormula Empty n :=
  ((bmem (Fin.last n) u.castSucc).iff
    (bmem (Fin.last n) a.castSucc ⊔ bmem (Fin.last n) b.castSucc)).all

@[simp]
theorem realize_isUnionB {V : Type u} [Language.set.Structure V] {n : ℕ} (u a b : Fin n)
    (v : Empty → V) (xs : Fin n → V) :
    (isUnionB u a b).Realize v xs ↔ ∀ z : V, z ∈ₛ xs u ↔ z ∈ₛ xs a ∨ z ∈ₛ xs b := by
  simp [isUnionB, bmem, setMem_iff]

/-- Formula asserting `p = 𝒫(x)`. -/
def isPowersetB {n : ℕ} (p x : Fin n) : Language.set.BoundedFormula Empty n :=
  ((bmem (Fin.last n) p.castSucc).iff (isSubsetB (Fin.last n) x.castSucc)).all

@[simp]
theorem realize_isPowersetB {V : Type u} [Language.set.Structure V] {n : ℕ} (p x : Fin n)
    (v : Empty → V) (xs : Fin n → V) :
    (isPowersetB p x).Realize v xs ↔
      ∀ z : V, z ∈ₛ xs p ↔ ∀ w : V, w ∈ₛ z → w ∈ₛ xs x := by
  simp [isPowersetB, bmem, setMem_iff]

/-- Formula asserting `t = ⟨⟨a, b⟩, c⟩`. -/
def isTripleB {n : ℕ} (t a b c : Fin n) : Language.set.BoundedFormula Empty n :=
  (isPairB (Fin.last n) a.castSucc b.castSucc ⊓
    isPairB t.castSucc (Fin.last n) c.castSucc).ex

@[simp]
theorem realize_isTripleB {V : Type u} [Language.set.Structure V] {n : ℕ} (t a b c : Fin n)
    (v : Empty → V) (xs : Fin n → V) :
    (isTripleB t a b c).Realize v xs ↔
      ∃ p : V, IsKuratowskiPair p (xs a) (xs b) ∧ IsKuratowskiPair (xs t) p (xs c) := by
  simp [isTripleB]

/-- Formula asserting `(x, y) ∈ f`, i.e. `∃ p ∈ f, IsKuratowskiPair p x y`. -/
def isAppliedB {n : ℕ} (f x y : Fin n) : Language.set.BoundedFormula Empty n :=
  bdExB f (isPairB (Fin.last n) x.castSucc y.castSucc)

@[simp]
theorem realize_isAppliedB {V : Type u} [Language.set.Structure V] {n : ℕ} (f x y : Fin n)
    (v : Empty → V) (xs : Fin n → V) :
    (isAppliedB f x y).Realize v xs ↔ ∃ p : V, p ∈ₛ xs f ∧ IsKuratowskiPair p (xs x) (xs y) := by
  simp [isAppliedB]

/-- Formula asserting `f` is an internal function. -/
def isFnB {n : ℕ} (f : Fin n) : Language.set.BoundedFormula Empty n :=
  let hPair :=
    (isPairB (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc (Fin.last (n + 2))).ex.ex
  let hUniq :=
    (isAppliedB f.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc
        (Fin.last (n + 1)).castSucc ⟹
      isAppliedB f.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)) ⟹
      beq (Fin.last (n + 1)).castSucc (Fin.last (n + 2))).all.all.all
  bdAllB f hPair ⊓ hUniq

@[simp]
theorem realize_isFnB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (f : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isFnB f).Realize v xs ↔ IsFn hV (xs f) := by
  simp only [isFnB, BoundedFormula.realize_inf, realize_bdAllB, BoundedFormula.realize_ex,
    realize_isPairB_iff_isKuratowskiPair, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_isAppliedB, beq, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, isKuratowskiPair_iff_eq hV, IsFn]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x y₁ y₂ hy₁ hy₂ ↦ h2 x y₁ y₂ ⟨_, hy₁, rfl⟩ ⟨_, hy₂, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x y₁ y₂ ⟨_, hp₁, hp₁_eq⟩ ⟨_, hp₂, hp₂_eq⟩ ↦
      h2 x y₁ y₂ (hp₁_eq ▸ hp₁) (hp₂_eq ▸ hp₂)⟩

/-- Formula asserting `IsMapInto hV f a b`. -/
def isMapIntoB {n : ℕ} (f a b : Fin n) : Language.set.BoundedFormula Empty n :=
  (bdAllB f
    (bdExB a.castSucc
      (bdExB b.castSucc.castSucc
        (isPairB (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc
          (Fin.last (n + 2)))))) ⊓
    (bdAllB a
      ((isAppliedB f.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1))).ex)) ⊓
    isFnB f

@[simp]
theorem realize_isMapIntoB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (f a b : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isMapIntoB f a b).Realize v xs ↔ IsMapInto hV (xs f) (xs a) (xs b) := by
  simp only [isMapIntoB, BoundedFormula.realize_inf, realize_bdAllB, realize_bdExB,
    BoundedFormula.realize_ex, realize_isPairB_iff_isKuratowskiPair, realize_isAppliedB,
    realize_isFnB hV, Fin.snoc_last, Fin.snoc_castSucc, isKuratowskiPair_iff_eq hV, IsMapInto]
  constructor
  · rintro ⟨⟨h1, hex⟩, hfn⟩
    refine ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := h1 p hp
      exact ⟨x, y, hx, hy, rfl⟩
    · obtain ⟨y, _, hy, rfl⟩ := hex x hx
      exact ⟨y, hy, fun z hz ↦ hfn.2 x z y hz hy⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩, isMapInto_isFn hV ⟨h1, h2⟩⟩
    · obtain ⟨x, y, hx, hy, rfl⟩ := h1 p hp
      exact ⟨x, hx, y, hy, rfl⟩
    · obtain ⟨y, hy, _⟩ := h2 x hx
      exact ⟨y, _, hy, rfl⟩

end BoundedFormula

/-! ### 5. First-order definability combinators (`FODefOn` and `UniformFODef`) -/

/-- A predicate `P : (Fin n → V) → Prop` is first-order definable on `V`. -/
def FODefOn (V : Type u) [Language.set.Structure V] {n : ℕ} (P : (Fin n → V) → Prop) : Prop :=
  ∃ φ : Language.set.BoundedFormula Empty n, ∀ xs : Fin n → V, φ.Realize Empty.elim xs ↔ P xs

/-- A universe-level-`u` family of predicates `P` is uniformly first-order definable over
`zfcMinusTheory`. -/
def UniformFODef {n : ℕ}
    (P : ∀ (V : Type u) [Language.set.Structure V], (V ⊨ zfcMinusTheory) → (Fin n → V) → Prop) :
    Prop :=
  ∃ φ : Language.set.BoundedFormula Empty n,
    ∀ (V : Type u) [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) (xs : Fin n → V),
      φ.Realize Empty.elim xs ↔ P V hV xs

namespace FODefOn

variable {V : Type u} [Language.set.Structure V]

theorem congr {n : ℕ} {P Q : (Fin n → V) → Prop} (h : ∀ xs, P xs ↔ Q xs)
    (hP : FODefOn V P) : FODefOn V Q :=
  let ⟨φ, hφ⟩ := hP; ⟨φ, fun xs ↦ (hφ xs).trans (h xs)⟩

theorem relabel {m n : ℕ} (f : Fin m → Fin n) {P : (Fin m → V) → Prop} (hP : FODefOn V P) :
    FODefOn V (fun xs : Fin n → V ↦ P (xs ∘ f)) :=
  let ⟨φ, hφ⟩ := hP
  ⟨φ.reindexBound f, fun xs ↦
    (BoundedFormula.realize_reindexBound f φ Empty.elim xs).trans (hφ (xs ∘ f))⟩

theorem of_formula {n : ℕ} (φ : Language.set.BoundedFormula Empty n) :
    FODefOn V (fun xs ↦ φ.Realize Empty.elim xs) :=
  ⟨φ, fun _ ↦ Iff.rfl⟩

theorem of_eq {n : ℕ} (i j : Fin n) : FODefOn V (fun xs : Fin n → V ↦ xs i = xs j) :=
  ⟨beq i j, fun _ ↦ by simp [beq]⟩

theorem of_mem {n : ℕ} (i j : Fin n) : FODefOn V (fun xs : Fin n → V ↦ xs i ∈ₛ xs j) :=
  ⟨bmem i j, fun _ ↦ by simp [bmem, setMem_iff]⟩

theorem not {n : ℕ} {P : (Fin n → V) → Prop} (hP : FODefOn V P) :
    FODefOn V (fun xs ↦ ¬ P xs) :=
  let ⟨φ, hφ⟩ := hP; ⟨∼φ, fun xs ↦ not_congr (hφ xs)⟩

theorem and {n : ℕ} {P Q : (Fin n → V) → Prop} (hP : FODefOn V P) (hQ : FODefOn V Q) :
    FODefOn V (fun xs ↦ P xs ∧ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ
  ⟨φ ⊓ ψ, fun xs ↦ by simpa using and_congr (hφ xs) (hψ xs)⟩

theorem or {n : ℕ} {P Q : (Fin n → V) → Prop} (hP : FODefOn V P) (hQ : FODefOn V Q) :
    FODefOn V (fun xs ↦ P xs ∨ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ
  ⟨φ ⊔ ψ, fun xs ↦ by simpa using or_congr (hφ xs) (hψ xs)⟩

theorem imp {n : ℕ} {P Q : (Fin n → V) → Prop} (hP : FODefOn V P) (hQ : FODefOn V Q) :
    FODefOn V (fun xs ↦ P xs → Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ
  ⟨φ ⟹ ψ, fun xs ↦ imp_congr (hφ xs) (hψ xs)⟩

theorem iff {n : ℕ} {P Q : (Fin n → V) → Prop} (hP : FODefOn V P) (hQ : FODefOn V Q) :
    FODefOn V (fun xs ↦ P xs ↔ Q xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ
  ⟨φ.iff ψ, fun xs ↦ by simpa using iff_congr (hφ xs) (hψ xs)⟩

theorem ex {n : ℕ} {P : (Fin (n + 1) → V) → Prop} (hP : FODefOn V P) :
    FODefOn V (fun xs ↦ ∃ z : V, P (Fin.snoc xs z)) :=
  let ⟨φ, hφ⟩ := hP; ⟨∃' φ, fun xs ↦ by simpa using exists_congr fun z ↦ hφ (Fin.snoc xs z)⟩

theorem all {n : ℕ} {P : (Fin (n + 1) → V) → Prop} (hP : FODefOn V P) :
    FODefOn V (fun xs ↦ ∀ z : V, P (Fin.snoc xs z)) :=
  let ⟨φ, hφ⟩ := hP; ⟨∀' φ, fun xs ↦ by simpa using forall_congr' fun z ↦ hφ (Fin.snoc xs z)⟩

theorem bdEx {n : ℕ} (i : Fin n) {P : (Fin (n + 1) → V) → Prop} (hP : FODefOn V P) :
    FODefOn V (fun xs ↦ ∃ z : V, z ∈ₛ xs i ∧ P (Fin.snoc xs z)) :=
  ((of_mem (Fin.last n) i.castSucc).and hP).ex.congr fun _ ↦ by simp

theorem bdAll {n : ℕ} (i : Fin n) {P : (Fin (n + 1) → V) → Prop} (hP : FODefOn V P) :
    FODefOn V (fun xs ↦ ∀ z : V, z ∈ₛ xs i → P (Fin.snoc xs z)) :=
  ((of_mem (Fin.last n) i.castSucc).imp hP).all.congr fun _ ↦ by simp

/-- Definable Separation `{z ∈ a | P (Fin.snoc ps z)}` from `FODefOn V P`. -/
noncomputable def sepSet (hV : V ⊨ zfcMinusTheory) {n : ℕ} {P : (Fin (n + 1) → V) → Prop}
    (hP : FODefOn V P) (ps : Fin n → V) (a : V) : V :=
  let φ : Language.set.BoundedFormula Empty (n + 2) :=
    (Classical.choose hP).reindexBound
      (Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc) (Fin.last (n + 1)))
  sepFormulaSet hV φ ps a

@[simp]
theorem setMem_sepSet_iff {hV : V ⊨ zfcMinusTheory} {n : ℕ} {P : (Fin (n + 1) → V) → Prop}
    {hP : FODefOn V P} {ps : Fin n → V} {a z : V} :
    z ∈ₛ sepSet hV hP ps a ↔ z ∈ₛ a ∧ P (Fin.snoc ps z) := by
  dsimp only [sepSet]
  rw [setMem_sepFormulaSet_iff, BoundedFormula.realize_reindexBound]
  have hcomp : Fin.snoc (Fin.snoc ps a) z ∘
      Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc) (Fin.last (n + 1)) = Fin.snoc ps z := by
    funext i
    refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc]) i
  rw [hcomp, Classical.choose_spec hP]

/-- Definable Replacement `{y | ∃ x ∈ a, P (Fin.snoc (Fin.snoc ps x) y)}` from `FODefOn V P`. -/
noncomputable def imageSet (hV : V ⊨ zfcMinusTheory) {n : ℕ} {P : (Fin (n + 2) → V) → Prop}
    (hP : FODefOn V P) (ps : Fin n → V) (a : V)
    (huniq : ∀ x : V, x ∈ₛ a → ∀ y₁ y₂ : V,
      P (Fin.snoc (Fin.snoc ps x) y₁) → P (Fin.snoc (Fin.snoc ps x) y₂) → y₁ = y₂) : V :=
  imageFormulaSet hV (Classical.choose hP) ps a
    (fun x hx y₁ y₂ h1 h2 ↦ huniq x hx y₁ y₂
      ((Classical.choose_spec hP _).mp h1) ((Classical.choose_spec hP _).mp h2))

@[simp]
theorem setMem_imageSet_iff {hV : V ⊨ zfcMinusTheory} {n : ℕ} {P : (Fin (n + 2) → V) → Prop}
    {hP : FODefOn V P} {ps : Fin n → V} {a : V}
    {huniq : ∀ x : V, x ∈ₛ a → ∀ y₁ y₂ : V,
      P (Fin.snoc (Fin.snoc ps x) y₁) → P (Fin.snoc (Fin.snoc ps x) y₂) → y₁ = y₂}
    {y : V} :
    y ∈ₛ imageSet hV hP ps a huniq ↔ ∃ x : V, x ∈ₛ a ∧ P (Fin.snoc (Fin.snoc ps x) y) := by
  dsimp only [imageSet]
  rw [setMem_imageFormulaSet_iff]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ Classical.choose_spec hP _

theorem eq_emptySet (hV : V ⊨ zfcMinusTheory) {n : ℕ} (i : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ xs i = emptySet hV) :=
  (of_formula (BoundedFormula.isEmptyB i)).congr fun xs ↦ by
    simp only [BoundedFormula.realize_isEmptyB]
    exact ⟨fun h ↦ ext_of_model hV fun z ↦ ⟨fun hz ↦ (h z hz).elim,
      fun hz ↦ (not_setMem_emptySet hV z hz).elim⟩,
      fun h z ↦ h ▸ not_setMem_emptySet hV z⟩

theorem eq_pairSet (hV : V ⊨ zfcMinusTheory) {n : ℕ} (p a b : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ xs p = pairSet hV (xs a) (xs b)) :=
  (of_formula (BoundedFormula.isPairSetB p a b)).congr fun xs ↦ by
    simp only [BoundedFormula.realize_isPairSetB]
    exact ⟨fun h ↦ ext_of_model hV fun z ↦ by simp [h], fun h z ↦ by simp [h]⟩

theorem eq_singletonSet (hV : V ⊨ zfcMinusTheory) {n : ℕ} (s a : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ xs s = singletonSet hV (xs a)) :=
  eq_pairSet hV s a a

theorem eq_succSet (hV : V ⊨ zfcMinusTheory) {n : ℕ} (s x : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ xs s = succSet hV (xs x)) :=
  (of_formula (BoundedFormula.isSuccB s x)).congr fun xs ↦ by
    simp only [BoundedFormula.realize_isSuccB]
    exact ⟨fun h ↦ ext_of_model hV fun z ↦ by simp [h], fun h z ↦ by simp [h]⟩

theorem eq_sUnionSet (hV : V ⊨ zfcMinusTheory) {n : ℕ} (u x : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ xs u = sUnionSet hV (xs x)) :=
  (of_formula (BoundedFormula.isSUnionB u x)).congr fun xs ↦ by
    simp only [BoundedFormula.realize_isSUnionB]
    exact ⟨fun h ↦ ext_of_model hV fun z ↦ by simp [h], fun h z ↦ by simp [h]⟩

theorem eq_unionSet (hV : V ⊨ zfcMinusTheory) {n : ℕ} (u a b : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ xs u = unionSet hV (xs a) (xs b)) :=
  (of_formula (BoundedFormula.isUnionB u a b)).congr fun xs ↦ by
    simp only [BoundedFormula.realize_isUnionB]
    exact ⟨fun h ↦ ext_of_model hV fun z ↦ by simp [h], fun h z ↦ by simp [h]⟩

theorem eq_powersetSet (hV : V ⊨ zfcMinusTheory) {n : ℕ} (p x : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ xs p = powersetSet hV (xs x)) :=
  (of_formula (BoundedFormula.isPowersetB p x)).congr fun xs ↦ by
    simp only [BoundedFormula.realize_isPowersetB]
    exact ⟨fun h ↦ ext_of_model hV fun z ↦ by simp [h], fun h z ↦ by simp [h]⟩

theorem eq_kuratowskiPair (hV : V ⊨ zfcMinusTheory) {n : ℕ} (p a b : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ xs p = kuratowskiPair hV (xs a) (xs b)) :=
  (of_formula (isPairB p a b)).congr fun xs ↦ by
    rw [realize_isPairB_iff_isKuratowskiPair, isKuratowskiPair_iff_eq hV]

theorem isFn (hV : V ⊨ zfcMinusTheory) {n : ℕ} (f : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ IsFn hV (xs f)) :=
  (of_formula (BoundedFormula.isFnB f)).congr fun xs ↦ BoundedFormula.realize_isFnB hV f _ xs

theorem isMapInto (hV : V ⊨ zfcMinusTheory) {n : ℕ} (f a b : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ IsMapInto hV (xs f) (xs a) (xs b)) :=
  (of_formula (BoundedFormula.isMapIntoB f a b)).congr fun xs ↦
    BoundedFormula.realize_isMapIntoB hV f a b _ xs

theorem isSubset {n : ℕ} (a b : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ ∀ z : V, z ∈ₛ xs a → z ∈ₛ xs b) :=
  (of_formula (BoundedFormula.isSubsetB a b)).congr fun xs ↦
    BoundedFormula.realize_isSubsetB a b _ xs

theorem mem_kuratowskiPair (hV : V ⊨ zfcMinusTheory) {n : ℕ} (f x y : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ kuratowskiPair hV (xs x) (xs y) ∈ₛ xs f) :=
  (of_formula (BoundedFormula.isAppliedB f x y)).congr fun xs ↦ by
    simp [isKuratowskiPair_iff_eq hV]

theorem eq_triple (hV : V ⊨ zfcMinusTheory) {n : ℕ} (t a b c : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦
      xs t = kuratowskiPair hV (kuratowskiPair hV (xs a) (xs b)) (xs c)) :=
  (of_formula (BoundedFormula.isTripleB t a b c)).congr fun xs ↦ by
    simp [isKuratowskiPair_iff_eq hV]

theorem eq_interSet (hV : V ⊨ zfcMinusTheory) {n : ℕ} (c a b : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ xs c = interSet hV (xs a) (xs b)) :=
  ((((of_mem (Fin.last n) c.castSucc).iff
    ((of_mem (Fin.last n) a.castSucc).and (of_mem (Fin.last n) b.castSucc))).all).congr
    fun xs ↦ by
      simp only [Fin.snoc_last, Fin.snoc_castSucc, ← setMem_interSet_iff hV]
      exact ⟨fun h ↦ ext_of_model hV h, fun h z ↦ by rw [h]⟩)

theorem eq_sdiffSet (hV : V ⊨ zfcMinusTheory) {n : ℕ} (c a b : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ xs c = sdiffSet hV (xs a) (xs b)) :=
  ((((of_mem (Fin.last n) c.castSucc).iff
    ((of_mem (Fin.last n) a.castSucc).and (of_mem (Fin.last n) b.castSucc).not)).all).congr
    fun xs ↦ by
      simp only [Fin.snoc_last, Fin.snoc_castSucc, ← setMem_sdiffSet_iff hV]
      exact ⟨fun h ↦ ext_of_model hV h, fun h z ↦ by rw [h]⟩)

end FODefOn

namespace UniformFODef

/-- Extract `FODefOn` for a specific model `V ⊨ zfcMinusTheory`. -/
theorem foDefOn {n : ℕ}
    {P : ∀ (V : Type u) [Language.set.Structure V], (V ⊨ zfcMinusTheory) → (Fin n → V) → Prop}
    (hP : UniformFODef P) (V : Type u) [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) :
    FODefOn V (P V hV) :=
  let ⟨φ, hφ⟩ := hP; ⟨φ, hφ V hV⟩

/-- Equivalence transfer for `UniformFODef`. -/
theorem congr {n : ℕ}
    {P Q : ∀ (V : Type u) [Language.set.Structure V], (V ⊨ zfcMinusTheory) → (Fin n → V) → Prop}
    (h : ∀ (V : Type u) [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) (xs : Fin n → V),
      P V hV xs ↔ Q V hV xs)
    (hP : UniformFODef P) : UniformFODef Q :=
  let ⟨φ, hφ⟩ := hP; ⟨φ, fun V _ hV xs ↦ (hφ V hV xs).trans (h V hV xs)⟩

/-- Any concrete `BoundedFormula Empty n` defines a `UniformFODef` predicate. -/
theorem of_formula {n : ℕ} (φ : Language.set.BoundedFormula Empty n) :
    UniformFODef (fun (V : Type u) [Language.set.Structure V] (_ : V ⊨ zfcMinusTheory) xs ↦
      φ.Realize Empty.elim xs) :=
  ⟨φ, fun _ _ _ _ ↦ Iff.rfl⟩

/-- Conjunction closure for `UniformFODef`. -/
theorem and {n : ℕ}
    {P Q : ∀ (V : Type u) [Language.set.Structure V], (V ⊨ zfcMinusTheory) → (Fin n → V) → Prop}
    (hP : UniformFODef P) (hQ : UniformFODef Q) :
    UniformFODef (fun V _ hV xs ↦ P V hV xs ∧ Q V hV xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ
  ⟨φ ⊓ ψ, fun V _ hV xs ↦ by simpa using and_congr (hφ V hV xs) (hψ V hV xs)⟩

/-- Implication closure for `UniformFODef`. -/
theorem imp {n : ℕ}
    {P Q : ∀ (V : Type u) [Language.set.Structure V], (V ⊨ zfcMinusTheory) → (Fin n → V) → Prop}
    (hP : UniformFODef P) (hQ : UniformFODef Q) :
    UniformFODef (fun V _ hV xs ↦ P V hV xs → Q V hV xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ
  ⟨φ ⟹ ψ, fun V _ hV xs ↦ imp_congr (hφ V hV xs) (hψ V hV xs)⟩

/-- Negation closure for `UniformFODef`. -/
theorem not {n : ℕ}
    {P : ∀ (V : Type u) [Language.set.Structure V], (V ⊨ zfcMinusTheory) → (Fin n → V) → Prop}
    (hP : UniformFODef P) : UniformFODef (fun V _ hV xs ↦ ¬ P V hV xs) :=
  let ⟨φ, hφ⟩ := hP; ⟨∼φ, fun V _ hV xs ↦ not_congr (hφ V hV xs)⟩

/-- Existential closure for `UniformFODef`. -/
theorem ex {n : ℕ}
    {P : ∀ (V : Type u) [Language.set.Structure V],
      (V ⊨ zfcMinusTheory) → (Fin (n + 1) → V) → Prop}
    (hP : UniformFODef P) : UniformFODef (fun V _ hV xs ↦ ∃ z : V, P V hV (Fin.snoc xs z)) :=
  let ⟨φ, hφ⟩ := hP
  ⟨∃' φ, fun V _ hV xs ↦ by simpa using exists_congr fun z ↦ hφ V hV (Fin.snoc xs z)⟩

/-- Universal closure for `UniformFODef`. -/
theorem all {n : ℕ}
    {P : ∀ (V : Type u) [Language.set.Structure V],
      (V ⊨ zfcMinusTheory) → (Fin (n + 1) → V) → Prop}
    (hP : UniformFODef P) : UniformFODef (fun V _ hV xs ↦ ∀ z : V, P V hV (Fin.snoc xs z)) :=
  let ⟨φ, hφ⟩ := hP
  ⟨∀' φ, fun V _ hV xs ↦ by simpa using forall_congr' fun z ↦ hφ V hV (Fin.snoc xs z)⟩

end UniformFODef

end FirstOrder.Language

namespace ZFSet

/-- Canonical model instance `ZFSet.{u} ⊨ zfcMinusTheory`. -/
theorem model_zfcMinusTheory : ZFSet.{u} ⊨ FirstOrder.Language.zfcMinusTheory :=
  FirstOrder.Language.model_zfcMinusTheory_of_satisfiesZFMinus (fun _ _ ↦ Iff.rfl)
    SetTheory.satisfiesZFMinus_zfset_univ SetTheory.satisfiesAC_zfset_univ

end ZFSet
