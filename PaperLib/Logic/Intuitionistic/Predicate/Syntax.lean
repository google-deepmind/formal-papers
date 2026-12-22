module

public import PaperLib.Logic.Intuitionistic.Kripke
public import Mathlib.ModelTheory.Syntax

import TauCeti.ModelTheory.Term.Substitution

/-!
# Intuitionistic First-Order Syntax

Syntax, free-variable supports, structural operations, de Bruijn bound-variable substitution,
variable opening and abstraction, universal closure, propositional embeddings, and canonical
intermediate predicate formulas for intuitionistic first-order logic over an arbitrary
language `L : Language.{u, v}` and free-variable type `α : Type u'`.

## Main declarations

- `FirstOrder.Language.IntBoundedFormula`, `FirstOrder.Language.IntFormula`,
  `FirstOrder.Language.IntSentence`: intuitionistic bounded formulas with primitive `falsum`,
  `rel`, `and`, `or`, `imp`, `all`, and `ex`, together with formulas and sentences.
- `FirstOrder.Language.IntBoundedFormula.top`, `FirstOrder.Language.IntBoundedFormula.neg`,
  `FirstOrder.Language.IntBoundedFormula.biimp`,
  `FirstOrder.Language.IntBoundedFormula.freeVarFinset`: derived intuitionistic connectives and
  finite free-variable supports.
- `FirstOrder.Language.IntBoundedFormula.mapTermRel`,
  `FirstOrder.Language.IntBoundedFormula.castLE`, `FirstOrder.Language.IntBoundedFormula.liftAt`,
  `FirstOrder.Language.IntBoundedFormula.relabel`,
  `FirstOrder.Language.IntBoundedFormula.relabelEquiv`,
  `FirstOrder.Language.IntBoundedFormula.subst`,
  `FirstOrder.Language.IntBoundedFormula.substFree`: functorial renaming, bound-level lifting,
  and free-variable substitution.
- `FirstOrder.Language.substBoundVar`, `FirstOrder.Language.Term.substBound`,
  `FirstOrder.Language.IntBoundedFormula.substBound`,
  `FirstOrder.Language.IntBoundedFormula.substIdx`,
  `FirstOrder.Language.IntBoundedFormula.substLast`,
  `FirstOrder.Language.IntBoundedFormula.openVar`,
  `FirstOrder.Language.IntBoundedFormula.abstractVar`: simultaneous and single-index de Bruijn
  bound-variable substitution, variable opening, and variable abstraction with roundtrip and
  freshness theorems (`openVar_abstractVar`, `abstractVar_openVar`,
  `substLast_abstractVar_eq_substFree`, `substIdx_liftAt_one_succ`).
- `FirstOrder.Language.IntBoundedFormula.alls`,
  `FirstOrder.Language.IntBoundedFormula.univCloseList`, `IntFormula.toFirstOrder`,
  `FirstOrder.Language.IntBoundedFormula.cdFormula`,
  `FirstOrder.Language.IntBoundedFormula.frobeniusFormula`,
  `FirstOrder.Language.IntBoundedFormula.dummettFormula`,
  `FirstOrder.Language.IntBoundedFormula.gdmFormula`,
  `FirstOrder.Language.IntBoundedFormula.cdFormulaVar`: universal closure, propositional embedding,
  and canonical intermediate predicate axioms.

## References

* A. Avron (1987, 1991, 1996), hypersequent calculi HLK/HLJ/HLJ'/(com) papers (e.g.
  'Hypersequents, logical consequence and intermediate logics for concurrency', Ann. Math.
  Artif. Intell. 4, 1991) — mentioned inline in Hypersequent.lean but lacking a '## References'
  docstring.
* M. Dummett (1959), 'A propositional calculus with denumerable matrix', J. Symbolic Logic
  24(2), 97-106 — classical reference for Gödel-Dummett logic (GDProvable) missing in
  Hypersequent.lean.
* Takuma Imamura, Shuya Matsumoto, Shin Quawai, *Hypersequent Calculi for Intermediate Predicate
  Logics*, arXiv:2109.09591 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u u' v v' w u₂ v₂

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. Intuitionistic Bounded Formulas, Formulas, and Sentences -/

/-- Intuitionistic bounded first-order formulas over a language `L : Language.{u, v}` with free
variables indexed by `α : Type u'` and `n` in-scope bound variables indexed by `Fin n`. -/
inductive IntBoundedFormula (L : Language.{u, v}) (α : Type u') : ℕ → Type max u v u' where
  /-- Syntactic falsum `⊥`. -/
  | falsum {n : ℕ} : IntBoundedFormula L α n
  /-- Atomic relational formula `R(ts 0, ..., ts (l - 1))`. -/
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      IntBoundedFormula L α n
  /-- Intuitionistic conjunction `φ ∧ ψ`. -/
  | and {n : ℕ} (φ ψ : IntBoundedFormula L α n) : IntBoundedFormula L α n
  /-- Intuitionistic disjunction `φ ∨ ψ`. -/
  | or {n : ℕ} (φ ψ : IntBoundedFormula L α n) : IntBoundedFormula L α n
  /-- Intuitionistic implication `φ → ψ`. -/
  | imp {n : ℕ} (φ ψ : IntBoundedFormula L α n) : IntBoundedFormula L α n
  /-- Universal quantification `∀ x, φ`. -/
  | all {n : ℕ} (φ : IntBoundedFormula L α (n + 1)) : IntBoundedFormula L α n
  /-- Existential quantification `∃ x, φ`. -/
  | ex {n : ℕ} (φ : IntBoundedFormula L α (n + 1)) : IntBoundedFormula L α n

/-- `L.IntFormula α` is the type of intuitionistic first-order formulas over `L` with free
variables indexed by `α` and no bound variables in scope. -/
abbrev IntFormula (L : Language.{u, v}) (α : Type u') :=
  L.IntBoundedFormula α 0

/-- `L.IntSentence` is an intuitionistic first-order sentence over `L` with no free variables. -/
abbrev IntSentence (L : Language.{u, v}) :=
  L.IntFormula Empty

namespace IntBoundedFormula

/-! ### 2. Derived Connectives and Free-Variable Supports -/

section Connectives

variable {L : Language.{u, v}} {α : Type u'} {n : ℕ}

/-- Default inhabitant `falsum` of `L.IntBoundedFormula α n`. -/
instance instInhabited : Inhabited (L.IntBoundedFormula α n) := ⟨falsum⟩
/-- `Bot` instance on `L.IntBoundedFormula α n`, given by `falsum`. -/
instance instBot : Bot (L.IntBoundedFormula α n) := ⟨falsum⟩
/-- Definitional unfolding of `⊥` on `L.IntBoundedFormula α n`. -/
@[grind =] lemma bot_def : (⊥ : L.IntBoundedFormula α n) = falsum := rfl
/-- Syntactic verum `⊤ := ⊥ → ⊥`. -/
def top : L.IntBoundedFormula α n := falsum.imp falsum
/-- Definitional unfolding of `IntBoundedFormula.top`. -/
@[grind =] lemma top_def : (top : L.IntBoundedFormula α n) = falsum.imp falsum := rfl
/-- Syntactic intuitionistic negation `¬φ := φ → ⊥`. -/
def neg (φ : L.IntBoundedFormula α n) : L.IntBoundedFormula α n := φ.imp falsum
/-- Definitional unfolding of `IntBoundedFormula.neg`. -/
@[grind =] lemma neg_def (φ : L.IntBoundedFormula α n) : φ.neg = φ.imp falsum := rfl
/-- Syntactic intuitionistic negation `IntBoundedFormula.neg` is injective. -/
@[simp, grind =] lemma neg_inj {φ ψ : L.IntBoundedFormula α n} : φ.neg = ψ.neg ↔ φ = ψ :=
  ⟨fun h ↦ (imp.inj h).1, congrArg neg⟩
/-- Syntactic intuitionistic bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def biimp (φ ψ : L.IntBoundedFormula α n) : L.IntBoundedFormula α n :=
  (φ.imp ψ).and (ψ.imp φ)
/-- Definitional unfolding of `IntBoundedFormula.biimp`. -/
@[grind =] lemma biimp_def (φ ψ : L.IntBoundedFormula α n) :
    φ.biimp ψ = (φ.imp ψ).and (ψ.imp φ) := rfl
/-- `falsum` and `top` are syntactically distinct intuitionistic bounded formulas. -/
theorem falsum_ne_top : (falsum : L.IntBoundedFormula α n) ≠ top := nofun
/-- `⊥` and `top` are syntactically distinct intuitionistic bounded formulas. -/
theorem bot_ne_top : (⊥ : L.IntBoundedFormula α n) ≠ top := nofun
/-- Every carrier `L.IntBoundedFormula α n` is nontrivial (`⊥ ≠ top`). -/
instance instNontrivial : Nontrivial (L.IntBoundedFormula α n) := ⟨⟨⊥, top, bot_ne_top⟩⟩

end Connectives

section FreeVarFinset

variable {L : Language.{u, v}} {α : Type u'} [DecidableEq α] {n : ℕ}

/-- Finite set of free variables occurring in `φ : L.IntBoundedFormula α n`. -/
def freeVarFinset : ∀ {n : ℕ}, L.IntBoundedFormula α n → Finset α
  | _, falsum => ∅
  | _, rel _R ts => Finset.univ.biUnion fun i ↦ (ts i).varFinsetLeft
  | _, and φ ψ | _, or φ ψ | _, imp φ ψ => φ.freeVarFinset ∪ ψ.freeVarFinset
  | _, all φ | _, ex φ => φ.freeVarFinset
@[simp, grind =] theorem freeVarFinset_falsum :
    (falsum : L.IntBoundedFormula α n).freeVarFinset = ∅ := rfl
@[simp, grind =] theorem freeVarFinset_bot :
    (⊥ : L.IntBoundedFormula α n).freeVarFinset = ∅ := rfl
@[simp, grind =] theorem freeVarFinset_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).freeVarFinset = Finset.univ.biUnion fun i ↦ (ts i).varFinsetLeft := rfl
@[simp, grind =] theorem freeVarFinset_and (φ ψ : L.IntBoundedFormula α n) :
    (φ.and ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := rfl
@[simp, grind =] theorem freeVarFinset_or (φ ψ : L.IntBoundedFormula α n) :
    (φ.or ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := rfl
@[simp, grind =] theorem freeVarFinset_imp (φ ψ : L.IntBoundedFormula α n) :
    (φ.imp ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := rfl
@[simp, grind =] theorem freeVarFinset_all (φ : L.IntBoundedFormula α (n + 1)) :
    φ.all.freeVarFinset = φ.freeVarFinset := rfl
@[simp, grind =] theorem freeVarFinset_ex (φ : L.IntBoundedFormula α (n + 1)) :
    φ.ex.freeVarFinset = φ.freeVarFinset := rfl
@[simp, grind =] theorem freeVarFinset_top :
    (top : L.IntBoundedFormula α n).freeVarFinset = ∅ := by simp [top_def]
@[simp, grind =] theorem freeVarFinset_neg (φ : L.IntBoundedFormula α n) :
    φ.neg.freeVarFinset = φ.freeVarFinset := by simp [neg_def]
@[simp, grind =] theorem freeVarFinset_biimp (φ ψ : L.IntBoundedFormula α n) :
    (φ.biimp ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  simp [biimp_def, Finset.union_comm ψ.freeVarFinset]

end FreeVarFinset

/-! ### 3. Structural Operations: `mapTermRel`, `castLE`, `liftAt`, `relabel`, `subst` -/

section MapTermRel

variable {L : Language.{u, v}} {L' : Language.{u₂, v₂}} {α : Type u'} {β : Type v'}

/-- Maps intuitionistic bounded formulas along operations on terms, relation symbols, and
quantifier-body arity adjustments. -/
def mapTermRel {g : ℕ → ℕ}
    (ft : ∀ n, L.Term (α ⊕ Fin n) → L'.Term (β ⊕ Fin (g n)))
    (fr : ∀ n, L.Relations n → L'.Relations n)
    (h : ∀ n, L'.IntBoundedFormula β (g (n + 1)) → L'.IntBoundedFormula β (g n + 1)) :
    ∀ {n : ℕ}, L.IntBoundedFormula α n → L'.IntBoundedFormula β (g n)
  | _, falsum => falsum
  | _, rel R ts => rel (fr _ R) fun i ↦ ft _ (ts i)
  | _, and φ₁ φ₂ => (φ₁.mapTermRel ft fr h).and (φ₂.mapTermRel ft fr h)
  | _, or φ₁ φ₂ => (φ₁.mapTermRel ft fr h).or (φ₂.mapTermRel ft fr h)
  | _, imp φ₁ φ₂ => (φ₁.mapTermRel ft fr h).imp (φ₂.mapTermRel ft fr h)
  | n, all φ => (h n (φ.mapTermRel ft fr h)).all
  | n, ex φ => (h n (φ.mapTermRel ft fr h)).ex

end MapTermRel

section CastLELiftAt

variable {L : Language.{u, v}} {α : Type u'} {k m n : ℕ}

/-- Weakens bound-variable scope of `L.IntBoundedFormula α m` to `L.IntBoundedFormula α n`
for `m ≤ n`. -/
def castLE : ∀ {m n : ℕ} (_h : m ≤ n), L.IntBoundedFormula α m → L.IntBoundedFormula α n
  | _, _, _, falsum => falsum
  | _, _, h, rel R ts => rel R (Term.relabel (Sum.map id (Fin.castLE h)) ∘ ts)
  | _, _, h, and φ₁ φ₂ => (φ₁.castLE h).and (φ₂.castLE h)
  | _, _, h, or φ₁ φ₂ => (φ₁.castLE h).or (φ₂.castLE h)
  | _, _, h, imp φ₁ φ₂ => (φ₁.castLE h).imp (φ₂.castLE h)
  | _, _, h, all φ => (φ.castLE (Nat.add_le_add_right h 1)).all
  | _, _, h, ex φ => (φ.castLE (Nat.add_le_add_right h 1)).ex
@[simp, grind =] theorem castLE_falsum (h : m ≤ n) :
    (falsum : L.IntBoundedFormula α m).castLE h = falsum := rfl
@[simp, grind =] theorem castLE_rel {l : ℕ} (h : m ≤ n) (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin m)) :
    (rel R ts).castLE h = rel R (Term.relabel (Sum.map id (Fin.castLE h)) ∘ ts) := rfl
@[simp, grind =] theorem castLE_and (h : m ≤ n) (φ ψ : L.IntBoundedFormula α m) :
    (φ.and ψ).castLE h = (φ.castLE h).and (ψ.castLE h) := rfl
@[simp, grind =] theorem castLE_or (h : m ≤ n) (φ ψ : L.IntBoundedFormula α m) :
    (φ.or ψ).castLE h = (φ.castLE h).or (ψ.castLE h) := rfl
@[simp, grind =] theorem castLE_imp (h : m ≤ n) (φ ψ : L.IntBoundedFormula α m) :
    (φ.imp ψ).castLE h = (φ.castLE h).imp (ψ.castLE h) := rfl
@[simp, grind =] theorem castLE_all (h : m ≤ n) (φ : L.IntBoundedFormula α (m + 1)) :
    φ.all.castLE h = (φ.castLE (Nat.add_le_add_right h 1)).all := rfl
@[simp, grind =] theorem castLE_ex (h : m ≤ n) (φ : L.IntBoundedFormula α (m + 1)) :
    φ.ex.castLE h = (φ.castLE (Nat.add_le_add_right h 1)).ex := rfl
/-- Reflexive `castLE` acts as the identity. -/
@[simp, grind =] theorem castLE_rfl (h : n ≤ n) (φ : L.IntBoundedFormula α n) :
    φ.castLE h = φ := by
  induction φ with
  | falsum => rfl | rel => simp [Fin.castLE_rfl]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]
/-- Transitivity of `castLE`. -/
@[simp, grind =] theorem castLE_castLE (km : k ≤ m) (mn : m ≤ n)
    (φ : L.IntBoundedFormula α k) :
    (φ.castLE km).castLE mn = φ.castLE (km.trans mn) := by
  revert m n; induction φ with
  | falsum => intro _ _ _ _; rfl
  | rel =>
    intro _ _ _ _; simp only [castLE_rel]
    rw [← Function.comp_assoc, Term.relabel_comp_relabel]; simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    intro _ _ km mn; simp [ih₁ km mn, ih₂ km mn]
  | all _ ih => intro _ _ km mn; simp only [castLE_all, ih]
  | ex _ ih => intro _ _ km mn; simp only [castLE_ex, ih]
@[simp] theorem castLE_comp_castLE (km : k ≤ m) (mn : m ≤ n) :
    (castLE mn ∘ castLE km : L.IntBoundedFormula α k → L.IntBoundedFormula α n) =
      castLE (km.trans mn) :=
  funext (castLE_castLE km mn)
private lemma varFinsetLeft_relabel_sumMap_id [DecidableEq α] {β γ : Type*} (g : β → γ)
    (t : L.Term (α ⊕ β)) : (t.relabel (Sum.map id g)).varFinsetLeft = t.varFinsetLeft := by
  induction t with | var x => cases x <;> simp | func _ _ ih => simp [ih]
/-- `castLE` preserves `freeVarFinset`. -/
@[simp, grind =] theorem freeVarFinset_castLE [DecidableEq α] (h : m ≤ n)
    (φ : L.IntBoundedFormula α m) :
    (φ.castLE h).freeVarFinset = φ.freeVarFinset := by
  induction φ generalizing n with
  | falsum => rfl | rel => simp [varFinsetLeft_relabel_sumMap_id]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]
/-- Raises all bound-variable indices greater than or equal to `m` by `n'`. -/
def liftAt : ∀ {n : ℕ} (n' _m : ℕ), L.IntBoundedFormula α n → L.IntBoundedFormula α (n + n') :=
  fun {_} n' m φ ↦
    φ.mapTermRel (fun _ t ↦ t.liftAt n' m) (fun _ ↦ id) fun _ ↦
      castLE (by rw [add_assoc, add_comm 1, add_assoc])
@[simp, grind =] theorem liftAt_falsum (n' m : ℕ) :
    (falsum : L.IntBoundedFormula α n).liftAt n' m = falsum := rfl
@[simp, grind =] theorem liftAt_rel {l : ℕ} (n' m : ℕ) (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).liftAt n' m = rel R (fun i ↦ (ts i).liftAt n' m) := rfl
@[simp, grind =] theorem liftAt_and (n' m : ℕ) (φ ψ : L.IntBoundedFormula α n) :
    (φ.and ψ).liftAt n' m = (φ.liftAt n' m).and (ψ.liftAt n' m) := rfl
@[simp, grind =] theorem liftAt_or (n' m : ℕ) (φ ψ : L.IntBoundedFormula α n) :
    (φ.or ψ).liftAt n' m = (φ.liftAt n' m).or (ψ.liftAt n' m) := rfl
@[simp, grind =] theorem liftAt_imp (n' m : ℕ) (φ ψ : L.IntBoundedFormula α n) :
    (φ.imp ψ).liftAt n' m = (φ.liftAt n' m).imp (ψ.liftAt n' m) := rfl
@[simp, grind =] theorem liftAt_all (n' m : ℕ) (φ : L.IntBoundedFormula α (n + 1)) :
    φ.all.liftAt n' m =
      ((φ.liftAt n' m).castLE (by rw [add_assoc, add_comm 1, add_assoc])).all := rfl
@[simp, grind =] theorem liftAt_ex (n' m : ℕ) (φ : L.IntBoundedFormula α (n + 1)) :
    φ.ex.liftAt n' m =
      ((φ.liftAt n' m).castLE (by rw [add_assoc, add_comm 1, add_assoc])).ex := rfl
/-- `liftAt 1 m` commutes directly with `all`. -/
theorem liftAt_one_all (m : ℕ) (φ : L.IntBoundedFormula α (n + 1)) :
    φ.all.liftAt 1 m = (φ.liftAt 1 m).all := by simp
/-- `liftAt 1 m` commutes directly with `ex`. -/
theorem liftAt_one_ex (m : ℕ) (φ : L.IntBoundedFormula α (n + 1)) :
    φ.ex.liftAt 1 m = (φ.liftAt 1 m).ex := by simp
@[simp, grind =] theorem liftAt_top (n' m : ℕ) :
    (top : L.IntBoundedFormula α n).liftAt n' m = top := rfl
@[simp, grind =] theorem liftAt_neg (n' m : ℕ) (φ : L.IntBoundedFormula α n) :
    φ.neg.liftAt n' m = (φ.liftAt n' m).neg := rfl
@[simp, grind =] theorem liftAt_biimp (n' m : ℕ) (φ ψ : L.IntBoundedFormula α n) :
    (φ.biimp ψ).liftAt n' m = (φ.liftAt n' m).biimp (ψ.liftAt n' m) := rfl
private lemma term_liftAt_zero (m : ℕ) (t : L.Term (α ⊕ Fin n)) : t.liftAt 0 m = t := by
  have hf : (Sum.map id fun i : Fin n ↦
      if ↑i < m then Fin.castAdd 0 i else Fin.addNat i 0) = (id : α ⊕ Fin n → α ⊕ Fin n) := by
    ext x; rcases x with a | i
    · rfl
    · simp only [Sum.map_inr, id_eq]; split_ifs <;> exact congrArg Sum.inr (Fin.ext (by simp))
  rw [Term.liftAt, hf, Term.relabel_id]
/-- Lifting bound variables by `0` leaves every bounded formula unchanged. -/
@[simp, grind =] theorem liftAt_zero (m : ℕ) (φ : L.IntBoundedFormula α n) :
    φ.liftAt 0 m = φ := by
  induction φ with
  | falsum => rfl | rel => simp [term_liftAt_zero]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]
/-- `liftAt` preserves `freeVarFinset`. -/
@[simp, grind =] theorem freeVarFinset_liftAt [DecidableEq α] (n' m : ℕ)
    (φ : L.IntBoundedFormula α n) :
    (φ.liftAt n' m).freeVarFinset = φ.freeVarFinset := by
  induction φ with
  | falsum => rfl | rel => simp [Term.liftAt, varFinsetLeft_relabel_sumMap_id]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]

end CastLELiftAt

section RelabelSubst

variable {L : Language.{u, v}} {α : Type u'} {β : Type v'} {γ : Type*} {n : ℕ}

/-- Relabels free variables of `φ : L.IntBoundedFormula α n` along `g : α → β`. -/
def relabel (g : α → β) : ∀ {n : ℕ}, L.IntBoundedFormula α n → L.IntBoundedFormula β n
  | _, φ => φ.mapTermRel (fun _ t ↦ t.relabel (Sum.map g id)) (fun _ ↦ id) fun _ ↦ id
@[simp, grind =] theorem relabel_falsum (g : α → β) :
    (falsum : L.IntBoundedFormula α n).relabel g = falsum := rfl
@[simp, grind =] theorem relabel_bot (g : α → β) :
    (⊥ : L.IntBoundedFormula α n).relabel g = ⊥ := rfl
@[simp, grind =] theorem relabel_rel (g : α → β) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).relabel g = rel R (fun i ↦ (ts i).relabel (Sum.map g id)) := rfl
@[simp, grind =] theorem relabel_and (g : α → β) (φ ψ : L.IntBoundedFormula α n) :
    (φ.and ψ).relabel g = (φ.relabel g).and (ψ.relabel g) := rfl
@[simp, grind =] theorem relabel_or (g : α → β) (φ ψ : L.IntBoundedFormula α n) :
    (φ.or ψ).relabel g = (φ.relabel g).or (ψ.relabel g) := rfl
@[simp, grind =] theorem relabel_imp (g : α → β) (φ ψ : L.IntBoundedFormula α n) :
    (φ.imp ψ).relabel g = (φ.relabel g).imp (ψ.relabel g) := rfl
@[simp, grind =] theorem relabel_all (g : α → β) (φ : L.IntBoundedFormula α (n + 1)) :
    φ.all.relabel g = (φ.relabel g).all := rfl
@[simp, grind =] theorem relabel_ex (g : α → β) (φ : L.IntBoundedFormula α (n + 1)) :
    φ.ex.relabel g = (φ.relabel g).ex := rfl
@[simp, grind =] theorem relabel_top (g : α → β) :
    (top : L.IntBoundedFormula α n).relabel g = top := rfl
@[simp, grind =] theorem relabel_neg (g : α → β) (φ : L.IntBoundedFormula α n) :
    φ.neg.relabel g = (φ.relabel g).neg := rfl
@[simp, grind =] theorem relabel_biimp (g : α → β) (φ ψ : L.IntBoundedFormula α n) :
    (φ.biimp ψ).relabel g = (φ.relabel g).biimp (ψ.relabel g) := rfl
/-- Relabeling free variables along `id` fixes every bounded formula. -/
@[simp, grind =] theorem relabel_id (φ : L.IntBoundedFormula α n) : φ.relabel id = φ := by
  induction φ with
  | falsum => rfl | rel => simp [Sum.map_id_id]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]
/-- Functorial composition law for `IntBoundedFormula.relabel`. -/
@[simp, grind =] theorem relabel_relabel (f : α → β) (g : β → γ)
    (φ : L.IntBoundedFormula α n) : (φ.relabel f).relabel g = φ.relabel (g ∘ f) := by
  induction φ with
  | falsum => rfl | rel => simp [Sum.map_comp_map]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]
/-- Relabeling free variables along `g : α ≃ β` induces an equivalence on bounded formulas. -/
def relabelEquiv (g : α ≃ β) {n : ℕ} : L.IntBoundedFormula α n ≃ L.IntBoundedFormula β n where
  toFun := relabel g
  invFun := relabel g.symm
  left_inv φ := by rw [relabel_relabel, g.symm_comp_self, relabel_id]
  right_inv φ := by rw [relabel_relabel, g.self_comp_symm, relabel_id]
@[simp, grind =] theorem relabelEquiv_apply (g : α ≃ β) (φ : L.IntBoundedFormula α n) :
    relabelEquiv g φ = φ.relabel g := rfl
@[simp, grind =] theorem relabelEquiv_symm_apply (g : α ≃ β) (φ : L.IntBoundedFormula β n) :
    (relabelEquiv g).symm φ = φ.relabel g.symm := rfl
@[simp, grind =] theorem relabelEquiv_one :
    (relabelEquiv (1 : α ≃ α) : L.IntBoundedFormula α n ≃ L.IntBoundedFormula α n) = 1 :=
  DFunLike.ext _ _ relabel_id
@[simp, grind =] theorem relabelEquiv_symm (g : α ≃ β) :
    (relabelEquiv g : L.IntBoundedFormula α n ≃ L.IntBoundedFormula β n).symm =
      relabelEquiv g.symm := rfl
@[simp, grind =] theorem relabelEquiv_trans (g₁ : α ≃ β) (g₂ : β ≃ γ) :
    ((relabelEquiv g₁ : L.IntBoundedFormula α n ≃ L.IntBoundedFormula β n).trans
      (relabelEquiv g₂)) = relabelEquiv (g₁.trans g₂) :=
  DFunLike.ext _ _ fun φ ↦ relabel_relabel g₁ g₂ φ
private lemma varFinsetLeft_relabel_sumMap [DecidableEq α] [DecidableEq β] (g : α → β)
    (t : L.Term (α ⊕ γ)) : (t.relabel (Sum.map g id)).varFinsetLeft = t.varFinsetLeft.image g := by
  induction t with
  | var x => cases x <;> simp
  | func _ _ ih =>
    ext b; simp only [Term.relabel, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_image, ih]
    exact ⟨fun ⟨i, a, ha, hb⟩ ↦ ⟨a, ⟨i, ha⟩, hb⟩, fun ⟨a, ⟨i, ha⟩, hb⟩ ↦ ⟨i, a, ha, hb⟩⟩
private lemma varFinsetLeft_relabel_inl [DecidableEq α] (t : L.Term α) :
    (t.relabel (Sum.inl : α → α ⊕ Fin n)).varFinsetLeft = t.varFinset := by
  induction t with | var _ => simp | func _ _ ih => ext a; simp [ih]
/-- Relabeling free variables along `g : α → β` maps `freeVarFinset` by `Finset.image g`. -/
@[simp, grind =] theorem freeVarFinset_relabel [DecidableEq α] [DecidableEq β] (g : α → β)
    (φ : L.IntBoundedFormula α n) :
    (φ.relabel g).freeVarFinset = φ.freeVarFinset.image g := by
  induction φ with
  | falsum => simp
  | rel =>
    ext b; simp only [relabel_rel, freeVarFinset_rel, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_image, varFinsetLeft_relabel_sumMap]
    exact ⟨fun ⟨i, a, ha, hb⟩ ↦ ⟨a, ⟨i, ha⟩, hb⟩, fun ⟨a, ⟨i, ha⟩, hb⟩ ↦ ⟨i, a, ha, hb⟩⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂, Finset.image_union]
  | all _ ih | ex _ ih => simp [ih]
/-- Substitutes the free variables of `φ : L.IntBoundedFormula α n` with terms along
`f : α → L.Term β`, leaving bound variables unchanged. -/
def subst {n : ℕ} (φ : L.IntBoundedFormula α n) (f : α → L.Term β) :
    L.IntBoundedFormula β n :=
  φ.mapTermRel (fun _ t ↦ t.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr)))
    (fun _ ↦ id) fun _ ↦ id
@[simp, grind =] theorem subst_falsum (f : α → L.Term β) :
    (falsum : L.IntBoundedFormula α n).subst f = falsum := rfl
@[simp, grind =] theorem subst_bot (f : α → L.Term β) :
    (⊥ : L.IntBoundedFormula α n).subst f = ⊥ := rfl
@[simp, grind =] theorem subst_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n))
    (f : α → L.Term β) :
    (rel R ts).subst f =
      rel R (fun i ↦ (ts i).subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr))) :=
  rfl
@[simp, grind =] theorem subst_and (φ ψ : L.IntBoundedFormula α n) (f : α → L.Term β) :
    (φ.and ψ).subst f = (φ.subst f).and (ψ.subst f) := rfl
@[simp, grind =] theorem subst_or (φ ψ : L.IntBoundedFormula α n) (f : α → L.Term β) :
    (φ.or ψ).subst f = (φ.subst f).or (ψ.subst f) := rfl
@[simp, grind =] theorem subst_imp (φ ψ : L.IntBoundedFormula α n) (f : α → L.Term β) :
    (φ.imp ψ).subst f = (φ.subst f).imp (ψ.subst f) := rfl
@[simp, grind =] theorem subst_all (φ : L.IntBoundedFormula α (n + 1)) (f : α → L.Term β) :
    φ.all.subst f = (φ.subst f).all := rfl
@[simp, grind =] theorem subst_ex (φ : L.IntBoundedFormula α (n + 1)) (f : α → L.Term β) :
    φ.ex.subst f = (φ.subst f).ex := rfl
@[simp, grind =] theorem subst_top (f : α → L.Term β) :
    (top : L.IntBoundedFormula α n).subst f = top := rfl
@[simp, grind =] theorem subst_neg (φ : L.IntBoundedFormula α n) (f : α → L.Term β) :
    φ.neg.subst f = (φ.subst f).neg := rfl
@[simp, grind =] theorem subst_biimp (φ ψ : L.IntBoundedFormula α n) (f : α → L.Term β) :
    (φ.biimp ψ).subst f = (φ.subst f).biimp (ψ.subst f) := rfl
/-- Substituting `Term.var` for free variables fixes every bounded formula. -/
@[simp, grind =] theorem subst_var (φ : L.IntBoundedFormula α n) : φ.subst Term.var = φ := by
  have hv : ∀ k, Sum.elim (Term.relabel Sum.inl ∘ (Term.var : α → L.Term α))
      (Term.var ∘ Sum.inr) = (Term.var : α ⊕ Fin k → L.Term (α ⊕ Fin k)) :=
    fun _ ↦ by ext (_ | _) <;> rfl
  induction φ with
  | falsum => rfl | @rel k _ _ _ => simp [hv k]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]
/-- Monadic associativity of free-variable substitution `IntBoundedFormula.subst`. -/
@[simp, grind =] theorem subst_subst (φ : L.IntBoundedFormula α n) (f : α → L.Term β)
    (g : β → L.Term γ) : (φ.subst f).subst g = φ.subst (fun a ↦ (f a).subst g) := by
  have hc : ∀ k,
      (fun x : α ⊕ Fin k ↦
        (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr) x).subst
          (Sum.elim (Term.relabel Sum.inl ∘ g) (Term.var ∘ Sum.inr))) =
        Sum.elim (Term.relabel Sum.inl ∘ fun a ↦ (f a).subst g) (Term.var ∘ Sum.inr) := by
    intro k; ext x; rcases x with a | i
    · simp only [Sum.elim_inl, Function.comp_apply, Term.subst_relabel, Term.relabel_subst]; rfl
    · rfl
  induction φ with
  | falsum => rfl | @rel k _ _ _ => simp [hc k]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]
/-- Relabeling free variables agrees with substituting variable terms `Term.var ∘ g`. -/
theorem relabel_eq_subst (g : α → β) (φ : L.IntBoundedFormula α n) :
    φ.relabel g = φ.subst (Term.var ∘ g) := by
  have hr : ∀ k, Sum.elim (Term.relabel Sum.inl ∘ (Term.var ∘ g)) (Term.var ∘ Sum.inr) =
      (Term.var ∘ Sum.map g id : α ⊕ Fin k → L.Term (β ⊕ Fin k)) :=
    fun _ ↦ by ext (_ | _) <;> rfl
  induction φ with
  | falsum => rfl | @rel k _ _ _ => simp [hr k, Term.relabel_eq_subst]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]
/-- Relabeling after free-variable substitution relabels the substituted terms. -/
theorem relabel_subst (φ : L.IntBoundedFormula α n) (f : α → L.Term β) (g : β → γ) :
    (φ.subst f).relabel g = φ.subst (fun a ↦ (f a).relabel g) := by
  simp [relabel_eq_subst, Term.relabel_eq_subst]
/-- Free-variable substitution after relabeling composes the substitution with the relabeling. -/
theorem subst_relabel (g : α → β) (φ : L.IntBoundedFormula α n) (f : β → L.Term γ) :
    (φ.relabel g).subst f = φ.subst (f ∘ g) := by
  simp [relabel_eq_subst]; rfl
private lemma varFinsetLeft_subst_sumElim [DecidableEq α] [DecidableEq β]
    (f : α → L.Term β) (t : L.Term (α ⊕ Fin n)) :
    (t.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr))).varFinsetLeft =
      t.varFinsetLeft.biUnion fun a ↦ (f a).varFinset := by
  induction t with
  | var x => rcases x with a | i <;> simp [varFinsetLeft_relabel_inl]
  | func _ _ ih =>
    ext b; simp only [Term.subst, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ,
      true_and, ih]
    exact ⟨fun ⟨i, a, ha, hb⟩ ↦ ⟨a, ⟨i, ha⟩, hb⟩, fun ⟨a, ⟨i, ha⟩, hb⟩ ↦ ⟨i, a, ha, hb⟩⟩
/-- Free variables of `φ.subst f` are the union of `(f a).varFinset` for `a ∈ φ.freeVarFinset`. -/
@[simp, grind =] theorem freeVarFinset_subst [DecidableEq α] [DecidableEq β]
    (φ : L.IntBoundedFormula α n) (f : α → L.Term β) :
    (φ.subst f).freeVarFinset = φ.freeVarFinset.biUnion fun a ↦ (f a).varFinset := by
  induction φ with
  | falsum => simp
  | rel =>
    ext b; simp only [subst_rel, freeVarFinset_rel, Finset.mem_biUnion, Finset.mem_univ,
      true_and, varFinsetLeft_subst_sumElim]
    exact ⟨fun ⟨i, a, ha, hb⟩ ↦ ⟨a, ⟨i, ha⟩, hb⟩, fun ⟨a, ⟨i, ha⟩, hb⟩ ↦ ⟨i, a, ha, hb⟩⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    ext b; simp only [subst_and, subst_or, subst_imp, freeVarFinset_and, freeVarFinset_or,
      freeVarFinset_imp, Finset.mem_union, Finset.mem_biUnion, ih₁, ih₂]
    exact ⟨by rintro (⟨a, ha, hb⟩ | ⟨a, ha, hb⟩) <;> exact ⟨a, by simp [ha], hb⟩,
      by rintro ⟨a, ha | ha, hb⟩ <;> [exact .inl ⟨a, ha, hb⟩; exact .inr ⟨a, ha, hb⟩]⟩
  | all _ ih | ex _ ih => simp [ih]
/-- Substitutes a single free variable `x : α` with a term `t : L.Term α` inside `φ`. -/
def substFree [DecidableEq α] (x : α) (t : L.Term α) {n : ℕ}
    (φ : L.IntBoundedFormula α n) : L.IntBoundedFormula α n :=
  φ.subst fun y ↦ if y = x then t else Term.var y
@[grind =] lemma substFree_def [DecidableEq α] (x : α) (t : L.Term α)
    (φ : L.IntBoundedFormula α n) :
    φ.substFree x t = φ.subst fun y ↦ if y = x then t else Term.var y := rfl
@[simp, grind =] theorem substFree_falsum [DecidableEq α] (x : α) (t : L.Term α) :
    (falsum : L.IntBoundedFormula α n).substFree x t = falsum := rfl
@[simp, grind =] theorem substFree_and [DecidableEq α] (x : α) (t : L.Term α)
    (φ ψ : L.IntBoundedFormula α n) :
    (φ.and ψ).substFree x t = (φ.substFree x t).and (ψ.substFree x t) := rfl
@[simp, grind =] theorem substFree_or [DecidableEq α] (x : α) (t : L.Term α)
    (φ ψ : L.IntBoundedFormula α n) :
    (φ.or ψ).substFree x t = (φ.substFree x t).or (ψ.substFree x t) := rfl
@[simp, grind =] theorem substFree_imp [DecidableEq α] (x : α) (t : L.Term α)
    (φ ψ : L.IntBoundedFormula α n) :
    (φ.imp ψ).substFree x t = (φ.substFree x t).imp (ψ.substFree x t) := rfl
@[simp, grind =] theorem substFree_all [DecidableEq α] (x : α) (t : L.Term α)
    (φ : L.IntBoundedFormula α (n + 1)) : φ.all.substFree x t = (φ.substFree x t).all := rfl
@[simp, grind =] theorem substFree_ex [DecidableEq α] (x : α) (t : L.Term α)
    (φ : L.IntBoundedFormula α (n + 1)) : φ.ex.substFree x t = (φ.substFree x t).ex := rfl
private lemma term_subst_congr_left [DecidableEq α] {n : ℕ} {f g : α → L.Term β}
    (t : L.Term (α ⊕ Fin n)) (ht : ∀ a ∈ t.varFinsetLeft, f a = g a) :
    t.subst (Sum.elim (Term.relabel Sum.inl ∘ f) (Term.var ∘ Sum.inr)) =
      t.subst (Sum.elim (Term.relabel Sum.inl ∘ g) (Term.var ∘ Sum.inr)) := by
  induction t with
  | var x => rcases x with a | i; · simp [ht a (Finset.mem_singleton_self a)]
             · rfl
  | func _ _ ih =>
    simp only [Term.subst]; congr 1; funext i
    exact ih i fun a ha ↦ ht a (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩)
/-- Congruence for `IntBoundedFormula.subst`: depends only on `f` on `φ.freeVarFinset`. -/
theorem subst_congr [DecidableEq α] {φ : L.IntBoundedFormula α n}
    {f g : α → L.Term β} (h : ∀ a ∈ φ.freeVarFinset, f a = g a) :
    φ.subst f = φ.subst g := by
  induction φ with
  | falsum => rfl
  | rel _ ts =>
    simp only [subst_rel]; congr 1; funext i
    exact term_subst_congr_left (ts i) fun a ha ↦
      h a (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩)
  | and _ _ ih₁ ih₂ =>
    simp only [freeVarFinset_and, Finset.mem_union] at h
    exact congrArg₂ and (ih₁ fun a ha ↦ h a (.inl ha)) (ih₂ fun a ha ↦ h a (.inr ha))
  | or _ _ ih₁ ih₂ =>
    simp only [freeVarFinset_or, Finset.mem_union] at h
    exact congrArg₂ or (ih₁ fun a ha ↦ h a (.inl ha)) (ih₂ fun a ha ↦ h a (.inr ha))
  | imp _ _ ih₁ ih₂ =>
    simp only [freeVarFinset_imp, Finset.mem_union] at h
    exact congrArg₂ imp (ih₁ fun a ha ↦ h a (.inl ha)) (ih₂ fun a ha ↦ h a (.inr ha))
  | all _ ih => exact congrArg all (ih h)
  | ex _ ih => exact congrArg ex (ih h)
/-- Replacing a free variable `x` that does not occur free in `φ` leaves `φ` unchanged. -/
theorem substFree_of_notMem_freeVarFinset [DecidableEq α] (x : α) (t : L.Term α)
    {φ : L.IntBoundedFormula α n} (hx : x ∉ φ.freeVarFinset) : φ.substFree x t = φ := by
  rw [substFree_def]; conv_rhs => rw [← subst_var φ]
  exact subst_congr fun a ha ↦ by simp [show a ≠ x from fun hax ↦ hx (hax ▸ ha)]
/-- Replacing `x` by `Term.var x` leaves `φ` unchanged. -/
@[simp, grind =] theorem substFree_self [DecidableEq α] (x : α)
    (φ : L.IntBoundedFormula α n) : φ.substFree x (Term.var x) = φ := by
  have hf : (fun y : α ↦ if y = x then (Term.var x : L.Term α) else Term.var y) = Term.var :=
    funext fun y ↦ by split_ifs with h <;> simp [h]
  rw [substFree_def, hf, subst_var]
/-- Free variables after `substFree x t` are bounded by `φ.freeVarFinset.erase x ∪ t.varFinset`. -/
theorem freeVarFinset_substFree [DecidableEq α] (x : α) (t : L.Term α)
    (φ : L.IntBoundedFormula α n) :
    (φ.substFree x t).freeVarFinset ⊆ φ.freeVarFinset.erase x ∪ t.varFinset := by
  intro y hy; rw [substFree_def, freeVarFinset_subst, Finset.mem_biUnion] at hy
  rcases hy with ⟨a, ha, hy⟩; by_cases hax : a = x
  · subst hax; simp only [↓reduceIte] at hy; exact Finset.mem_union_right _ hy
  · simp only [hax, ↓reduceIte, Term.varFinset, Finset.mem_singleton] at hy
    subst hy; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hax, ha⟩)

end RelabelSubst

end IntBoundedFormula

/-! ### 4. De Bruijn Bound-Variable Substitution, Opening, and Abstraction -/

section SubstBound

variable {L : Language.{u, v}} {α : Type u'}

/-- Variable substitution map keeping free variables in `α` fixed and substituting `ρ i` for
each bound variable `i : Fin n`. -/
def substBoundVar {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m)) :
    α ⊕ Fin n → L.Term (α ⊕ Fin m)
  | .inl a => Term.var (.inl a)
  | .inr i => ρ i
/-- Applies `substBoundVar ρ` to a term over `α ⊕ Fin n`. -/
def Term.substBound {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m)) (t : L.Term (α ⊕ Fin n)) :
    L.Term (α ⊕ Fin m) :=
  t.subst (substBoundVar ρ)
/-- `Term.substBound` fixes free variables `.inl a`. -/
@[simp, grind =] theorem Term.substBound_var_inl {m n : ℕ}
    (ρ : Fin n → L.Term (α ⊕ Fin m)) (a : α) :
    (Term.var (.inl a) : L.Term (α ⊕ Fin n)).substBound ρ = Term.var (.inl a) := rfl
/-- `Term.substBound` maps bound variable `.inr i` to `ρ i`. -/
@[simp, grind =] theorem Term.substBound_var_inr {m n : ℕ}
    (ρ : Fin n → L.Term (α ⊕ Fin m)) (i : Fin n) :
    (Term.var (.inr i) : L.Term (α ⊕ Fin n)).substBound ρ = ρ i := rfl
/-- `Term.substBound` commutes with function application. -/
@[simp, grind =] theorem Term.substBound_func {m n l : ℕ}
    (ρ : Fin n → L.Term (α ⊕ Fin m)) (f : L.Functions l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (Term.func f ts).substBound ρ = Term.func f fun i ↦ (ts i).substBound ρ := rfl

namespace IntBoundedFormula

/-- Simultaneous de Bruijn bound-variable substitution replacing bound variables `i : Fin n` by
terms `ρ i : L.Term (α ⊕ Fin m)`, leaving free variables in `α` fixed. -/
def substBound {m : ℕ} :
    ∀ {n : ℕ}, (Fin n → L.Term (α ⊕ Fin m)) → L.IntBoundedFormula α n → L.IntBoundedFormula α m
  | _, _, falsum => falsum
  | _, ρ, rel R ts => rel R fun i ↦ (ts i).substBound ρ
  | _, ρ, and φ₁ φ₂ => (φ₁.substBound ρ).and (φ₂.substBound ρ)
  | _, ρ, or φ₁ φ₂ => (φ₁.substBound ρ).or (φ₂.substBound ρ)
  | _, ρ, imp φ₁ φ₂ => (φ₁.substBound ρ).imp (φ₂.substBound ρ)
  | n, ρ, all φ =>
      (φ.substBound
        (Fin.snoc (fun i : Fin n ↦ (ρ i).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last m))))).all
  | n, ρ, ex φ =>
      (φ.substBound
        (Fin.snoc (fun i : Fin n ↦ (ρ i).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last m))))).ex
/-- `substBound` fixes `falsum`. -/
@[simp, grind =] theorem substBound_falsum {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m)) :
    (falsum : L.IntBoundedFormula α n).substBound ρ = falsum := rfl
/-- `substBound` acts termwise on atomic relational formulas. -/
@[simp, grind =] theorem substBound_rel {m n l : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m))
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).substBound ρ = rel R fun i ↦ (ts i).substBound ρ := rfl
/-- `substBound` commutes with conjunction. -/
@[simp, grind =] theorem substBound_and {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m))
    (φ₁ φ₂ : L.IntBoundedFormula α n) :
    (φ₁.and φ₂).substBound ρ = (φ₁.substBound ρ).and (φ₂.substBound ρ) := rfl
/-- `substBound` commutes with disjunction. -/
@[simp, grind =] theorem substBound_or {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m))
    (φ₁ φ₂ : L.IntBoundedFormula α n) :
    (φ₁.or φ₂).substBound ρ = (φ₁.substBound ρ).or (φ₂.substBound ρ) := rfl
/-- `substBound` commutes with implication. -/
@[simp, grind =] theorem substBound_imp {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m))
    (φ₁ φ₂ : L.IntBoundedFormula α n) :
    (φ₁.imp φ₂).substBound ρ = (φ₁.substBound ρ).imp (φ₂.substBound ρ) := rfl
/-- `substBound` shifts bound terms when passing under `all`. -/
@[simp, grind =] theorem substBound_all {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m))
    (φ : L.IntBoundedFormula α (n + 1)) :
    φ.all.substBound ρ =
      (φ.substBound
        (Fin.snoc (fun i : Fin n ↦ (ρ i).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last m))))).all := rfl
/-- `substBound` shifts bound terms when passing under `ex`. -/
@[simp, grind =] theorem substBound_ex {m n : ℕ} (ρ : Fin n → L.Term (α ⊕ Fin m))
    (φ : L.IntBoundedFormula α (n + 1)) :
    φ.ex.substBound ρ =
      (φ.substBound
        (Fin.snoc (fun i : Fin n ↦ (ρ i).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last m))))).ex := rfl
private lemma substBound_snoc_id (k : ℕ) :
    Fin.snoc
      (fun i : Fin k ↦ (Term.var (.inr i) : L.Term (α ⊕ Fin k)).relabel (Sum.map id Fin.castSucc))
      (Term.var (.inr (Fin.last k))) = fun i : Fin (k + 1) ↦ Term.var (.inr i) := by
  funext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp [Term.relabel]) i
/-- Substituting each bound variable `i` by `Term.var (.inr i)` leaves `φ` unchanged. -/
@[simp, grind =] theorem substBound_id {n : ℕ} (φ : L.IntBoundedFormula α n) :
    φ.substBound (fun i : Fin n ↦ Term.var (.inr i)) = φ := by
  have hv : ∀ k, substBoundVar (L := L) (α := α) (fun i : Fin k ↦ Term.var (.inr i)) =
      Term.var := fun _ ↦ by ext (_ | _) <;> rfl
  induction φ with
  | falsum => rfl | @rel k _ _ _ => simp [Term.substBound, hv k]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | @all k _ ih => rw [substBound_all, substBound_snoc_id k, ih]
  | @ex k _ ih => rw [substBound_ex, substBound_snoc_id k, ih]
private lemma substBound_snoc_comp {a b c : ℕ} (ρ : Fin a → L.Term (α ⊕ Fin b))
    (τ : Fin b → L.Term (α ⊕ Fin c)) :
    (fun i : Fin (a + 1) ↦
      ((Fin.snoc (fun j : Fin a ↦ (ρ j).relabel (Sum.map id Fin.castSucc))
        (Term.var (.inr (Fin.last b))) : Fin (a + 1) → L.Term (α ⊕ Fin (b + 1))) i).substBound
        (Fin.snoc (fun j : Fin b ↦ (τ j).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last c))))) =
      Fin.snoc (fun i : Fin a ↦ ((ρ i).substBound τ).relabel (Sum.map id Fin.castSucc))
        (Term.var (.inr (Fin.last c))) := by
  funext i
  refine Fin.lastCases (by simp [Term.substBound, Term.subst, substBoundVar]) (fun _ ↦ ?_) i
  simp only [Fin.snoc_castSucc, Term.substBound, Term.relabel_subst, Term.subst_relabel]
  congr 1; funext x; cases x with | inl _ => rfl | inr _ => simp [substBoundVar, Sum.map]
/-- Composition law for simultaneous bound-variable substitution `IntBoundedFormula.substBound`. -/
theorem substBound_substBound {n m k : ℕ} (φ : L.IntBoundedFormula α n)
    (ρ : Fin n → L.Term (α ⊕ Fin m)) (τ : Fin m → L.Term (α ⊕ Fin k)) :
    (φ.substBound ρ).substBound τ = φ.substBound (fun i ↦ (ρ i).substBound τ) := by
  have hc : ∀ {a b c} (ρ : Fin a → L.Term (α ⊕ Fin b)) (τ : Fin b → L.Term (α ⊕ Fin c)),
      (fun x : α ⊕ Fin a ↦ (substBoundVar ρ x).subst (substBoundVar τ)) =
        substBoundVar fun i ↦ (ρ i).substBound τ := fun _ _ ↦ by ext (_ | _) <;> rfl
  induction φ generalizing m k with
  | falsum => rfl | rel => simp [Term.substBound, hc]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih => simp only [substBound_all, ih, substBound_snoc_comp]
  | ex _ ih => simp only [substBound_ex, ih, substBound_snoc_comp]

/-! #### Single-index `substIdx`, `substLast`, `openVar`, and `abstractVar` -/

/-- Variable substitution map replacing bound variable `k ≤ n` by `u : L.Term (α ⊕ Fin k)` and
decrementing bound variables `> k` by `1`, keeping free variables in `α` unchanged. -/
def substIdxVar {k n : ℕ} (hk : k ≤ n) (u : L.Term (α ⊕ Fin k)) :
    α ⊕ Fin (n + 1) → L.Term (α ⊕ Fin n)
  | .inl a => Term.var (.inl a)
  | .inr i =>
    if hlt : i.val < k then Term.var (.inr ⟨i.val, by omega⟩)
    else if _ : i.val = k then u.relabel (Sum.map id (Fin.castLE hk))
    else Term.var (.inr ⟨i.val - 1, by omega⟩)
/-- Substitutes `u : L.Term (α ⊕ Fin k)` for bound variable `k ≤ n` inside a bounded formula
`φ : L.IntBoundedFormula α (n + 1)`. -/
def substIdx {k : ℕ} :
    ∀ {n : ℕ}, k ≤ n → L.IntBoundedFormula α (n + 1) → L.Term (α ⊕ Fin k) →
      L.IntBoundedFormula α n
  | _, _, falsum, _ => falsum
  | _, hk, rel R ts, u => rel R fun i ↦ (ts i).subst (substIdxVar hk u)
  | _, hk, and φ₁ φ₂, u => (φ₁.substIdx hk u).and (φ₂.substIdx hk u)
  | _, hk, or φ₁ φ₂, u => (φ₁.substIdx hk u).or (φ₂.substIdx hk u)
  | _, hk, imp φ₁ φ₂, u => (φ₁.substIdx hk u).imp (φ₂.substIdx hk u)
  | _, hk, all φ, u => (φ.substIdx (hk.trans (Nat.le_succ _)) u).all
  | _, hk, ex φ, u => (φ.substIdx (hk.trans (Nat.le_succ _)) u).ex

section SingleIndexLemmas

variable {k n : ℕ}

@[simp, grind =] theorem substIdx_falsum (hk : k ≤ n) (u : L.Term (α ⊕ Fin k)) :
    (falsum : L.IntBoundedFormula α (n + 1)).substIdx hk u = falsum := by simp [substIdx]
@[simp, grind =] theorem substIdx_rel {l : ℕ} (hk : k ≤ n) (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin (n + 1))) (u : L.Term (α ⊕ Fin k)) :
    (rel R ts).substIdx hk u = rel R fun i ↦ (ts i).subst (substIdxVar hk u) := by
  simp [substIdx]
@[simp, grind =] theorem substIdx_and (hk : k ≤ n) (φ₁ φ₂ : L.IntBoundedFormula α (n + 1))
    (u : L.Term (α ⊕ Fin k)) :
    (φ₁.and φ₂).substIdx hk u = (φ₁.substIdx hk u).and (φ₂.substIdx hk u) := by simp [substIdx]
@[simp, grind =] theorem substIdx_or (hk : k ≤ n) (φ₁ φ₂ : L.IntBoundedFormula α (n + 1))
    (u : L.Term (α ⊕ Fin k)) :
    (φ₁.or φ₂).substIdx hk u = (φ₁.substIdx hk u).or (φ₂.substIdx hk u) := by simp [substIdx]
@[simp, grind =] theorem substIdx_imp (hk : k ≤ n) (φ₁ φ₂ : L.IntBoundedFormula α (n + 1))
    (u : L.Term (α ⊕ Fin k)) :
    (φ₁.imp φ₂).substIdx hk u = (φ₁.substIdx hk u).imp (φ₂.substIdx hk u) := by simp [substIdx]
@[simp, grind =] theorem substIdx_all (hk : k ≤ n)
    (φ : L.IntBoundedFormula α (n + 1 + 1)) (u : L.Term (α ⊕ Fin k)) :
    φ.all.substIdx hk u = (φ.substIdx (hk.trans (Nat.le_succ _)) u).all := by simp [substIdx]
@[simp, grind =] theorem substIdx_ex (hk : k ≤ n)
    (φ : L.IntBoundedFormula α (n + 1 + 1)) (u : L.Term (α ⊕ Fin k)) :
    φ.ex.substIdx hk u = (φ.substIdx (hk.trans (Nat.le_succ _)) u).ex := by simp [substIdx]
@[simp, grind =] theorem substIdx_top (hk : k ≤ n) (u : L.Term (α ⊕ Fin k)) :
    (top : L.IntBoundedFormula α (n + 1)).substIdx hk u = top := by simp [top_def]
@[simp, grind =] theorem substIdx_neg (hk : k ≤ n) (φ : L.IntBoundedFormula α (n + 1))
    (u : L.Term (α ⊕ Fin k)) :
    φ.neg.substIdx hk u = (φ.substIdx hk u).neg := by simp [neg_def]
@[simp, grind =] theorem substIdx_biimp (hk : k ≤ n) (φ₁ φ₂ : L.IntBoundedFormula α (n + 1))
    (u : L.Term (α ⊕ Fin k)) :
    (φ₁.biimp φ₂).substIdx hk u = (φ₁.substIdx hk u).biimp (φ₂.substIdx hk u) := by
  simp [biimp_def]
/-- Substitutes `u : L.Term (α ⊕ Fin k)` for the outermost bound variable `Fin.last k` in
`φ : L.IntBoundedFormula α (k + 1)`. -/
def substLast {k : ℕ} (φ : L.IntBoundedFormula α (k + 1)) (u : L.Term (α ⊕ Fin k)) :
    L.IntBoundedFormula α k :=
  φ.substIdx le_rfl u
@[grind =] lemma substLast_def (φ : L.IntBoundedFormula α (k + 1)) (u : L.Term (α ⊕ Fin k)) :
    φ.substLast u = φ.substIdx le_rfl u := rfl
@[simp, grind =] theorem substLast_falsum (u : L.Term (α ⊕ Fin k)) :
    (falsum : L.IntBoundedFormula α (k + 1)).substLast u = falsum := by simp [substLast_def]
@[simp, grind =] theorem substLast_bot (u : L.Term (α ⊕ Fin k)) :
    (⊥ : L.IntBoundedFormula α (k + 1)).substLast u = ⊥ := by simp [substLast_def, bot_def]
@[simp, grind =] theorem substLast_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin (k + 1))) (u : L.Term (α ⊕ Fin k)) :
    (rel R ts).substLast u = rel R fun i ↦ (ts i).subst (substIdxVar le_rfl u) := by
  simp [substLast_def]
@[simp, grind =] theorem substLast_and (φ₁ φ₂ : L.IntBoundedFormula α (k + 1))
    (u : L.Term (α ⊕ Fin k)) :
    (φ₁.and φ₂).substLast u = (φ₁.substLast u).and (φ₂.substLast u) := by simp [substLast_def]
@[simp, grind =] theorem substLast_or (φ₁ φ₂ : L.IntBoundedFormula α (k + 1))
    (u : L.Term (α ⊕ Fin k)) :
    (φ₁.or φ₂).substLast u = (φ₁.substLast u).or (φ₂.substLast u) := by simp [substLast_def]
@[simp, grind =] theorem substLast_imp (φ₁ φ₂ : L.IntBoundedFormula α (k + 1))
    (u : L.Term (α ⊕ Fin k)) :
    (φ₁.imp φ₂).substLast u = (φ₁.substLast u).imp (φ₂.substLast u) := by simp [substLast_def]
@[simp, grind =] theorem substLast_all (φ : L.IntBoundedFormula α (k + 1 + 1))
    (u : L.Term (α ⊕ Fin k)) :
    φ.all.substLast u = (φ.substIdx (Nat.le_succ k) u).all := by simp [substLast_def]
@[simp, grind =] theorem substLast_ex (φ : L.IntBoundedFormula α (k + 1 + 1))
    (u : L.Term (α ⊕ Fin k)) :
    φ.ex.substLast u = (φ.substIdx (Nat.le_succ k) u).ex := by simp [substLast_def]
@[simp, grind =] theorem substLast_top (u : L.Term (α ⊕ Fin k)) :
    (top : L.IntBoundedFormula α (k + 1)).substLast u = top := by simp [top_def]
@[simp, grind =] theorem substLast_neg (φ : L.IntBoundedFormula α (k + 1))
    (u : L.Term (α ⊕ Fin k)) : φ.neg.substLast u = (φ.substLast u).neg := by simp [neg_def]
@[simp, grind =] theorem substLast_biimp (φ₁ φ₂ : L.IntBoundedFormula α (k + 1))
    (u : L.Term (α ⊕ Fin k)) :
    (φ₁.biimp φ₂).substLast u = (φ₁.substLast u).biimp (φ₂.substLast u) := by simp [biimp_def]
private lemma substIdxVar_succ_eq_snoc (hk : k ≤ n) (u : L.Term (α ⊕ Fin k)) :
    (fun i : Fin (n + 2) ↦ substIdxVar (hk.trans (Nat.le_succ n)) u (.inr i)) =
      Fin.snoc (fun i : Fin (n + 1) ↦
        (substIdxVar hk u (.inr i)).relabel (Sum.map id Fin.castSucc))
        (Term.var (.inr (Fin.last n))) := by
  funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Nat.succ_eq_add_one, Fin.snoc_last, substIdxVar, Fin.val_last,
      show ¬ (n + 1 < k) by omega, show ¬ (n + 1 = k) by omega, ↓reduceDIte, Nat.add_sub_cancel]
    rfl
  · simp only [Fin.snoc_castSucc, substIdxVar, Fin.val_castSucc]; split_ifs with hlt heq
    · simp [Term.relabel]
    · rw [Term.relabel_relabel]; congr 1; ext x; cases x <;> rfl
    · simp [Term.relabel]
private lemma substIdx_eq_substBound_aux {k : ℕ} :
    ∀ {n : ℕ} (hk : k ≤ n) (ψ : L.IntBoundedFormula α (n + 1)) (u : L.Term (α ⊕ Fin k)),
      ψ.substIdx hk u = ψ.substBound (fun i : Fin (n + 1) ↦ substIdxVar hk u (.inr i))
  | _, _, .falsum, _ => by simp
  | _, hk, .rel R ts, u => by
    simp only [substIdx_rel, substBound_rel, Term.substBound]
    congr 1; funext i; congr 1; ext x; cases x <;> rfl
  | _, hk, .and φ₁ φ₂, u => by
    simp [substIdx_eq_substBound_aux hk φ₁ u, substIdx_eq_substBound_aux hk φ₂ u]
  | _, hk, .or φ₁ φ₂, u => by
    simp [substIdx_eq_substBound_aux hk φ₁ u, substIdx_eq_substBound_aux hk φ₂ u]
  | _, hk, .imp φ₁ φ₂, u => by
    simp [substIdx_eq_substBound_aux hk φ₁ u, substIdx_eq_substBound_aux hk φ₂ u]
  | _, hk, .all φ, u => by
    simp only [substIdx_all, substBound_all]
    rw [substIdx_eq_substBound_aux (hk.trans (Nat.le_succ _)) φ u, substIdxVar_succ_eq_snoc]
  | _, hk, .ex φ, u => by
    simp only [substIdx_ex, substBound_ex]
    rw [substIdx_eq_substBound_aux (hk.trans (Nat.le_succ _)) φ u, substIdxVar_succ_eq_snoc]
/-- `substLast` agrees with `substBound` along `Fin.snoc (fun i ↦ Term.var (.inr i)) u`. -/
theorem substLast_eq_substBound (φ : L.IntBoundedFormula α (k + 1)) (u : L.Term (α ⊕ Fin k)) :
    φ.substLast u = φ.substBound (Fin.snoc (fun i : Fin k ↦ Term.var (.inr i)) u) := by
  rw [substLast_def, substIdx_eq_substBound_aux le_rfl φ u]; congr 1; funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [substIdxVar, Fin.castLE_rfl]
/-- Opens the outermost bound variable of `φ : L.IntBoundedFormula α (n + 1)` as `x : α`. -/
def openVar (x : α) {n : ℕ} (φ : L.IntBoundedFormula α (n + 1)) : L.IntBoundedFormula α n :=
  φ.substLast (Term.var (.inl x))
@[grind =] lemma openVar_def (x : α) (φ : L.IntBoundedFormula α (n + 1)) :
    φ.openVar x = φ.substLast (Term.var (.inl x)) := rfl
@[simp, grind =] theorem openVar_falsum (x : α) :
    (falsum : L.IntBoundedFormula α (n + 1)).openVar x = falsum := by simp [openVar_def]
@[simp, grind =] theorem openVar_and (x : α) (φ ψ : L.IntBoundedFormula α (n + 1)) :
    (φ.and ψ).openVar x = (φ.openVar x).and (ψ.openVar x) := by simp [openVar_def]
@[simp, grind =] theorem openVar_or (x : α) (φ ψ : L.IntBoundedFormula α (n + 1)) :
    (φ.or ψ).openVar x = (φ.openVar x).or (ψ.openVar x) := by simp [openVar_def]
@[simp, grind =] theorem openVar_imp (x : α) (φ ψ : L.IntBoundedFormula α (n + 1)) :
    (φ.imp ψ).openVar x = (φ.openVar x).imp (ψ.openVar x) := by simp [openVar_def]
@[simp, grind =] theorem openVar_top (x : α) :
    (top : L.IntBoundedFormula α (n + 1)).openVar x = top := by simp [openVar_def]
@[simp, grind =] theorem openVar_neg (x : α) (φ : L.IntBoundedFormula α (n + 1)) :
    φ.neg.openVar x = (φ.openVar x).neg := by simp [openVar_def]
/-- Variable relabeling map abstracting free variable `x : α` at bound index `k ≤ n` and
lifting bound indices `≥ k` by `1`. -/
def abstractIdxVar [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x : α) :
    α ⊕ Fin n → α ⊕ Fin (n + 1)
  | .inl a => if a = x then .inr ⟨k, Nat.lt_succ_of_le hk⟩ else .inl a
  | .inr i =>
    if hlt : i.val < k then .inr ⟨i.val, Nat.lt_succ_of_lt (lt_of_lt_of_le hlt hk)⟩
    else .inr i.succ
/-- Abstracts free variable `x : α` at bound index `k ≤ n` inside `φ : L.IntBoundedFormula α n`.
-/
def abstractIdx [DecidableEq α] {k : ℕ} :
    ∀ {n : ℕ}, k ≤ n → α → L.IntBoundedFormula α n → L.IntBoundedFormula α (n + 1)
  | _, _, _, falsum => falsum
  | _, hk, x, rel R ts => rel R fun i ↦ (ts i).relabel (abstractIdxVar hk x)
  | _, hk, x, and φ₁ φ₂ => (φ₁.abstractIdx hk x).and (φ₂.abstractIdx hk x)
  | _, hk, x, or φ₁ φ₂ => (φ₁.abstractIdx hk x).or (φ₂.abstractIdx hk x)
  | _, hk, x, imp φ₁ φ₂ => (φ₁.abstractIdx hk x).imp (φ₂.abstractIdx hk x)
  | _, hk, x, all φ => (φ.abstractIdx (hk.trans (Nat.le_succ _)) x).all
  | _, hk, x, ex φ => (φ.abstractIdx (hk.trans (Nat.le_succ _)) x).ex
/-- Abstracts free variable `x : α` to the outermost bound slot `Fin.last n` in
`φ : L.IntBoundedFormula α n`. -/
def abstractVar [DecidableEq α] (x : α) :
    ∀ {n : ℕ}, L.IntBoundedFormula α n → L.IntBoundedFormula α (n + 1)
  | _, φ => φ.abstractIdx le_rfl x
@[grind =] lemma abstractVar_def [DecidableEq α] (x : α) (φ : L.IntBoundedFormula α n) :
    φ.abstractVar x = φ.abstractIdx le_rfl x := rfl
@[simp, grind =] theorem abstractVar_falsum [DecidableEq α] (x : α) :
    (falsum : L.IntBoundedFormula α n).abstractVar x = falsum := rfl
@[simp, grind =] theorem abstractVar_rel [DecidableEq α] (x : α) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).abstractVar x = rel R fun i ↦ (ts i).relabel (abstractIdxVar le_rfl x) := rfl
@[simp, grind =] theorem abstractVar_and [DecidableEq α] (x : α) (φ ψ : L.IntBoundedFormula α n) :
    (φ.and ψ).abstractVar x = (φ.abstractVar x).and (ψ.abstractVar x) := rfl
@[simp, grind =] theorem abstractVar_or [DecidableEq α] (x : α) (φ ψ : L.IntBoundedFormula α n) :
    (φ.or ψ).abstractVar x = (φ.abstractVar x).or (ψ.abstractVar x) := rfl
@[simp, grind =] theorem abstractVar_imp [DecidableEq α] (x : α) (φ ψ : L.IntBoundedFormula α n) :
    (φ.imp ψ).abstractVar x = (φ.abstractVar x).imp (ψ.abstractVar x) := rfl
@[simp, grind =] theorem abstractVar_all [DecidableEq α] (x : α)
    (φ : L.IntBoundedFormula α (n + 1)) :
    φ.all.abstractVar x = (φ.abstractIdx (Nat.le_succ n) x).all := rfl
@[simp, grind =] theorem abstractVar_ex [DecidableEq α] (x : α)
    (φ : L.IntBoundedFormula α (n + 1)) :
    φ.ex.abstractVar x = (φ.abstractIdx (Nat.le_succ n) x).ex := rfl
@[simp, grind =] theorem abstractVar_top [DecidableEq α] (x : α) :
    (top : L.IntBoundedFormula α n).abstractVar x = top := rfl
@[simp, grind =] theorem abstractVar_neg [DecidableEq α] (x : α) (φ : L.IntBoundedFormula α n) :
    φ.neg.abstractVar x = (φ.abstractVar x).neg := rfl
@[simp, grind =] theorem abstractVar_biimp [DecidableEq α] (x : α)
    (φ ψ : L.IntBoundedFormula α n) :
    (φ.biimp ψ).abstractVar x = (φ.abstractVar x).biimp (ψ.abstractVar x) := rfl
private lemma substIdxVar_abstractIdxVar [DecidableEq α] (hk : k ≤ n) (x : α) (z : α ⊕ Fin n) :
    substIdxVar (L := L) hk (Term.var (.inl x)) (abstractIdxVar hk x z) = Term.var z := by
  rcases z with a | i
  · by_cases hax : a = x <;> simp [abstractIdxVar, substIdxVar, hax]
  · simp only [abstractIdxVar]; split_ifs with hlt
    · simp only [substIdxVar, hlt, ↓reduceDIte]
    · simp [substIdxVar, show ¬ (i.val + 1 < k) by omega, show ¬ (i.val + 1 = k) by omega]
private lemma substIdx_abstractIdx [DecidableEq α] {k : ℕ} :
    ∀ {n : ℕ} (hk : k ≤ n) (x : α) (φ : L.IntBoundedFormula α n),
      (φ.abstractIdx hk x).substIdx hk (Term.var (.inl x)) = φ := by
  intro n hk x φ; induction φ with
  | falsum => simp [abstractIdx]
  | rel R ts =>
    simp only [abstractIdx, substIdx_rel]; congr 1; funext i; rw [Term.subst_relabel]
    rw [show substIdxVar (L := L) hk (Term.var (.inl x)) ∘ abstractIdxVar hk x = Term.var from
      funext (substIdxVar_abstractIdxVar hk x), Term.subst_var]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [abstractIdx, ih₁, ih₂]
  | all _ ih | ex _ ih => simp [abstractIdx, ih]
/-- Opening `x` after abstracting `x` recovers the original formula. -/
@[simp, grind =] theorem openVar_abstractVar [DecidableEq α] (x : α)
    (φ : L.IntBoundedFormula α n) : (φ.abstractVar x).openVar x = φ :=
  substIdx_abstractIdx le_rfl x φ
private lemma abstractIdxVar_substIdxVar [DecidableEq α] (hk : k ≤ n) (x : α)
    (z : α ⊕ Fin (n + 1)) (hz : ∀ a, z = .inl a → a ≠ x) :
    (substIdxVar (L := L) hk (Term.var (.inl x)) z).relabel (abstractIdxVar hk x) = Term.var z := by
  rcases z with a | i
  · simp [substIdxVar, Term.relabel, abstractIdxVar, hz a rfl]
  · simp only [substIdxVar]; split_ifs with hlt heq
    · simp [Term.relabel, abstractIdxVar, hlt]
    · simp only [Term.relabel, Sum.map_inl, id_eq, abstractIdxVar, ↓reduceIte]
      congr 2; exact Fin.ext heq.symm
    · have hge : ¬ (i.val - 1 < k) := by omega
      simp only [Term.relabel, abstractIdxVar, hge, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp; omega)
private lemma term_abstractIdx_substIdx [DecidableEq α] (hk : k ≤ n) (x : α)
    (t : L.Term (α ⊕ Fin (n + 1))) (ht : x ∉ t.varFinsetLeft) :
    (t.subst (substIdxVar (L := L) hk (Term.var (.inl x)))).relabel (abstractIdxVar hk x) = t := by
  rw [Term.relabel_subst]
  induction t with
  | var z =>
    exact abstractIdxVar_substIdxVar hk x z fun a hza ↦ by
      subst hza; exact fun hax ↦ ht (by simp [hax])
  | func _ _ ih =>
    simp only [Term.subst]; congr 1; funext j
    exact ih j fun hj ↦ ht (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
private lemma abstractIdx_substIdx [DecidableEq α] {k : ℕ} (x : α) :
    ∀ {n : ℕ} (hk : k ≤ n) (φ : L.IntBoundedFormula α (n + 1)),
      x ∉ φ.freeVarFinset → (φ.substIdx hk (Term.var (.inl x))).abstractIdx hk x = φ
  | _, _, .falsum, _ => by simp [abstractIdx]
  | _, hk, .rel R ts, hx => by
    simp only [substIdx_rel, abstractIdx]; congr 1; funext i
    exact term_abstractIdx_substIdx hk x (ts i)
      fun hi ↦ hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
  | _, hk, .and φ₁ φ₂, hx => by
    simp only [freeVarFinset_and, Finset.mem_union, not_or] at hx
    simp [abstractIdx, abstractIdx_substIdx x hk φ₁ hx.1, abstractIdx_substIdx x hk φ₂ hx.2]
  | _, hk, .or φ₁ φ₂, hx => by
    simp only [freeVarFinset_or, Finset.mem_union, not_or] at hx
    simp [abstractIdx, abstractIdx_substIdx x hk φ₁ hx.1, abstractIdx_substIdx x hk φ₂ hx.2]
  | _, hk, .imp φ₁ φ₂, hx => by
    simp only [freeVarFinset_imp, Finset.mem_union, not_or] at hx
    simp [abstractIdx, abstractIdx_substIdx x hk φ₁ hx.1, abstractIdx_substIdx x hk φ₂ hx.2]
  | _, hk, .all φ, hx => by
    simp only [freeVarFinset_all] at hx
    simp [abstractIdx, abstractIdx_substIdx x (hk.trans (Nat.le_succ _)) φ hx]
  | _, hk, .ex φ, hx => by
    simp only [freeVarFinset_ex] at hx
    simp [abstractIdx, abstractIdx_substIdx x (hk.trans (Nat.le_succ _)) φ hx]
/-- Abstracting `x` after opening `x` recovers `φ` whenever `x ∉ φ.freeVarFinset`. -/
theorem abstractVar_openVar [DecidableEq α] (x : α)
    (φ : L.IntBoundedFormula α (n + 1)) (hx : x ∉ φ.freeVarFinset) :
    (φ.openVar x).abstractVar x = φ :=
  abstractIdx_substIdx x le_rfl φ hx
private lemma varFinsetLeft_relabel_abstractIdxVar [DecidableEq α] (hk : k ≤ n) (x : α)
    (t : L.Term (α ⊕ Fin n)) :
    (t.relabel (abstractIdxVar hk x)).varFinsetLeft = t.varFinsetLeft.erase x := by
  induction t with
  | var z =>
    rcases z with a | i
    · by_cases hax : a = x
      · subst hax; simp [Term.relabel, abstractIdxVar]
      · simp [Term.relabel, abstractIdxVar, hax, Ne.symm hax]
    · simp only [Term.relabel, abstractIdxVar]; split_ifs <;> simp
  | func _ _ ih => ext y; simp [ih]
private lemma freeVarFinset_abstractIdx [DecidableEq α] {k : ℕ} (x : α) :
    ∀ {n : ℕ} (hk : k ≤ n) (φ : L.IntBoundedFormula α n),
      (φ.abstractIdx hk x).freeVarFinset = φ.freeVarFinset.erase x := by
  intro n hk φ; induction φ with
  | falsum => simp [abstractIdx]
  | rel => ext y; simp [abstractIdx, varFinsetLeft_relabel_abstractIdxVar]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [abstractIdx, ih₁, ih₂, Finset.erase_union_distrib]
  | all _ ih | ex _ ih => simp [abstractIdx, ih]
/-- Abstracting `x` removes `x` from `freeVarFinset`. -/
@[simp, grind =] theorem freeVarFinset_abstractVar [DecidableEq α] (x : α)
    (φ : L.IntBoundedFormula α n) :
    (φ.abstractVar x).freeVarFinset = φ.freeVarFinset.erase x :=
  freeVarFinset_abstractIdx x le_rfl φ
/-- `x` does not occur free in `φ.abstractVar x`. -/
theorem notMem_freeVarFinset_abstractVar [DecidableEq α] (x : α)
    (φ : L.IntBoundedFormula α n) : x ∉ (φ.abstractVar x).freeVarFinset := by
  rw [freeVarFinset_abstractVar]; exact Finset.notMem_erase x _
private lemma varFinsetLeft_subst_substIdxVar [DecidableEq α] (hk : k ≤ n)
    (u : L.Term (α ⊕ Fin k)) (t : L.Term (α ⊕ Fin (n + 1))) :
    (t.subst (substIdxVar hk u)).varFinsetLeft ⊆ t.varFinsetLeft ∪ u.varFinsetLeft := by
  induction t with
  | var z =>
    rcases z with a | i
    · simp [substIdxVar]
    · simp only [Term.subst, substIdxVar]; split_ifs
      · simp
      · rw [varFinsetLeft_relabel_sumMap_id]; exact Finset.subset_union_right
      · simp
  | func _ _ ih =>
    intro y hy
    simp only [Term.subst, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hy
    rcases hy with ⟨i, hi⟩
    rcases Finset.mem_union.mp (ih i hi) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
    · exact Finset.mem_union_right _ h
private lemma union_subset_pair [DecidableEq α] {A₁ A₂ C S₁ S₂ : Finset α}
    (h₁ : S₁ ⊆ A₁ ∪ C) (h₂ : S₂ ⊆ A₂ ∪ C) : S₁ ∪ S₂ ⊆ (A₁ ∪ A₂) ∪ C :=
  Finset.union_subset
    (h₁.trans (Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
      Finset.subset_union_right))
    (h₂.trans (Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      Finset.subset_union_right))
private lemma freeVarFinset_substIdx_subset [DecidableEq α] {k : ℕ} :
    ∀ {n : ℕ} (hk : k ≤ n) (φ : L.IntBoundedFormula α (n + 1)) (u : L.Term (α ⊕ Fin k)),
      (φ.substIdx hk u).freeVarFinset ⊆ φ.freeVarFinset ∪ u.varFinsetLeft
  | _, _, .falsum, _ => by simp
  | _, hk, .rel R ts, u => by
    intro y hy; simp only [substIdx_rel, freeVarFinset_rel, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hy
    rcases hy with ⟨i, hi⟩
    rcases Finset.mem_union.mp (varFinsetLeft_subst_substIdxVar hk u (ts i) hi) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
    · exact Finset.mem_union_right _ h
  | _, hk, .and φ₁ φ₂, u => by
    simp only [substIdx_and, freeVarFinset_and]
    exact union_subset_pair (freeVarFinset_substIdx_subset hk φ₁ u)
      (freeVarFinset_substIdx_subset hk φ₂ u)
  | _, hk, .or φ₁ φ₂, u => by
    simp only [substIdx_or, freeVarFinset_or]
    exact union_subset_pair (freeVarFinset_substIdx_subset hk φ₁ u)
      (freeVarFinset_substIdx_subset hk φ₂ u)
  | _, hk, .imp φ₁ φ₂, u => by
    simp only [substIdx_imp, freeVarFinset_imp]
    exact union_subset_pair (freeVarFinset_substIdx_subset hk φ₁ u)
      (freeVarFinset_substIdx_subset hk φ₂ u)
  | _, hk, .all φ, u => by
    simpa only [substIdx_all, freeVarFinset_all] using
      freeVarFinset_substIdx_subset (hk.trans (Nat.le_succ _)) φ u
  | _, hk, .ex φ, u => by
    simpa only [substIdx_ex, freeVarFinset_ex] using
      freeVarFinset_substIdx_subset (hk.trans (Nat.le_succ _)) φ u
/-- Opening `x` adds at most `x` to `φ.freeVarFinset`. -/
theorem freeVarFinset_openVar [DecidableEq α] (x : α) (φ : L.IntBoundedFormula α (n + 1)) :
    (φ.openVar x).freeVarFinset ⊆ insert x φ.freeVarFinset := by
  simpa [openVar_def, substLast_def, Finset.union_comm] using
    freeVarFinset_substIdx_subset le_rfl φ (Term.var (.inl x))
private lemma term_abstractIdx_zero_eq_liftAt [DecidableEq α] (x : α) {m : ℕ}
    (t : L.Term (α ⊕ Fin m)) (ht : x ∉ t.varFinsetLeft) :
    t.relabel (abstractIdxVar (Nat.zero_le m) x) = t.liftAt 1 0 := by
  induction t with
  | var z =>
    rcases z with a | j
    · simp [Term.relabel, abstractIdxVar, show a ≠ x from fun hax ↦ ht (by simp [hax]), Term.liftAt]
    · simp [Term.relabel, abstractIdxVar, Term.liftAt]
  | func _ _ ih =>
    simp only [Term.relabel, Term.liftAt]; congr 1; funext j
    exact ih j fun hj ↦ ht (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
private lemma abstractIdx_zero_eq_liftAt [DecidableEq α] (x : α) :
    ∀ {n : ℕ} (φ : L.IntBoundedFormula α n),
      x ∉ φ.freeVarFinset → φ.abstractIdx (Nat.zero_le n) x = φ.liftAt 1 0 := by
  intro n φ hx; induction φ with
  | falsum => rfl
  | rel R ts =>
    simp only [abstractIdx, liftAt_rel]; congr 1; funext i
    exact term_abstractIdx_zero_eq_liftAt x (ts i)
      fun hi ↦ hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [freeVarFinset_and, freeVarFinset_or, freeVarFinset_imp,
      Finset.mem_union, not_or] at hx
    simp [abstractIdx, ih₁ hx.1, ih₂ hx.2]
  | all _ ih | ex _ ih =>
    simp only [freeVarFinset_all, freeVarFinset_ex] at hx; simp [abstractIdx, ih hx]
/-- Abstracting a fresh variable `x ∉ φ.freeVarFinset` from `φ : L.IntFormula α` coincides with
`φ.liftAt 1 0`. -/
theorem abstractVar_liftAt_one_zero [DecidableEq α] (x : α) (φ : L.IntFormula α)
    (hx : x ∉ φ.freeVarFinset) : φ.abstractVar x = φ.liftAt 1 0 :=
  abstractIdx_zero_eq_liftAt x φ hx
/-- Substituting any term `u : L.Term (α ⊕ Fin k)` for bound variable `k ≤ n` after lifting at `k`
recovers the original formula. -/
@[simp, grind =] theorem substIdx_liftAt_one {k : ℕ} :
    ∀ {n : ℕ} (hk : k ≤ n) (φ : L.IntBoundedFormula α n) (u : L.Term (α ⊕ Fin k)),
      (φ.liftAt 1 k).substIdx hk u = φ := by
  intro n hk φ u; induction φ with
  | falsum => simp
  | rel R ts =>
    simp only [liftAt_rel, substIdx_rel, Term.liftAt, Term.subst_relabel]
    have hf : ∀ (m : ℕ) (hm : k ≤ m), (substIdxVar (L := L) hm u ∘
        Sum.map id fun i : Fin m ↦ if ↑i < k then Fin.castAdd 1 i else Fin.addNat i 1) =
        Term.var := by
      intro m hm; ext z; rcases z with a | i
      · rfl
      · simp only [Function.comp_apply, Sum.map_inr]; split_ifs with hlt
        · simp [substIdxVar, hlt]
        · simp [substIdxVar, show ¬ (i.val + 1 < k) by omega, show ¬ (i.val + 1 = k) by omega]
    congr 1; funext i; rw [hf _ hk, Term.subst_var]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all _ ih | ex _ ih => simp [ih]
/-- Substituting any term `t : L.Term (α ⊕ Fin 0)` into `(φ.liftAt 1 0)` recovers `φ`. -/
@[simp, grind =] theorem substLast_liftAt_one_zero (φ : L.IntFormula α)
    (t : L.Term (α ⊕ Fin 0)) : (φ.liftAt 1 0).substLast t = φ :=
  substIdx_liftAt_one le_rfl φ t
/-- Opening any free variable `x` on `(φ.liftAt 1 0)` recovers `φ`. -/
@[simp, grind =] theorem openVar_liftAt_one_zero (φ : L.IntFormula α) (x : α) :
    (φ.liftAt 1 0).openVar x = φ :=
  substLast_liftAt_one_zero φ (Term.var (.inl x))
private lemma substIdx_liftAt_one_ge {k n : ℕ} (hk : k ≤ n) :
    ∀ {m : ℕ} (hnm : n ≤ m) (φ : L.IntBoundedFormula α (m + 1)) (u : L.Term (α ⊕ Fin k)),
      (φ.liftAt 1 (n + 1)).substIdx (hk.trans (hnm.trans (Nat.le_succ m))) u =
        (φ.substIdx (hk.trans hnm) u).liftAt 1 n
  | _, _, .falsum, _ => by simp
  | _, hnm, .rel R ts, u => by
    simp only [liftAt_rel, substIdx_rel, Term.liftAt, Term.subst_relabel, Term.relabel_subst]
    congr 1; funext j; congr 1; ext z; rcases z with a | i; · rfl
    simp only [Function.comp_apply, Sum.map_inr, substIdxVar]
    by_cases hin1 : i.val < n + 1
    · simp only [hin1, ↓reduceIte, Fin.val_castAdd]; split_ifs with hlt heq
      · simp [Term.relabel, show i.val < n by omega]
      · rw [Term.relabel_relabel]; congr 1; ext x
        rcases x with b | r; · rfl
        · simp [Fin.ext_iff, show (r : ℕ) < n by omega]
      · simp [Term.relabel, show i.val - 1 < n by omega]
    · simp only [hin1, ↓reduceIte, Fin.val_addNat, show ¬ (i.val + 1 < k) by omega,
        show ¬ (i.val + 1 = k) by omega, ↓reduceDIte, show ¬ (i.val < k) by omega,
        show ¬ (i.val = k) by omega, Term.relabel, Sum.map_inr]
      have hge : ¬ (i.val - 1 < n) := by omega
      simp only [Fin.addNat, hge, ↓reduceIte]
      exact congrArg (Term.var ∘ Sum.inr) (Fin.ext (by dsimp; omega))
  | _, hnm, .and φ₁ φ₂, u => by
    simp [substIdx_liftAt_one_ge hk hnm φ₁ u, substIdx_liftAt_one_ge hk hnm φ₂ u]
  | _, hnm, .or φ₁ φ₂, u => by
    simp [substIdx_liftAt_one_ge hk hnm φ₁ u, substIdx_liftAt_one_ge hk hnm φ₂ u]
  | _, hnm, .imp φ₁ φ₂, u => by
    simp [substIdx_liftAt_one_ge hk hnm φ₁ u, substIdx_liftAt_one_ge hk hnm φ₂ u]
  | m, hnm, .all φ, u => by
    simp only [liftAt_one_all, substIdx_all]
    exact congrArg all (substIdx_liftAt_one_ge hk (hnm.trans (Nat.le_succ m)) φ u)
  | m, hnm, .ex φ, u => by
    simp only [liftAt_one_ex, substIdx_ex]
    exact congrArg ex (substIdx_liftAt_one_ge hk (hnm.trans (Nat.le_succ m)) φ u)
/-- Commutation of `substIdx` at `k ≤ n` with `liftAt 1 (n + 1)`. -/
theorem substIdx_liftAt_one_succ (hk : k ≤ n) (φ : L.IntBoundedFormula α (n + 1))
    (u : L.Term (α ⊕ Fin k)) :
    (φ.liftAt 1 (n + 1)).substIdx (hk.trans (Nat.le_succ n)) u = (φ.substIdx hk u).liftAt 1 n :=
  substIdx_liftAt_one_ge hk le_rfl φ u
private lemma substIdx_liftAt_one_top_ge {n : ℕ} :
    ∀ {m : ℕ} (hnm : n ≤ m) (θ : L.IntBoundedFormula α (m + 1)),
      (θ.liftAt 1 n).substIdx (Nat.succ_le_succ hnm) (Term.var (.inr (Fin.last n))) = θ
  | _, _, .falsum => by simp
  | _, _, .rel R ts => by
    simp only [liftAt_rel, substIdx_rel, Term.liftAt, Term.subst_relabel]
    conv_rhs => rw [← (funext fun i ↦ Term.subst_var (ts i))]
    congr 1; funext j; congr 1; ext z; rcases z with a | i; · rfl
    simp only [Function.comp_apply, Sum.map_inr]; split_ifs with hin
    · simp [substIdxVar, show i.val < n + 1 by omega]
    · simp only [substIdxVar, Fin.val_addNat, show ¬ (i.val + 1 < n + 1) by omega, ↓reduceDIte]
      split_ifs with heq
      · simp only [Term.relabel, Sum.map_inr]
        exact congrArg (Term.var ∘ Sum.inr) (Fin.ext (by simp [Fin.last]; omega))
      · exact congrArg (Term.var ∘ Sum.inr) (Fin.ext rfl)
  | _, hnm, .and φ₁ φ₂ => by
    simp [substIdx_liftAt_one_top_ge hnm φ₁, substIdx_liftAt_one_top_ge hnm φ₂]
  | _, hnm, .or φ₁ φ₂ => by
    simp [substIdx_liftAt_one_top_ge hnm φ₁, substIdx_liftAt_one_top_ge hnm φ₂]
  | _, hnm, .imp φ₁ φ₂ => by
    simp [substIdx_liftAt_one_top_ge hnm φ₁, substIdx_liftAt_one_top_ge hnm φ₂]
  | m, hnm, .all φ => by
    simp only [liftAt_one_all, substIdx_all]
    exact congrArg all (substIdx_liftAt_one_top_ge (hnm.trans (Nat.le_succ m)) φ)
  | m, hnm, .ex φ => by
    simp only [liftAt_one_ex, substIdx_ex]
    exact congrArg ex (substIdx_liftAt_one_top_ge (hnm.trans (Nat.le_succ m)) φ)
/-- Substituting the outermost bound variable `Fin.last n` into `θ.liftAt 1 n` recovers `θ`. -/
@[simp, grind =] theorem substLast_liftAt_one_top (θ : L.IntBoundedFormula α (n + 1)) :
    (θ.liftAt 1 n).substLast (Term.var (.inr (Fin.last n))) = θ :=
  substIdx_liftAt_one_top_ge le_rfl θ
private lemma substIdx_abstractIdx_eq_substFree [DecidableEq α] (x : α) (t : L.Term α) :
    ∀ {k n : ℕ} (hk : k ≤ n) (φ : L.IntBoundedFormula α n),
      (φ.abstractIdx hk x).substIdx hk (t.relabel Sum.inl) = φ.substFree x t := by
  intro k n hk φ; induction φ with
  | falsum => simp [abstractIdx]
  | rel R ts =>
    simp only [abstractIdx, substIdx_rel, substFree_def, subst_rel]
    congr 1; funext i; rw [Term.subst_relabel]; congr 1; ext z; rcases z with a | j
    · by_cases hax : a = x
      · subst hax
        simp only [Function.comp_apply, abstractIdxVar, ↓reduceIte, substIdxVar, lt_irrefl,
          ↓reduceDIte, Sum.elim_inl, Term.relabel_relabel]; rfl
      · simp [abstractIdxVar, hax, substIdxVar, Term.relabel]
    · simp only [Function.comp_apply, abstractIdxVar]; split_ifs with hlt
      · simp [substIdxVar, hlt]
      · simp [substIdxVar, show ¬ (j.val + 1 < k) by omega, show ¬ (j.val + 1 = k) by omega]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [abstractIdx, ih₁, ih₂]
  | all _ ih | ex _ ih => simp [abstractIdx, ih]
/-- Substituting `t.relabel Sum.inl` for the abstracted variable `x` in `φ.abstractVar x` equals
free-variable substitution `φ.substFree x t`. -/
theorem substLast_abstractVar_eq_substFree [DecidableEq α] (x : α) (t : L.Term α)
    (φ : L.IntFormula α) :
    (φ.abstractVar x).substLast (t.relabel Sum.inl) = φ.substFree x t :=
  substIdx_abstractIdx_eq_substFree x t le_rfl φ

end SingleIndexLemmas

end IntBoundedFormula

end SubstBound

/-! ### 5. Universal Closure, Propositional Embedding, and Canonical Intermediate Formulas -/

namespace IntBoundedFormula

section ClosureAndEmbedding

variable {L : Language.{u, v}} {α : Type u'}

/-- Places universal quantifiers on all `n` in-scope bound variables of `φ`. -/
def alls : ∀ {n : ℕ}, L.IntBoundedFormula α n → L.IntFormula α
  | 0, φ => φ
  | _ + 1, φ => φ.all.alls
/-- `alls` on level `0` is the identity. -/
@[simp, grind =] theorem alls_zero (φ : L.IntFormula α) : φ.alls = φ := rfl
/-- `alls` on level `n + 1` quantifies the outermost variable and recurses. -/
@[simp, grind =] theorem alls_succ {n : ℕ} (φ : L.IntBoundedFormula α (n + 1)) :
    φ.alls = φ.all.alls := rfl
/-- `alls` preserves `freeVarFinset`. -/
@[simp, grind =] theorem freeVarFinset_alls [DecidableEq α] :
    ∀ {n : ℕ} (φ : L.IntBoundedFormula α n), φ.alls.freeVarFinset = φ.freeVarFinset
  | 0, _ => rfl | _ + 1, φ => freeVarFinset_alls φ.all
/-- `alls` commutes with free-variable relabeling. -/
theorem relabel_alls {β : Type v'} (g : α → β) :
    ∀ {n : ℕ} (φ : L.IntBoundedFormula α n), (φ.relabel g).alls = φ.alls.relabel g
  | 0, _ => rfl | _ + 1, φ => relabel_alls g φ.all
/-- `alls` commutes with free-variable substitution. -/
theorem subst_alls {β : Type v'} :
    ∀ {n : ℕ} (φ : L.IntBoundedFormula α n) (f : α → L.Term β),
      (φ.subst f).alls = φ.alls.subst f
  | 0, _, _ => rfl | _ + 1, φ, f => subst_alls φ.all f
/-- Universally closes `φ : L.IntFormula α` over a list of free variables `xs : List α`,
abstracting and quantifying each variable in order from right to left. -/
def univCloseList [DecidableEq α] (φ : L.IntFormula α) : List α → L.IntFormula α
  | [] => φ
  | x :: xs => ((φ.univCloseList xs).abstractVar x).all
/-- `univCloseList` on the empty list returns `φ`. -/
@[simp, grind =] theorem univCloseList_nil [DecidableEq α] (φ : L.IntFormula α) :
    φ.univCloseList [] = φ := rfl
/-- `univCloseList` on `x :: xs` abstracts and universally quantifies `x`. -/
@[simp, grind =] theorem univCloseList_cons [DecidableEq α] (φ : L.IntFormula α) (x : α)
    (xs : List α) :
    φ.univCloseList (x :: xs) = ((φ.univCloseList xs).abstractVar x).all := rfl
/-- Free variables of `φ.univCloseList xs` are `φ.freeVarFinset \ xs.toFinset`. -/
@[simp, grind =] theorem freeVarFinset_univCloseList [DecidableEq α] (φ : L.IntFormula α)
    (xs : List α) :
    (φ.univCloseList xs).freeVarFinset = φ.freeVarFinset \ xs.toFinset := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [univCloseList_cons, freeVarFinset_all, freeVarFinset_abstractVar, ih,
      List.toFinset_cons]
    ext y; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]; tauto
/-- Closing over a list containing every free variable of `φ` produces empty `freeVarFinset`. -/
theorem freeVarFinset_univCloseList_eq_empty [DecidableEq α] {φ : L.IntFormula α} {xs : List α}
    (hsub : ∀ x ∈ φ.freeVarFinset, x ∈ xs) :
    (φ.univCloseList xs).freeVarFinset = ∅ := by
  rw [freeVarFinset_univCloseList, Finset.sdiff_eq_empty_iff_subset]
  exact fun x hx ↦ List.mem_toFinset.mpr (hsub x hx)
/-- Gödel–Dummett prelinearity formula `(φ → ψ) ∨ (ψ → φ)`. -/
def dummettFormula {n : ℕ} (φ ψ : L.IntBoundedFormula α n) : L.IntBoundedFormula α n :=
  (φ.imp ψ).or (ψ.imp φ)
/-- Definitional unfolding of `IntBoundedFormula.dummettFormula`. -/
@[grind =] lemma dummettFormula_def {n : ℕ} (φ ψ : L.IntBoundedFormula α n) :
    dummettFormula φ ψ = (φ.imp ψ).or (ψ.imp φ) := rfl
/-- `substIdx` commutes with `dummettFormula`. -/
@[simp, grind =] theorem substIdx_dummettFormula {k n : ℕ} (hk : k ≤ n)
    (φ ψ : L.IntBoundedFormula α (n + 1)) (u : L.Term (α ⊕ Fin k)) :
    (dummettFormula φ ψ).substIdx hk u =
      dummettFormula (φ.substIdx hk u) (ψ.substIdx hk u) := by
  simp [dummettFormula_def]
/-- Constant-domain axiom `∀ x, (φ ∨ ψ(x)) → (φ ∨ ∀ x, ψ(x))` at bound depth `n`, with `φ`
lifted past `∀`. -/
def cdFormula {n : ℕ} (φ : L.IntBoundedFormula α n) (ψ : L.IntBoundedFormula α (n + 1)) :
    L.IntBoundedFormula α n :=
  ((φ.liftAt 1 n).or ψ).all.imp (φ.or ψ.all)
/-- Definitional unfolding of `IntBoundedFormula.cdFormula`. -/
@[grind =] lemma cdFormula_def {n : ℕ} (φ : L.IntBoundedFormula α n)
    (ψ : L.IntBoundedFormula α (n + 1)) :
    cdFormula φ ψ = ((φ.liftAt 1 n).or ψ).all.imp (φ.or ψ.all) := rfl
/-- `substIdx` commutes with `cdFormula`. -/
@[simp, grind =] theorem substIdx_cdFormula {k n : ℕ} (hk : k ≤ n)
    (φ : L.IntBoundedFormula α (n + 1)) (ψ : L.IntBoundedFormula α (n + 2))
    (u : L.Term (α ⊕ Fin k)) :
    (cdFormula φ ψ).substIdx hk u =
      cdFormula (φ.substIdx hk u) (ψ.substIdx (hk.trans (Nat.le_succ n)) u) := by
  simp [cdFormula_def, substIdx_liftAt_one_succ hk]
/-- Frobenius axiom `(φ ∧ ∃ x, ψ(x)) → ∃ x, (φ ∧ ψ(x))` at bound depth `n`, with `φ` lifted
past `∃`. -/
def frobeniusFormula {n : ℕ} (φ : L.IntBoundedFormula α n)
    (ψ : L.IntBoundedFormula α (n + 1)) : L.IntBoundedFormula α n :=
  (φ.and ψ.ex).imp ((φ.liftAt 1 n).and ψ).ex
/-- Definitional unfolding of `IntBoundedFormula.frobeniusFormula`. -/
@[grind =] lemma frobeniusFormula_def {n : ℕ} (φ : L.IntBoundedFormula α n)
    (ψ : L.IntBoundedFormula α (n + 1)) :
    frobeniusFormula φ ψ = (φ.and ψ.ex).imp ((φ.liftAt 1 n).and ψ).ex := rfl
/-- `substIdx` commutes with `frobeniusFormula`. -/
@[simp, grind =] theorem substIdx_frobeniusFormula {k n : ℕ} (hk : k ≤ n)
    (φ : L.IntBoundedFormula α (n + 1)) (ψ : L.IntBoundedFormula α (n + 2))
    (u : L.Term (α ⊕ Fin k)) :
    (frobeniusFormula φ ψ).substIdx hk u =
      frobeniusFormula (φ.substIdx hk u) (ψ.substIdx (hk.trans (Nat.le_succ n)) u) := by
  simp [frobeniusFormula_def, substIdx_liftAt_one_succ hk]
/-- Generalized De Morgan formula `((γ₁ ∧ γ₂) → δ) → ((γ₁ → δ) ∨ (γ₂ → δ))`. -/
def gdmFormula {n : ℕ} (γ₁ γ₂ δ : L.IntBoundedFormula α n) : L.IntBoundedFormula α n :=
  ((γ₁.and γ₂).imp δ).imp ((γ₁.imp δ).or (γ₂.imp δ))
/-- Definitional unfolding of `IntBoundedFormula.gdmFormula`. -/
@[grind =] lemma gdmFormula_def {n : ℕ} (γ₁ γ₂ δ : L.IntBoundedFormula α n) :
    gdmFormula γ₁ γ₂ δ = ((γ₁.and γ₂).imp δ).imp ((γ₁.imp δ).or (γ₂.imp δ)) := rfl
/-- `substIdx` commutes with `gdmFormula`. -/
@[simp, grind =] theorem substIdx_gdmFormula {k n : ℕ} (hk : k ≤ n)
    (γ₁ γ₂ δ : L.IntBoundedFormula α (n + 1)) (u : L.Term (α ⊕ Fin k)) :
    (gdmFormula γ₁ γ₂ δ).substIdx hk u =
      gdmFormula (γ₁.substIdx hk u) (γ₂.substIdx hk u) (δ.substIdx hk u) := by
  simp [gdmFormula_def]
/-- Variable-abstracted constant-domain formula `∀ x, (φ ∨ ψ) → (φ ∨ ∀ x, ψ)`. -/
def cdFormulaVar [DecidableEq α] (x : α) (φ ψ : L.IntFormula α) : L.IntFormula α :=
  ((φ.or ψ).abstractVar x).all.imp (φ.or (ψ.abstractVar x).all)
/-- Definitional unfolding of `IntBoundedFormula.cdFormulaVar`. -/
@[grind =] lemma cdFormulaVar_def [DecidableEq α] (x : α) (φ ψ : L.IntFormula α) :
    cdFormulaVar x φ ψ = ((φ.or ψ).abstractVar x).all.imp (φ.or (ψ.abstractVar x).all) := rfl
/-- When `x ∉ φ.freeVarFinset`, `cdFormulaVar x φ ψ` coincides with
`cdFormula φ (ψ.abstractVar x)`. -/
theorem cdFormulaVar_eq_cdFormula [DecidableEq α] {x : α} {φ ψ : L.IntFormula α}
    (hx : x ∉ φ.freeVarFinset) :
    cdFormulaVar x φ ψ = cdFormula φ (ψ.abstractVar x) := by
  rw [cdFormulaVar_def, cdFormula_def, abstractVar_or, abstractVar_liftAt_one_zero x φ hx]

end ClosureAndEmbedding

end IntBoundedFormula

end FirstOrder.Language

namespace IntFormula

open FirstOrder

variable {L : Language.{u, v}} {α : Type u'}

/-- Embeds an intuitionistic propositional formula `χ : IntFormula P` into
`L.IntBoundedFormula α n` via an atomic instantiation `v : P → L.IntBoundedFormula α n`. -/
def toFirstOrder {P : Type w} {n : ℕ}
    (v : P → L.IntBoundedFormula α n) : IntFormula P → L.IntBoundedFormula α n
  | var p => v p
  | bot => Language.IntBoundedFormula.falsum
  | and φ ψ => (φ.toFirstOrder v).and (ψ.toFirstOrder v)
  | or φ ψ => (φ.toFirstOrder v).or (ψ.toFirstOrder v)
  | imp φ ψ => (φ.toFirstOrder v).imp (ψ.toFirstOrder v)
/-- `IntFormula.toFirstOrder` sends atomic variable `var p` to `v p`. -/
@[simp, grind =] theorem toFirstOrder_var {P : Type w} {n : ℕ}
    (v : P → L.IntBoundedFormula α n) (p : P) :
    (var p).toFirstOrder v = v p := rfl
/-- `IntFormula.toFirstOrder` sends propositional `bot` to `falsum`. -/
@[simp, grind =] theorem toFirstOrder_bot {P : Type w} {n : ℕ}
    (v : P → L.IntBoundedFormula α n) :
    (bot : IntFormula P).toFirstOrder v = Language.IntBoundedFormula.falsum := rfl
/-- `IntFormula.toFirstOrder` commutes with conjunction. -/
@[simp, grind =] theorem toFirstOrder_and {P : Type w} {n : ℕ}
    (v : P → L.IntBoundedFormula α n) (φ ψ : IntFormula P) :
    (φ.and ψ).toFirstOrder v = (φ.toFirstOrder v).and (ψ.toFirstOrder v) := rfl
/-- `IntFormula.toFirstOrder` commutes with disjunction. -/
@[simp, grind =] theorem toFirstOrder_or {P : Type w} {n : ℕ}
    (v : P → L.IntBoundedFormula α n) (φ ψ : IntFormula P) :
    (φ.or ψ).toFirstOrder v = (φ.toFirstOrder v).or (ψ.toFirstOrder v) := rfl
/-- `IntFormula.toFirstOrder` commutes with implication. -/
@[simp, grind =] theorem toFirstOrder_imp {P : Type w} {n : ℕ}
    (v : P → L.IntBoundedFormula α n) (φ ψ : IntFormula P) :
    (φ.imp ψ).toFirstOrder v = (φ.toFirstOrder v).imp (ψ.toFirstOrder v) := rfl
/-- `IntFormula.toFirstOrder` sends propositional `top` to `IntBoundedFormula.top`. -/
@[simp, grind =] theorem toFirstOrder_top {P : Type w} {n : ℕ}
    (v : P → L.IntBoundedFormula α n) :
    (top : IntFormula P).toFirstOrder v = Language.IntBoundedFormula.top := by
  rw [top_def]; rfl
/-- `IntFormula.toFirstOrder` commutes with negation. -/
@[simp, grind =] theorem toFirstOrder_neg {P : Type w} {n : ℕ}
    (v : P → L.IntBoundedFormula α n) (φ : IntFormula P) :
    φ.neg.toFirstOrder v = (φ.toFirstOrder v).neg := by
  rw [neg_def]; rfl
/-- `IntFormula.toFirstOrder` commutes with bi-implication. -/
@[simp, grind =] theorem toFirstOrder_biimp {P : Type w} {n : ℕ}
    (v : P → L.IntBoundedFormula α n) (φ ψ : IntFormula P) :
    (φ.biimp ψ).toFirstOrder v = (φ.toFirstOrder v).biimp (ψ.toFirstOrder v) := by
  rw [biimp_def]; rfl
/-- `IntFormula.toFirstOrder` maps Dummett prelinearity to `dummettFormula`. -/
@[simp, grind =] theorem toFirstOrder_dummett {P : Type w} {n : ℕ}
    (v : P → L.IntBoundedFormula α n) (φ ψ : IntFormula P) :
    (dummett φ ψ).toFirstOrder v =
      Language.IntBoundedFormula.dummettFormula (φ.toFirstOrder v) (ψ.toFirstOrder v) := by
  rw [dummett_def]; rfl
/-- `IntFormula.toFirstOrder` maps propositional weak excluded middle to
`(φ.toFirstOrder v).neg.or (φ.toFirstOrder v).neg.neg`. -/
@[simp, grind =] theorem toFirstOrder_weakEM {P : Type w} {n : ℕ}
    (v : P → L.IntBoundedFormula α n) (φ : IntFormula P) :
    (weakEM φ).toFirstOrder v =
      (φ.toFirstOrder v).neg.or (φ.toFirstOrder v).neg.neg := by
  simp only [weakEM_def, toFirstOrder_or, toFirstOrder_neg]
/-- `IntFormula.toFirstOrder` commutes with simultaneous substitution `IntFormula.bind`. -/
@[simp, grind =] theorem toFirstOrder_bind {P Q : Type*} {n : ℕ}
    (σ : P → IntFormula Q) (v : Q → L.IntBoundedFormula α n) (φ : IntFormula P) :
    (φ.bind σ).toFirstOrder v = φ.toFirstOrder (fun p ↦ (σ p).toFirstOrder v) := by
  induction φ <;> simp [*]
/-- `IntFormula.toFirstOrder` commutes with variable renaming `IntFormula.map`. -/
@[simp, grind =] theorem toFirstOrder_map {P Q : Type*} {n : ℕ} (f : P → Q)
    (v : Q → L.IntBoundedFormula α n) (φ : IntFormula P) :
    (φ.map f).toFirstOrder v = φ.toFirstOrder (v ∘ f) := by
  rw [map_eq_bind, toFirstOrder_bind]; rfl

end IntFormula
