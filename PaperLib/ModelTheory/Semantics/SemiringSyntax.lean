module

public import TauCeti.ModelTheory.Semantics
public import TauCeti.ModelTheory.Syntax

import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Pi

/-!
# Negation Normal Form Syntax and Instantiated Literals for Semiring Semantics

Syntactic foundations for semiring semantics (provenance semantics) of first-order logic over
relational vocabularies:

1. **Relational Terms and Instantiated Literals**: `FirstOrder.Language.Term.evalRel` and
   `FirstOrder.Language.Literal` (`negate`, `map`, `equivMap`, `equivSumSigma`, `instFinite`,
   `instFintype`).
2. **Negation Normal Form Formulas (`NNFFormula`)**: `NNFFormula`, `NNFSentence`, `quantifierRank`,
   `relabel`, `conjList`, `disjList`, `powAnd`, `nsmulOr`, `closeShiftMap`, `closeShift`,
   `exsBound`, `exsAux`, `exs`, `exsOfFin`, `allsBound`, `allsAux`, `alls`, `allsOfFin`,
   `NNFFormula.neg`, `NNFFormula.toBoundedFormula`, `BoundedFormula.toNNF`, and
   `BoundedFormula.realize_toNNF`.

## Main declarations

* `FirstOrder.Language.Term.evalRel`, `FirstOrder.Language.Literal`
* `FirstOrder.Language.NNFFormula`, `FirstOrder.Language.NNFSentence`,
  `NNFFormula.quantifierRank`, `NNFFormula.relabel`, `NNFFormula.conjList`,
  `NNFFormula.disjList`, `NNFFormula.powAnd`, `NNFFormula.nsmulOr`, `NNFFormula.closeShiftMap`,
  `NNFFormula.closeShift`, `NNFFormula.exsBound`, `NNFFormula.exsAux`, `NNFFormula.exs`,
  `NNFFormula.exsOfFin`, `NNFFormula.allsBound`, `NNFFormula.allsAux`, `NNFFormula.alls`,
  `NNFFormula.allsOfFin`, `NNFFormula.neg`, `NNFFormula.toBoundedFormula`,
  `BoundedFormula.toNNF`, `BoundedFormula.realize_toNNF`

## References

* Erich Grädel, Lovro Mrkonjić, *Elementary equivalence versus isomorphism in semiring
  semantics*, arXiv:2102.05473 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FirstOrder.Language
universe u v u' w w' w''

/-! ### 1. Relational Terms and Instantiated Literals -/

section RelationalTerms
variable {L : Language.{u, v}} [L.IsRelational] {α : Type w} {β : Type w'} {A : Type*} {B : Type*}
/-- Direct evaluation of a term in a relational language under `v`, requiring no `L.Structure`. -/
def Term.evalRel (v : α → A) : L.Term α → A
  | .var a => v a
  | .func f _ => isEmptyElim f

@[simp] theorem Term.evalRel_var (v : α → A) (a : α) :
    (Term.var a : L.Term α).evalRel v = v a := rfl

@[simp] theorem Term.evalRel_relabel (v : β → A) (f : α → β) (t : L.Term α) :
    (t.relabel f).evalRel v = t.evalRel (v ∘ f) := by
  cases t with | var _ => rfl | func g _ => exact isEmptyElim g

@[simp] theorem Term.evalRel_comp (g : A → B) (v : α → A) (t : L.Term α) :
    t.evalRel (g ∘ v) = g (t.evalRel v) := by
  cases t with | var _ => rfl | func f _ => exact isEmptyElim f

@[simp] theorem Term.evalRel_subst (v : β → A) (σ : α → L.Term β) (t : L.Term α) :
    (t.subst σ).evalRel v = t.evalRel (fun a ↦ (σ a).evalRel v) := by
  cases t with | var _ => rfl | func f _ => exact isEmptyElim f

@[simp] theorem Term.evalRel_eq_realize [L.Structure A] (v : α → A) (t : L.Term α) :
    t.evalRel v = t.realize v := by
  cases t with | var _ => rfl | func f _ => exact isEmptyElim f

end RelationalTerms

section Literals
/-- An instantiated first-order literal over a language `L` and carrier `α`. -/
inductive Literal (L : Language.{u, v}) (α : Type w) : Type max v w
  | pos {n : ℕ} (R : L.Relations n) (args : Fin n → α)
  | neg {n : ℕ} (R : L.Relations n) (args : Fin n → α)

namespace Literal
variable {L : Language.{u, v}} {α : Type w} {β : Type w'} {γ : Type w''}
/-- Syntactic complement of an instantiated literal, swapping `pos` and `neg`. -/
def negate : Literal L α → Literal L α
  | .pos R args => .neg R args
  | .neg R args => .pos R args

@[simp] theorem negate_pos {n : ℕ} (R : L.Relations n) (args : Fin n → α) :
    (pos R args).negate = neg R args := rfl

@[simp] theorem negate_neg {n : ℕ} (R : L.Relations n) (args : Fin n → α) :
    (neg R args).negate = pos R args := rfl

@[simp] theorem negate_negate (l : Literal L α) : l.negate.negate = l := by cases l <;> rfl

theorem negate_injective : Function.Injective (negate : Literal L α → Literal L α) :=
  Function.Involutive.injective negate_negate

@[simp] theorem negate_inj {l₁ l₂ : Literal L α} : l₁.negate = l₂.negate ↔ l₁ = l₂ :=
  negate_injective.eq_iff

theorem negate_ne_self (l : Literal L α) : l.negate ≠ l := by cases l <;> simp

/-- Pushforward of an instantiated literal along a map `f : α → β`. -/
def map (f : α → β) : Literal L α → Literal L β
  | .pos R args => .pos R (f ∘ args)
  | .neg R args => .neg R (f ∘ args)

@[simp] theorem map_pos (f : α → β) {n : ℕ} (R : L.Relations n) (args : Fin n → α) :
    (pos R args).map f = pos R (f ∘ args) := rfl

@[simp] theorem map_neg (f : α → β) {n : ℕ} (R : L.Relations n) (args : Fin n → α) :
    (neg R args).map f = neg R (f ∘ args) := rfl

@[simp] theorem map_id (l : Literal L α) : l.map id = l := by cases l <;> rfl

@[simp] theorem map_comp (g : β → γ) (f : α → β) (l : Literal L α) :
    l.map (g ∘ f) = (l.map f).map g := by cases l <;> rfl

@[simp] theorem map_negate (f : α → β) (l : Literal L α) :
    l.negate.map f = (l.map f).negate := by cases l <;> rfl

/-- Equivalence of literal types induced by a carrier bijection `e : α ≃ β`. -/
def equivMap (e : α ≃ β) : Literal L α ≃ Literal L β where
  toFun := map e
  invFun := map e.symm
  left_inv l := by simp [← map_comp]
  right_inv l := by simp [← map_comp]

@[simp] theorem equivMap_apply (e : α ≃ β) (l : Literal L α) : equivMap e l = l.map e := rfl

@[simp] theorem equivMap_symm_apply (e : α ≃ β) (l : Literal L β) :
    (equivMap e).symm l = l.map e.symm := rfl

/-- Canonical equivalence between `Literal L α` and a disjoint union of sigma types over
`(Σ n, L.Relations n)`. -/
def equivSumSigma (L : Language.{u, v}) (α : Type w) :
    Literal L α ≃
      (Σ p : Σ n : ℕ, L.Relations n, Fin p.1 → α) ⊕
        (Σ p : Σ n : ℕ, L.Relations n, Fin p.1 → α) where
  toFun
    | .pos R args => Sum.inl ⟨⟨_, R⟩, args⟩
    | .neg R args => Sum.inr ⟨⟨_, R⟩, args⟩
  invFun
    | Sum.inl ⟨⟨_, R⟩, args⟩ => .pos R args
    | Sum.inr ⟨⟨_, R⟩, args⟩ => .neg R args
  left_inv l := by cases l <;> rfl
  right_inv x := by rcases x with ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;> rfl

@[simp] theorem equivSumSigma_pos {n : ℕ} (R : L.Relations n) (args : Fin n → α) :
    equivSumSigma L α (pos R args) = Sum.inl ⟨⟨n, R⟩, args⟩ := rfl

@[simp] theorem equivSumSigma_neg {n : ℕ} (R : L.Relations n) (args : Fin n → α) :
    equivSumSigma L α (neg R args) = Sum.inr ⟨⟨n, R⟩, args⟩ := rfl

@[simp] theorem equivSumSigma_symm_inl (p : Σ n : ℕ, L.Relations n) (args : Fin p.1 → α) :
    (equivSumSigma L α).symm (Sum.inl ⟨p, args⟩) = pos p.2 args := rfl

@[simp] theorem equivSumSigma_symm_inr (p : Σ n : ℕ, L.Relations n) (args : Fin p.1 → α) :
    (equivSumSigma L α).symm (Sum.inr ⟨p, args⟩) = neg p.2 args := rfl

instance instFinite [Finite (Σ n, L.Relations n)] [Finite α] : Finite (Literal L α) :=
  Finite.of_equiv _ (equivSumSigma L α).symm

noncomputable instance instFintype [Finite (Σ n, L.Relations n)] [Fintype α] :
    Fintype (Literal L α) := Fintype.ofFinite (Literal L α)

end Literal

end Literals

/-! ### 2. Negation Normal Form Formulas (`NNFFormula`) -/

section NNFFormulas
/-- First-order formulas in negation normal form over `L`, with free variables in `α` and `n`
bound-variable slots `Fin n`. -/
inductive NNFFormula (L : Language.{u, v}) (α : Type w) : ℕ → Type max u v w
  | top {n : ℕ} : NNFFormula L α n
  | bot {n : ℕ} : NNFFormula L α n
  | equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : NNFFormula L α n
  | notEqual {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : NNFFormula L α n
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) : NNFFormula L α n
  | negRel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) : NNFFormula L α n
  | and {n : ℕ} (φ ψ : NNFFormula L α n) : NNFFormula L α n
  | or {n : ℕ} (φ ψ : NNFFormula L α n) : NNFFormula L α n
  | all {n : ℕ} (φ : NNFFormula L α (n + 1)) : NNFFormula L α n
  | ex {n : ℕ} (φ : NNFFormula L α (n + 1)) : NNFFormula L α n

/-- A closed first-order sentence in negation normal form. -/
abbrev NNFSentence (L : Language.{u, v}) := NNFFormula L Empty 0

namespace NNFFormula
variable {L : Language.{u, v}} {α : Type w} {β : Type w'} {γ : Type w''}
instance {n : ℕ} : Inhabited (NNFFormula L α n) := ⟨.bot⟩

/-- Syntactic quantifier rank of an `NNFFormula`. -/
def quantifierRank : ∀ {n : ℕ}, NNFFormula L α n → ℕ
  | _, .top | _, .bot | _, .equal _ _ | _, .notEqual _ _ | _, .rel _ _ | _, .negRel _ _ => 0
  | _, .and φ ψ | _, .or φ ψ => max φ.quantifierRank ψ.quantifierRank
  | _, .all φ | _, .ex φ => φ.quantifierRank + 1

section
variable {n l : ℕ}
@[simp] theorem quantifierRank_top : (top : NNFFormula L α n).quantifierRank = 0 := rfl

@[simp] theorem quantifierRank_bot : (bot : NNFFormula L α n).quantifierRank = 0 := rfl

@[simp] theorem quantifierRank_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (equal t₁ t₂).quantifierRank = 0 := rfl

@[simp] theorem quantifierRank_notEqual (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (notEqual t₁ t₂).quantifierRank = 0 := rfl

@[simp] theorem quantifierRank_rel (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).quantifierRank = 0 := rfl

@[simp] theorem quantifierRank_negRel (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (negRel R ts).quantifierRank = 0 := rfl

@[simp] theorem quantifierRank_and (φ ψ : NNFFormula L α n) :
    (and φ ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := rfl

@[simp] theorem quantifierRank_or (φ ψ : NNFFormula L α n) :
    (or φ ψ).quantifierRank = max φ.quantifierRank ψ.quantifierRank := rfl

@[simp] theorem quantifierRank_all (φ : NNFFormula L α (n + 1)) :
    (all φ).quantifierRank = φ.quantifierRank + 1 := rfl

@[simp] theorem quantifierRank_ex (φ : NNFFormula L α (n + 1)) :
    (ex φ).quantifierRank = φ.quantifierRank + 1 := rfl
end
/-- Relabelling free variables of an `NNFFormula` along `f : α → β`. -/
def relabel (f : α → β) : ∀ {n : ℕ}, NNFFormula L α n → NNFFormula L β n
  | _, .top => .top
  | _, .bot => .bot
  | _, .equal t₁ t₂ => .equal (t₁.relabel (Sum.map f id)) (t₂.relabel (Sum.map f id))
  | _, .notEqual t₁ t₂ => .notEqual (t₁.relabel (Sum.map f id)) (t₂.relabel (Sum.map f id))
  | _, .rel R ts => .rel R fun i ↦ (ts i).relabel (Sum.map f id)
  | _, .negRel R ts => .negRel R fun i ↦ (ts i).relabel (Sum.map f id)
  | _, .and φ ψ => .and (φ.relabel f) (ψ.relabel f)
  | _, .or φ ψ => .or (φ.relabel f) (ψ.relabel f)
  | _, .all φ => .all (φ.relabel f)
  | _, .ex φ => .ex (φ.relabel f)

section
variable (f : α → β) {n l : ℕ}
@[simp] theorem relabel_top : (top : NNFFormula L α n).relabel f = top := rfl

@[simp] theorem relabel_bot : (bot : NNFFormula L α n).relabel f = bot := rfl

@[simp] theorem relabel_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (equal t₁ t₂).relabel f = equal (t₁.relabel (Sum.map f id)) (t₂.relabel (Sum.map f id)) := rfl

@[simp] theorem relabel_notEqual (t₁ t₂ : L.Term (α ⊕ Fin n)) : (notEqual t₁ t₂).relabel f =
    notEqual (t₁.relabel (Sum.map f id)) (t₂.relabel (Sum.map f id)) := rfl

@[simp] theorem relabel_rel (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).relabel f = rel R fun i ↦ (ts i).relabel (Sum.map f id) := rfl

@[simp] theorem relabel_negRel (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (negRel R ts).relabel f = negRel R fun i ↦ (ts i).relabel (Sum.map f id) := rfl

@[simp] theorem relabel_and (φ ψ : NNFFormula L α n) :
    (and φ ψ).relabel f = and (φ.relabel f) (ψ.relabel f) := rfl

@[simp] theorem relabel_or (φ ψ : NNFFormula L α n) :
    (or φ ψ).relabel f = or (φ.relabel f) (ψ.relabel f) := rfl

@[simp] theorem relabel_all (φ : NNFFormula L α (n + 1)) :
    (all φ).relabel f = all (φ.relabel f) := rfl

@[simp] theorem relabel_ex (φ : NNFFormula L α (n + 1)) : (ex φ).relabel f = ex (φ.relabel f) := rfl
end
@[simp] theorem relabel_id {n : ℕ} (φ : NNFFormula L α n) : φ.relabel id = φ := by
  induction φ <;> simp_all

@[simp] theorem relabel_comp (g : β → γ) (f : α → β) {n : ℕ} (φ : NNFFormula L α n) :
    φ.relabel (g ∘ f) = (φ.relabel f).relabel g := by induction φ <;> simp_all [Sum.map_comp_map]

@[simp] theorem quantifierRank_relabel (f : α → β) {n : ℕ} (φ : NNFFormula L α n) :
    (φ.relabel f).quantifierRank = φ.quantifierRank := by induction φ <;> simp_all

/-! #### Derived Combinators -/
/-- Finite conjunction of a list of `NNFFormula`s, defaulting to `top` on `[]`. -/
def conjList {n : ℕ} : List (NNFFormula L α n) → NNFFormula L α n
  | [] => .top | φ :: φs => .and φ (conjList φs)

@[simp] theorem conjList_nil {n : ℕ} : conjList ([] : List (NNFFormula L α n)) = top := rfl

@[simp] theorem conjList_cons {n : ℕ} (φ : NNFFormula L α n) (φs : List (NNFFormula L α n)) :
    conjList (φ :: φs) = and φ (conjList φs) := rfl

@[simp] theorem relabel_conjList (f : α → β) {n : ℕ} (φs : List (NNFFormula L α n)) :
    (conjList φs).relabel f = conjList (φs.map (relabel f)) := by
  induction φs with | nil => rfl | cons _ _ ih => simp [ih]

theorem quantifierRank_conjList_le {n : ℕ} (φs : List (NNFFormula L α n)) (k : ℕ) :
    (conjList φs).quantifierRank ≤ k ↔ ∀ φ ∈ φs, φ.quantifierRank ≤ k := by
  induction φs with | nil => simp | cons _ _ ih => simp [ih]

/-- Finite disjunction of a list of `NNFFormula`s, defaulting to `bot` on `[]`. -/
def disjList {n : ℕ} : List (NNFFormula L α n) → NNFFormula L α n
  | [] => .bot | φ :: φs => .or φ (disjList φs)

@[simp] theorem disjList_nil {n : ℕ} : disjList ([] : List (NNFFormula L α n)) = bot := rfl

@[simp] theorem disjList_cons {n : ℕ} (φ : NNFFormula L α n) (φs : List (NNFFormula L α n)) :
    disjList (φ :: φs) = or φ (disjList φs) := rfl

@[simp] theorem relabel_disjList (f : α → β) {n : ℕ} (φs : List (NNFFormula L α n)) :
    (disjList φs).relabel f = disjList (φs.map (relabel f)) := by
  induction φs with | nil => rfl | cons _ _ ih => simp [ih]

theorem quantifierRank_disjList_le {n : ℕ} (φs : List (NNFFormula L α n)) (k : ℕ) :
    (disjList φs).quantifierRank ≤ k ↔ ∀ φ ∈ φs, φ.quantifierRank ≤ k := by
  induction φs with | nil => simp | cons _ _ ih => simp [ih]

/-- Iterated conjunction `θ^e` via `and`, with `top` for `e = 0`. -/
def powAnd {n : ℕ} (θ : NNFFormula L α n) : ℕ → NNFFormula L α n
  | 0 => .top | e + 1 => .and (powAnd θ e) θ

@[simp] theorem powAnd_zero {n : ℕ} (θ : NNFFormula L α n) : powAnd θ 0 = top := rfl

@[simp] theorem powAnd_succ {n : ℕ} (θ : NNFFormula L α n) (e : ℕ) :
    powAnd θ (e + 1) = and (powAnd θ e) θ := rfl

@[simp] theorem relabel_powAnd (f : α → β) {n : ℕ} (θ : NNFFormula L α n) (e : ℕ) :
    (powAnd θ e).relabel f = powAnd (θ.relabel f) e := by
  induction e with | zero => rfl | succ _ ih => simp [ih]

theorem quantifierRank_powAnd_le {n : ℕ} (θ : NNFFormula L α n) (e : ℕ) :
    (powAnd θ e).quantifierRank ≤ θ.quantifierRank := by
  induction e with | zero => simp | succ _ ih => simp [ih]

/-- Iterated disjunction `e · θ` via `or`, with `bot` for `e = 0`. -/
def nsmulOr {n : ℕ} (e : ℕ) (θ : NNFFormula L α n) : NNFFormula L α n :=
  match e with | 0 => .bot | e + 1 => .or (nsmulOr e θ) θ

@[simp] theorem nsmulOr_zero {n : ℕ} (θ : NNFFormula L α n) : nsmulOr 0 θ = bot := rfl

@[simp] theorem nsmulOr_succ {n : ℕ} (e : ℕ) (θ : NNFFormula L α n) :
    nsmulOr (e + 1) θ = or (nsmulOr e θ) θ := rfl

@[simp] theorem relabel_nsmulOr (f : α → β) (e : ℕ) {n : ℕ} (θ : NNFFormula L α n) :
    (nsmulOr e θ).relabel f = nsmulOr e (θ.relabel f) := by
  induction e with | zero => rfl | succ _ ih => simp [ih]

theorem quantifierRank_nsmulOr_le (e : ℕ) {n : ℕ} (θ : NNFFormula L α n) :
    (nsmulOr e θ).quantifierRank ≤ θ.quantifierRank := by
  induction e with | zero => simp | succ _ ih => simp [ih]

/-! #### Quantifier Closure from `Fin n` Free Variables -/
/-- Variable reindexing map underlying `closeShift`. -/
def closeShiftMap (α : Type*) (n m : ℕ) : (α ⊕ Fin (n + 1)) ⊕ Fin m → (α ⊕ Fin n) ⊕ Fin (m + 1)
  | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
  | Sum.inl (Sum.inr k) => Fin.lastCases (Sum.inr 0) (fun i ↦ Sum.inl (Sum.inr i)) k
  | Sum.inr j => Sum.inr j.succ

@[simp] theorem closeShiftMap_inl_inl (α : Type*) (n m : ℕ) (a : α) :
    closeShiftMap α n m (Sum.inl (Sum.inl a)) = Sum.inl (Sum.inl a) := rfl

@[simp] theorem closeShiftMap_inl_inr_last (α : Type*) (n m : ℕ) :
    closeShiftMap α n m (Sum.inl (Sum.inr (Fin.last n))) = Sum.inr 0 := by simp [closeShiftMap]

@[simp] theorem closeShiftMap_inl_inr_castSucc (α : Type*) (n m : ℕ) (i : Fin n) :
    closeShiftMap α n m (Sum.inl (Sum.inr (Fin.castSucc i))) = Sum.inl (Sum.inr i) := by
  simp [closeShiftMap]

@[simp] theorem closeShiftMap_inr (α : Type*) (n m : ℕ) (j : Fin m) :
    closeShiftMap α n m (Sum.inr j) = Sum.inr j.succ := rfl

/-- Shifts the last free variable `Fin.last n` into bound slot `0`, keeping `Fin.castSucc i` as
free variable `i : Fin n` and shifting existing bound slots `j : Fin m` to `j.succ`. -/
def closeShift {n : ℕ} :
    ∀ {m : ℕ}, NNFFormula L (α ⊕ Fin (n + 1)) m → NNFFormula L (α ⊕ Fin n) (m + 1)
  | _, .top => .top
  | _, .bot => .bot
  | m, .equal t₁ t₂ => .equal (t₁.relabel (closeShiftMap α n m)) (t₂.relabel (closeShiftMap α n m))
  | m, .notEqual t₁ t₂ =>
    .notEqual (t₁.relabel (closeShiftMap α n m)) (t₂.relabel (closeShiftMap α n m))
  | m, .rel R ts => .rel R fun i ↦ (ts i).relabel (closeShiftMap α n m)
  | m, .negRel R ts => .negRel R fun i ↦ (ts i).relabel (closeShiftMap α n m)
  | _, .and φ ψ => .and φ.closeShift ψ.closeShift
  | _, .or φ ψ => .or φ.closeShift ψ.closeShift
  | _, .all φ => .all φ.closeShift
  | _, .ex φ => .ex φ.closeShift

section
variable {n m l : ℕ}
@[simp] theorem closeShift_top : (top : NNFFormula L (α ⊕ Fin (n + 1)) m).closeShift = top := rfl

@[simp] theorem closeShift_bot : (bot : NNFFormula L (α ⊕ Fin (n + 1)) m).closeShift = bot := rfl

@[simp] theorem closeShift_equal (t₁ t₂ : L.Term ((α ⊕ Fin (n + 1)) ⊕ Fin m)) :
    (equal t₁ t₂).closeShift =
      equal (t₁.relabel (closeShiftMap α n m)) (t₂.relabel (closeShiftMap α n m)) := rfl

@[simp] theorem closeShift_notEqual (t₁ t₂ : L.Term ((α ⊕ Fin (n + 1)) ⊕ Fin m)) :
    (notEqual t₁ t₂).closeShift =
      notEqual (t₁.relabel (closeShiftMap α n m)) (t₂.relabel (closeShiftMap α n m)) := rfl

@[simp] theorem closeShift_rel (R : L.Relations l)
    (ts : Fin l → L.Term ((α ⊕ Fin (n + 1)) ⊕ Fin m)) :
    (rel R ts).closeShift = rel R fun i ↦ (ts i).relabel (closeShiftMap α n m) := rfl

@[simp] theorem closeShift_negRel (R : L.Relations l)
    (ts : Fin l → L.Term ((α ⊕ Fin (n + 1)) ⊕ Fin m)) :
    (negRel R ts).closeShift = negRel R fun i ↦ (ts i).relabel (closeShiftMap α n m) := rfl

@[simp] theorem closeShift_and (φ ψ : NNFFormula L (α ⊕ Fin (n + 1)) m) :
    (and φ ψ).closeShift = and φ.closeShift ψ.closeShift := rfl

@[simp] theorem closeShift_or (φ ψ : NNFFormula L (α ⊕ Fin (n + 1)) m) :
    (or φ ψ).closeShift = or φ.closeShift ψ.closeShift := rfl

@[simp] theorem closeShift_all (φ : NNFFormula L (α ⊕ Fin (n + 1)) (m + 1)) :
    (all φ).closeShift = all φ.closeShift := rfl

@[simp] theorem closeShift_ex (φ : NNFFormula L (α ⊕ Fin (n + 1)) (m + 1)) :
    (ex φ).closeShift = ex φ.closeShift := rfl

@[simp] theorem quantifierRank_closeShift (φ : NNFFormula L (α ⊕ Fin (n + 1)) m) :
    φ.closeShift.quantifierRank = φ.quantifierRank := by induction φ <;> simp_all
end
/-- Wraps all `m` bound-variable slots of `φ : NNFFormula L α m` in existential quantifiers. -/
def exsBound : ∀ {m : ℕ}, NNFFormula L α m → NNFFormula L α 0
  | 0, φ => φ | _ + 1, φ => exsBound φ.ex

@[simp] theorem exsBound_zero (φ : NNFFormula L α 0) : exsBound φ = φ := rfl

@[simp] theorem exsBound_succ {m : ℕ} (φ : NNFFormula L α (m + 1)) :
    exsBound φ = exsBound φ.ex := rfl

@[simp] theorem quantifierRank_exsBound :
    ∀ {m : ℕ} (φ : NNFFormula L α m), (exsBound φ).quantifierRank = φ.quantifierRank + m
  | 0, _ => rfl | _ + 1, φ => by rw [exsBound_succ, quantifierRank_exsBound φ.ex]; simp; omega

/-- Auxiliary accumulator closing `Fin n` free variables and `Fin m` bound slots existentially. -/
def exsAux : ∀ {n m : ℕ}, NNFFormula L (Empty ⊕ Fin n) m → NNFSentence L
  | 0, _, φ => exsBound (φ.relabel (Sum.elim id Fin.elim0)) | _ + 1, _, φ => exsAux φ.closeShift

@[simp] theorem exsAux_zero {m : ℕ} (φ : NNFFormula L (Empty ⊕ Fin 0) m) :
    exsAux φ = exsBound (φ.relabel (Sum.elim id Fin.elim0)) := rfl

@[simp] theorem exsAux_succ {n m : ℕ} (φ : NNFFormula L (Empty ⊕ Fin (n + 1)) m) :
    exsAux φ = exsAux φ.closeShift := rfl

@[simp] theorem quantifierRank_exsAux :
    ∀ {n m : ℕ} (φ : NNFFormula L (Empty ⊕ Fin n) m),
      (exsAux φ).quantifierRank = φ.quantifierRank + n + m
  | 0, _, φ => by simp | _ + 1, _, φ => by rw [exsAux_succ, quantifierRank_exsAux]; simp; omega

/-- Existential closure of an `NNFFormula L (Empty ⊕ Fin n) 0` into an `NNFSentence L`. -/
def exs {n : ℕ} (φ : NNFFormula L (Empty ⊕ Fin n) 0) : NNFSentence L := exsAux φ

theorem exs_def {n : ℕ} (φ : NNFFormula L (Empty ⊕ Fin n) 0) : φ.exs = exsAux φ := rfl

@[simp] theorem quantifierRank_exs {n : ℕ} (φ : NNFFormula L (Empty ⊕ Fin n) 0) :
    φ.exs.quantifierRank = φ.quantifierRank + n := by simp [exs]

/-- Existential closure of an `NNFFormula L (Fin n) 0` into an `NNFSentence L`. -/
def exsOfFin {n : ℕ} (φ : NNFFormula L (Fin n) 0) : NNFSentence L := (φ.relabel Sum.inr).exs

theorem exsOfFin_def {n : ℕ} (φ : NNFFormula L (Fin n) 0) :
    φ.exsOfFin = (φ.relabel Sum.inr).exs := rfl

@[simp] theorem quantifierRank_exsOfFin {n : ℕ} (φ : NNFFormula L (Fin n) 0) :
    φ.exsOfFin.quantifierRank = φ.quantifierRank + n := by simp [exsOfFin]

/-- Wraps all `m` bound-variable slots of `φ : NNFFormula L α m` in universal quantifiers. -/
def allsBound : ∀ {m : ℕ}, NNFFormula L α m → NNFFormula L α 0
  | 0, φ => φ | _ + 1, φ => allsBound φ.all

@[simp] theorem allsBound_zero (φ : NNFFormula L α 0) : allsBound φ = φ := rfl

@[simp] theorem allsBound_succ {m : ℕ} (φ : NNFFormula L α (m + 1)) :
    allsBound φ = allsBound φ.all := rfl

@[simp] theorem quantifierRank_allsBound :
    ∀ {m : ℕ} (φ : NNFFormula L α m), (allsBound φ).quantifierRank = φ.quantifierRank + m
  | 0, _ => rfl | _ + 1, φ => by rw [allsBound_succ, quantifierRank_allsBound φ.all]; simp; omega

/-- Auxiliary accumulator closing `Fin n` free variables and `Fin m` bound slots universally. -/
def allsAux : ∀ {n m : ℕ}, NNFFormula L (Empty ⊕ Fin n) m → NNFSentence L
  | 0, _, φ => allsBound (φ.relabel (Sum.elim id Fin.elim0)) | _ + 1, _, φ => allsAux φ.closeShift

@[simp] theorem allsAux_zero {m : ℕ} (φ : NNFFormula L (Empty ⊕ Fin 0) m) :
    allsAux φ = allsBound (φ.relabel (Sum.elim id Fin.elim0)) := rfl

@[simp] theorem allsAux_succ {n m : ℕ} (φ : NNFFormula L (Empty ⊕ Fin (n + 1)) m) :
    allsAux φ = allsAux φ.closeShift := rfl

@[simp] theorem quantifierRank_allsAux :
    ∀ {n m : ℕ} (φ : NNFFormula L (Empty ⊕ Fin n) m),
      (allsAux φ).quantifierRank = φ.quantifierRank + n + m
  | 0, _, φ => by simp | _ + 1, _, φ => by rw [allsAux_succ, quantifierRank_allsAux]; simp; omega

/-- Universal closure of an `NNFFormula L (Empty ⊕ Fin n) 0` into an `NNFSentence L`. -/
def alls {n : ℕ} (φ : NNFFormula L (Empty ⊕ Fin n) 0) : NNFSentence L := allsAux φ

theorem alls_def {n : ℕ} (φ : NNFFormula L (Empty ⊕ Fin n) 0) : φ.alls = allsAux φ := rfl

@[simp] theorem quantifierRank_alls {n : ℕ} (φ : NNFFormula L (Empty ⊕ Fin n) 0) :
    φ.alls.quantifierRank = φ.quantifierRank + n := by simp [alls]

/-- Universal closure of an `NNFFormula L (Fin n) 0` into an `NNFSentence L`. -/
def allsOfFin {n : ℕ} (φ : NNFFormula L (Fin n) 0) : NNFSentence L := (φ.relabel Sum.inr).alls

theorem allsOfFin_def {n : ℕ} (φ : NNFFormula L (Fin n) 0) :
    φ.allsOfFin = (φ.relabel Sum.inr).alls := rfl

@[simp] theorem quantifierRank_allsOfFin {n : ℕ} (φ : NNFFormula L (Fin n) 0) :
    φ.allsOfFin.quantifierRank = φ.quantifierRank + n := by simp [allsOfFin]

/-! #### Negation and Bridge to `BoundedFormula` -/
/-- Syntactic negation of an `NNFFormula` via De Morgan duality. -/
def neg : ∀ {n : ℕ}, NNFFormula L α n → NNFFormula L α n
  | _, .top => .bot
  | _, .bot => .top
  | _, .equal t₁ t₂ => .notEqual t₁ t₂
  | _, .notEqual t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .negRel R ts
  | _, .negRel R ts => .rel R ts
  | _, .and φ ψ => .or φ.neg ψ.neg
  | _, .or φ ψ => .and φ.neg ψ.neg
  | _, .all φ => .ex φ.neg
  | _, .ex φ => .all φ.neg

section
variable {n l : ℕ}
@[simp] theorem neg_top : (top : NNFFormula L α n).neg = bot := rfl

@[simp] theorem neg_bot : (bot : NNFFormula L α n).neg = top := rfl

@[simp] theorem neg_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) : (equal t₁ t₂).neg = notEqual t₁ t₂ := rfl

@[simp] theorem neg_notEqual (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (notEqual t₁ t₂).neg = equal t₁ t₂ := rfl

@[simp] theorem neg_rel (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).neg = negRel R ts := rfl

@[simp] theorem neg_negRel (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (negRel R ts).neg = rel R ts := rfl

@[simp] theorem neg_and (φ ψ : NNFFormula L α n) : (and φ ψ).neg = or φ.neg ψ.neg := rfl

@[simp] theorem neg_or (φ ψ : NNFFormula L α n) : (or φ ψ).neg = and φ.neg ψ.neg := rfl

@[simp] theorem neg_all (φ : NNFFormula L α (n + 1)) : (all φ).neg = ex φ.neg := rfl

@[simp] theorem neg_ex (φ : NNFFormula L α (n + 1)) : (ex φ).neg = all φ.neg := rfl

@[simp] theorem neg_neg (φ : NNFFormula L α n) : φ.neg.neg = φ := by induction φ <;> simp_all

@[simp] theorem quantifierRank_neg (φ : NNFFormula L α n) :
    φ.neg.quantifierRank = φ.quantifierRank := by induction φ <;> simp_all

@[simp] theorem relabel_neg (f : α → β) (φ : NNFFormula L α n) :
    φ.neg.relabel f = (φ.relabel f).neg := by induction φ <;> simp_all
end
/-- Embedding of `NNFFormula` into Mathlib's `L.BoundedFormula`. -/
def toBoundedFormula : ∀ {n : ℕ}, NNFFormula L α n → L.BoundedFormula α n
  | _, .top => ⊤
  | _, .bot => ⊥
  | _, .equal t₁ t₂ => t₁.bdEqual t₂
  | _, .notEqual t₁ t₂ => (t₁.bdEqual t₂).not
  | _, .rel R ts => R.boundedFormula ts
  | _, .negRel R ts => (R.boundedFormula ts).not
  | _, .and φ ψ => φ.toBoundedFormula ⊓ ψ.toBoundedFormula
  | _, .or φ ψ => φ.toBoundedFormula ⊔ ψ.toBoundedFormula
  | _, .all φ => φ.toBoundedFormula.all
  | _, .ex φ => φ.toBoundedFormula.ex

section
variable {n l : ℕ}
@[simp] theorem toBoundedFormula_top : (top : NNFFormula L α n).toBoundedFormula = ⊤ := rfl

@[simp] theorem toBoundedFormula_bot : (bot : NNFFormula L α n).toBoundedFormula = ⊥ := rfl

@[simp] theorem toBoundedFormula_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (equal t₁ t₂).toBoundedFormula = t₁.bdEqual t₂ := rfl

@[simp] theorem toBoundedFormula_notEqual (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (notEqual t₁ t₂).toBoundedFormula = (t₁.bdEqual t₂).not := rfl

@[simp] theorem toBoundedFormula_rel (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).toBoundedFormula = R.boundedFormula ts := rfl

@[simp] theorem toBoundedFormula_negRel (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (negRel R ts).toBoundedFormula = (R.boundedFormula ts).not := rfl

@[simp] theorem toBoundedFormula_and (φ ψ : NNFFormula L α n) :
    (and φ ψ).toBoundedFormula = φ.toBoundedFormula ⊓ ψ.toBoundedFormula := rfl

@[simp] theorem toBoundedFormula_or (φ ψ : NNFFormula L α n) :
    (or φ ψ).toBoundedFormula = φ.toBoundedFormula ⊔ ψ.toBoundedFormula := rfl

@[simp] theorem toBoundedFormula_all (φ : NNFFormula L α (n + 1)) :
    (all φ).toBoundedFormula = φ.toBoundedFormula.all := rfl

@[simp] theorem toBoundedFormula_ex (φ : NNFFormula L α (n + 1)) :
    (ex φ).toBoundedFormula = φ.toBoundedFormula.ex := rfl
end
@[simp] theorem realize_toBoundedFormula_neg {A : Type*} [L.Structure A] {n : ℕ}
    (φ : NNFFormula L α n) (v : α → A) (xs : Fin n → A) :
    φ.neg.toBoundedFormula.Realize v xs ↔ ¬ φ.toBoundedFormula.Realize v xs := by
  induction φ <;> simp_all [not_or, not_forall, not_exists]; tauto

end NNFFormula

namespace BoundedFormula
variable {L : Language.{u, v}} {α : Type w}
/-- Translation of an arbitrary `L.BoundedFormula α n` into negation normal form. -/
def toNNF : ∀ {n : ℕ}, L.BoundedFormula α n → NNFFormula L α n
  | _, .falsum => .bot
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .imp φ ψ => .or φ.toNNF.neg ψ.toNNF
  | _, .all φ => .all φ.toNNF

section
variable {n l : ℕ}
@[simp] theorem toNNF_falsum : (falsum : L.BoundedFormula α n).toNNF = NNFFormula.bot := rfl

@[simp] theorem toNNF_bot : (⊥ : L.BoundedFormula α n).toNNF = NNFFormula.bot := rfl

@[simp] theorem toNNF_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (equal t₁ t₂).toNNF = NNFFormula.equal t₁ t₂ := rfl

@[simp] theorem toNNF_rel (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts).toNNF = NNFFormula.rel R ts := rfl

@[simp] theorem toNNF_imp (φ ψ : L.BoundedFormula α n) :
    (φ.imp ψ).toNNF = NNFFormula.or φ.toNNF.neg ψ.toNNF := rfl

@[simp] theorem toNNF_all (φ : L.BoundedFormula α (n + 1)) :
    φ.all.toNNF = NNFFormula.all φ.toNNF := rfl
end
/-- Classical realization equivalence: converting a `BoundedFormula` to negation normal form and
embedding back preserves realization in every `L`-structure. -/
@[simp] theorem realize_toNNF {A : Type*} [L.Structure A] :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (v : α → A) (xs : Fin n → A),
      φ.toNNF.toBoundedFormula.Realize v xs ↔ φ.Realize v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal _ _, _, _ => Iff.rfl
  | _, .rel _ _, _, _ => Iff.rfl
  | _, .imp φ ψ, v, xs => by simp [realize_toNNF φ v xs, realize_toNNF ψ v xs, imp_iff_not_or]
  | _, .all φ, v, xs => by simp [realize_toNNF φ v]

end BoundedFormula

end NNFFormulas


end FirstOrder.Language
