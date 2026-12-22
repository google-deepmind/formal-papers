module

public import PaperLib.Logic.Substructural.BunchedLogic.Bunch
import Mathlib.Data.Set.Basic

/-!
# Base-Extension Semantics and Soundness for Bunched Implications

This module develops the syntax (`BIFormula`), sequent calculus (`BIDeriv`), atomic base
derivability (`BunchBaseDerives`), Base-extension Semantics (`BIFormula.BaseSupports`,
`Bunch.BaseSupports`, `Bunch.BaseEntailsIn`, `Bunch.BaseEntails`), refinement preservation, and
Soundness for the Logic of Bunched Implications (`BI`) over `α : Type u`, under standard Lean
axioms.

## Main declarations

- `PaperLib.BunchedLogic.BIFormula`, `PaperLib.BunchedLogic.BIFormula.neg`,
  `PaperLib.BunchedLogic.BIFormula.biimp`, `PaperLib.BunchedLogic.BIFormula.map`,
  `PaperLib.BunchedLogic.BIFormula.varFinset`, `PaperLib.BunchedLogic.BIFormula.subformulas`:
  BI formulas over `α : Type u` with `@[simp, grind =]` equations.
- `PaperLib.BunchedLogic.BIDeriv`, `PaperLib.BunchedLogic.BIDeriv.of_equiv`,
  `PaperLib.BunchedLogic.BIDeriv.of_bunchExt`, `PaperLib.BunchedLogic.BIDeriv.map`:
  the `LBI` sequent calculus.
- `PaperLib.BunchedLogic.BunchAtomicRule`, `PaperLib.BunchedLogic.BunchAtomicRule.axiomRule`,
  `PaperLib.BunchedLogic.BunchAtomicRule.rule`, `PaperLib.BunchedLogic.BunchAtomicBase`,
  `PaperLib.BunchedLogic.BunchBaseDerives`, `PaperLib.BunchedLogic.BunchBaseDerives.mono_base`,
  `PaperLib.BunchedLogic.BunchBaseDerives.of_equiv`,
  `PaperLib.BunchedLogic.BunchBaseDerives.of_bunchExt`: sequent-style atomic rules, bases, and
  base derivability.
- `PaperLib.BunchedLogic.BIFormula.BaseSupports`, `PaperLib.BunchedLogic.Bunch.BaseSupports`,
  `PaperLib.BunchedLogic.Bunch.BaseEntailsIn`, `PaperLib.BunchedLogic.Bunch.BaseEntails`:
  Base-extension Semantics (`B-eS`) support and entailment judgments.
- `PaperLib.BunchedLogic.BIFormula.BaseSupports.mono_base`,
  `PaperLib.BunchedLogic.Bunch.BaseSupports.mono_base`,
  `PaperLib.BunchedLogic.BIFormula.BaseSupports.of_bunchExt`,
  `PaperLib.BunchedLogic.Bunch.BaseSupports.of_bunchExt`,
  `PaperLib.BunchedLogic.BIFormula.BaseSupports.of_equiv`,
  `PaperLib.BunchedLogic.Bunch.BaseSupports.of_equiv`: monotonicity under base inclusion, bunch
  extension, and coherent equivalence.
- `PaperLib.BunchedLogic.BIFormula.BaseSupports.of_derives_le`,
  `PaperLib.BunchedLogic.Bunch.BaseSupports.of_derives_le`,
  `PaperLib.BunchedLogic.BIFormula.BaseSupports.of_axiom_derives_le`,
  `PaperLib.BunchedLogic.BIFormula.not_baseSupports_of_pointwise_derives_le`: derivability-order
  refinement preservation under base extensions, axiom-only specialization, and sharpness
  counterexample.
- `PaperLib.BunchedLogic.Bunch.BaseSupports.replace_context`,
  `PaperLib.BunchedLogic.Bunch.BaseSupports.of_formula_equiv`,
  `PaperLib.BunchedLogic.BIFormula.BaseSupports.cont`,
  `PaperLib.BunchedLogic.BIFormula.BaseSupports.elim_context`: context replacement, contraction, and
  elimination lemmas.
- `PaperLib.BunchedLogic.BIDeriv.baseEntails`, `PaperLib.BunchedLogic.not_biDeriv_addUnit_bot`,
  `PaperLib.BunchedLogic.not_biDeriv_mulUnit_bot`,
  `PaperLib.BunchedLogic.not_biDeriv_var_of_ne`: Soundness of `LBI` and consistency witnesses.

## References

- O'Hearn and Pym, *The Logic of Bunched Implications*, Bull. Symb. Log. 5(2):215–244, 1999.
- Pym, *The Semantics and Proof Theory of the Logic of Bunched Implications*, Applied Logic Series
  26, Springer, 2002.
- Gu, Gheorghiu, and Pym, *Proof-theoretic Semantics for the Logic of Bunched Implications*,
  Studia Logica, 2025, DOI `10.1007/s11225-025-10202-z`.
* Alexander V. Gheorghiu, Tao Gu, David J. Pym, *Inferentialist Resource Semantics*,
  arXiv:2402.09217 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace PaperLib.BunchedLogic

/-! ### BI Formulas -/

/-- Formulas of the Logic of Bunched Implications (`BI`) over an atomic carrier `α : Type u`. -/
inductive BIFormula (α : Type u) : Type u where
  /-- Atomic proposition `p : α`. -/
  | var (p : α) : BIFormula α
  /-- Additive verum `⊤`. -/
  | top : BIFormula α
  /-- Additive falsum `⊥`. -/
  | bot : BIFormula α
  /-- Additive conjunction `φ ∧ ψ`. -/
  | and (φ ψ : BIFormula α) : BIFormula α
  /-- Additive disjunction `φ ∨ ψ`. -/
  | or (φ ψ : BIFormula α) : BIFormula α
  /-- Additive implication `φ → ψ`. -/
  | imp (φ ψ : BIFormula α) : BIFormula α
  /-- Multiplicative verum `⊤*`. -/
  | mtop : BIFormula α
  /-- Multiplicative conjunction `φ * ψ`. -/
  | mand (φ ψ : BIFormula α) : BIFormula α
  /-- Multiplicative implication (magic wand) `φ -* ψ`. -/
  | wand (φ ψ : BIFormula α) : BIFormula α
  deriving DecidableEq

namespace BIFormula
section Syntax
variable {α : Type u} {β : Type v} {γ : Type w}

/-- `BIFormula α` is canonically inhabited by `BIFormula.top`. -/
instance instInhabited : Inhabited (BIFormula α) := ⟨.top⟩
/-- Distinctness of `BIFormula.top` and `BIFormula.bot`. -/
theorem top_ne_bot : (top : BIFormula α) ≠ bot := nofun
/-- `BIFormula α` has at least two distinct formulas (`top` and `bot`). -/
instance instNontrivial : Nontrivial (BIFormula α) := ⟨⟨top, bot, top_ne_bot⟩⟩
/-- Syntactic negation `¬ φ := φ → ⊥`. -/
@[expose] def neg (φ : BIFormula α) : BIFormula α := φ.imp .bot
/-- Definitional unfolding of `BIFormula.neg`. -/
@[grind =] theorem neg_def (φ : BIFormula α) : φ.neg = φ.imp .bot := rfl
/-- Syntactic additive bi-implication `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def biimp (φ ψ : BIFormula α) : BIFormula α := .and (.imp φ ψ) (.imp ψ φ)
/-- Definitional unfolding of `BIFormula.biimp`. -/
@[grind =] theorem biimp_def (φ ψ : BIFormula α) :
    φ.biimp ψ = .and (.imp φ ψ) (.imp ψ φ) := rfl

/-- Functorial renaming `BIFormula.map f` along `f : α → β`. -/
@[expose] def map (f : α → β) : BIFormula α → BIFormula β
  | var p => var (f p)
  | top => top
  | bot => bot
  | and φ ψ => and (φ.map f) (ψ.map f)
  | or φ ψ => or (φ.map f) (ψ.map f)
  | imp φ ψ => imp (φ.map f) (ψ.map f)
  | mtop => mtop
  | mand φ ψ => mand (φ.map f) (ψ.map f)
  | wand φ ψ => wand (φ.map f) (ψ.map f)

@[simp, grind =] theorem map_var (f : α → β) (p : α) : (var p).map f = var (f p) := rfl
@[simp, grind =] theorem map_top (f : α → β) : (top : BIFormula α).map f = top := rfl
@[simp, grind =] theorem map_bot (f : α → β) : (bot : BIFormula α).map f = bot := rfl
@[simp, grind =] theorem map_and (f : α → β) (φ ψ : BIFormula α) :
    (and φ ψ).map f = and (φ.map f) (ψ.map f) := rfl
@[simp, grind =] theorem map_or (f : α → β) (φ ψ : BIFormula α) :
    (or φ ψ).map f = or (φ.map f) (ψ.map f) := rfl
@[simp, grind =] theorem map_imp (f : α → β) (φ ψ : BIFormula α) :
    (imp φ ψ).map f = imp (φ.map f) (ψ.map f) := rfl
@[simp, grind =] theorem map_mtop (f : α → β) : (mtop : BIFormula α).map f = mtop := rfl
@[simp, grind =] theorem map_mand (f : α → β) (φ ψ : BIFormula α) :
    (mand φ ψ).map f = mand (φ.map f) (ψ.map f) := rfl
@[simp, grind =] theorem map_wand (f : α → β) (φ ψ : BIFormula α) :
    (wand φ ψ).map f = wand (φ.map f) (ψ.map f) := rfl
/-- Mapping `id` fixes every formula. -/
@[simp] theorem map_id (φ : BIFormula α) : φ.map id = φ := by induction φ <;> simp [*]
/-- Composition law for `BIFormula.map` along `g ∘ f`. -/
theorem map_comp (g : β → γ) (f : α → β) (φ : BIFormula α) :
    φ.map (g ∘ f) = (φ.map f).map g := by induction φ <;> simp [*]
/-- Reassociated composition law `(φ.map f).map g = φ.map (g ∘ f)` for `simp`. -/
@[simp] theorem map_map (g : β → γ) (f : α → β) (φ : BIFormula α) :
    (φ.map f).map g = φ.map (g ∘ f) := (map_comp g f φ).symm

/-- Injectivity of `BIFormula.map f` when `f` is injective. -/
theorem map_injective {f : α → β} (hf : Function.Injective f) :
    Function.Injective (BIFormula.map f) := by
  intro φ ψ h
  induction φ generalizing ψ with
  | var p =>
    cases ψ <;> simp only [map_var, map_top, map_bot, map_and, map_or, map_imp, map_mtop,
      map_mand, map_wand, reduceCtorEq] at h
    exact congrArg var (hf (var.inj h))
  | top | bot | mtop => cases ψ <;> simp_all
  | and _ _ ih₁ ih₂ =>
    cases ψ with
    | and _ _ => simp only [map_and, and.injEq] at h; exact congrArg₂ and (ih₁ h.1) (ih₂ h.2)
    | _ => simp at h
  | or _ _ ih₁ ih₂ =>
    cases ψ with
    | or _ _ => simp only [map_or, or.injEq] at h; exact congrArg₂ or (ih₁ h.1) (ih₂ h.2)
    | _ => simp at h
  | imp _ _ ih₁ ih₂ =>
    cases ψ with
    | imp _ _ => simp only [map_imp, imp.injEq] at h; exact congrArg₂ imp (ih₁ h.1) (ih₂ h.2)
    | _ => simp at h
  | mand _ _ ih₁ ih₂ =>
    cases ψ with
    | mand _ _ => simp only [map_mand, mand.injEq] at h; exact congrArg₂ mand (ih₁ h.1) (ih₂ h.2)
    | _ => simp at h
  | wand _ _ ih₁ ih₂ =>
    cases ψ with
    | wand _ _ => simp only [map_wand, wand.injEq] at h; exact congrArg₂ wand (ih₁ h.1) (ih₂ h.2)
    | _ => simp at h

/-- Finite set of atomic variables occurring in `φ : BIFormula α`. -/
@[expose] def varFinset [DecidableEq α] : BIFormula α → Finset α
  | var p => {p}
  | top | bot | mtop => ∅
  | and φ ψ | or φ ψ | imp φ ψ | mand φ ψ | wand φ ψ => φ.varFinset ∪ ψ.varFinset

@[simp, grind =] theorem varFinset_var [DecidableEq α] (p : α) : (var p).varFinset = {p} := rfl
@[simp, grind =] theorem varFinset_top [DecidableEq α] : (top : BIFormula α).varFinset = ∅ := rfl
@[simp, grind =] theorem varFinset_bot [DecidableEq α] : (bot : BIFormula α).varFinset = ∅ := rfl
@[simp, grind =] theorem varFinset_mtop [DecidableEq α] :
    (mtop : BIFormula α).varFinset = ∅ := rfl
@[simp, grind =] theorem varFinset_and [DecidableEq α] (φ ψ : BIFormula α) :
    (and φ ψ).varFinset = φ.varFinset ∪ ψ.varFinset := rfl
@[simp, grind =] theorem varFinset_or [DecidableEq α] (φ ψ : BIFormula α) :
    (or φ ψ).varFinset = φ.varFinset ∪ ψ.varFinset := rfl
@[simp, grind =] theorem varFinset_imp [DecidableEq α] (φ ψ : BIFormula α) :
    (imp φ ψ).varFinset = φ.varFinset ∪ ψ.varFinset := rfl
@[simp, grind =] theorem varFinset_mand [DecidableEq α] (φ ψ : BIFormula α) :
    (mand φ ψ).varFinset = φ.varFinset ∪ ψ.varFinset := rfl
@[simp, grind =] theorem varFinset_wand [DecidableEq α] (φ ψ : BIFormula α) :
    (wand φ ψ).varFinset = φ.varFinset ∪ ψ.varFinset := rfl

/-- Membership characterization for `(φ.map f).varFinset`. -/
@[simp, grind =] theorem mem_varFinset_map [DecidableEq α] [DecidableEq β]
    (f : α → β) (φ : BIFormula α) (b : β) :
    b ∈ (φ.map f).varFinset ↔ ∃ a ∈ φ.varFinset, f a = b := by
  induction φ with
  | var p => simp [eq_comm]
  | top | bot | mtop => simp
  | and _ _ ihφ ihψ | or _ _ ihφ ihψ | imp _ _ ihφ ihψ
  | mand _ _ ihφ ihψ | wand _ _ ihφ ihψ =>
    simp only [map_and, map_or, map_imp, map_mand, map_wand, varFinset_and, varFinset_or,
      varFinset_imp, varFinset_mand, varFinset_wand, Finset.mem_union, ihφ, ihψ]
    grind

/-- Finite set of syntactic subformulas of `φ : BIFormula α`. -/
@[expose] def subformulas [DecidableEq α] : BIFormula α → Finset (BIFormula α)
  | var p => {var p}
  | top => {top}
  | bot => {bot}
  | mtop => {mtop}
  | and φ ψ => insert (and φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | or φ ψ => insert (or φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | imp φ ψ => insert (imp φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | mand φ ψ => insert (mand φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | wand φ ψ => insert (wand φ ψ) (φ.subformulas ∪ ψ.subformulas)

@[simp, grind =] theorem subformulas_var [DecidableEq α] (p : α) :
    (var p).subformulas = {var p} := rfl
@[simp, grind =] theorem subformulas_top [DecidableEq α] :
    (top : BIFormula α).subformulas = {top} := rfl
@[simp, grind =] theorem subformulas_bot [DecidableEq α] :
    (bot : BIFormula α).subformulas = {bot} := rfl
@[simp, grind =] theorem subformulas_mtop [DecidableEq α] :
    (mtop : BIFormula α).subformulas = {mtop} := rfl
@[simp, grind =] theorem subformulas_and [DecidableEq α] (φ ψ : BIFormula α) :
    (and φ ψ).subformulas = insert (and φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl
@[simp, grind =] theorem subformulas_or [DecidableEq α] (φ ψ : BIFormula α) :
    (or φ ψ).subformulas = insert (or φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl
@[simp, grind =] theorem subformulas_imp [DecidableEq α] (φ ψ : BIFormula α) :
    (imp φ ψ).subformulas = insert (imp φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl
@[simp, grind =] theorem subformulas_mand [DecidableEq α] (φ ψ : BIFormula α) :
    (mand φ ψ).subformulas = insert (mand φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl
@[simp, grind =] theorem subformulas_wand [DecidableEq α] (φ ψ : BIFormula α) :
    (wand φ ψ).subformulas = insert (wand φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl
/-- Every formula `φ` belongs to `φ.subformulas`. -/
@[simp] theorem self_mem_subformulas [DecidableEq α] (φ : BIFormula α) :
    φ ∈ φ.subformulas := by cases φ <;> simp

end Syntax
end BIFormula

/-! ### LBI Sequent Calculus -/

/-- Sequent calculus `LBI` derivability `BIDeriv Γ φ` for bunches `Γ : Bunch (BIFormula α)` and
consequent formulas `φ : BIFormula α`. -/
inductive BIDeriv {α : Type u} : Bunch (BIFormula α) → BIFormula α → Prop where
  /-- Axiom `φ ▷ φ`. -/
  | id (φ : BIFormula α) : BIDeriv (.leaf φ) φ
  /-- Additive weakening in context `C(Δ) ▷ χ ⇒ C(Δ ; Δ') ▷ χ`. -/
  | weak (C : BunchContext (BIFormula α)) (Δ Δ' : Bunch (BIFormula α)) {χ : BIFormula α} :
      BIDeriv (C.fill Δ) χ → BIDeriv (C.fill (.add Δ Δ')) χ
  /-- Additive contraction in context `C(Δ ; Δ) ▷ χ ⇒ C(Δ) ▷ χ`. -/
  | cont (C : BunchContext (BIFormula α)) (Δ : Bunch (BIFormula α)) {χ : BIFormula α} :
      BIDeriv (C.fill (.add Δ Δ)) χ → BIDeriv (C.fill Δ) χ
  /-- Coherent equivalence exchange in context `C(Δ) ▷ χ` with `Δ ≡ Δ' ⇒ C(Δ') ▷ χ`. -/
  | exch (C : BunchContext (BIFormula α)) {Δ Δ' : Bunch (BIFormula α)} {χ : BIFormula α} :
      BIDeriv (C.fill Δ) χ → BunchEquiv Δ Δ' → BIDeriv (C.fill Δ') χ
  /-- Cut rule `Δ ▷ φ` and `C(φ) ▷ χ ⇒ C(Δ) ▷ χ`. -/
  | cut (C : BunchContext (BIFormula α)) (Δ : Bunch (BIFormula α)) {φ χ : BIFormula α} :
      BIDeriv Δ φ → BIDeriv (C.fill (.leaf φ)) χ → BIDeriv (C.fill Δ) χ
  /-- Right additive verum `∅₊ ▷ ⊤`. -/
  | topR : BIDeriv .addUnit .top
  /-- Left additive verum `C(∅₊) ▷ χ ⇒ C(⊤) ▷ χ`. -/
  | topL (C : BunchContext (BIFormula α)) {χ : BIFormula α} :
      BIDeriv (C.fill .addUnit) χ → BIDeriv (C.fill (.leaf .top)) χ
  /-- Right multiplicative verum `∅ₓ ▷ ⊤*`. -/
  | mtopR : BIDeriv .mulUnit .mtop
  /-- Left multiplicative verum `C(∅ₓ) ▷ χ ⇒ C(⊤*) ▷ χ`. -/
  | mtopL (C : BunchContext (BIFormula α)) {χ : BIFormula α} :
      BIDeriv (C.fill .mulUnit) χ → BIDeriv (C.fill (.leaf .mtop)) χ
  /-- Left falsum `C(⊥) ▷ χ`. -/
  | botL (C : BunchContext (BIFormula α)) (χ : BIFormula α) : BIDeriv (C.fill (.leaf .bot)) χ
  /-- Right additive conjunction `Γ ▷ φ` and `Δ ▷ ψ ⇒ Γ ; Δ ▷ φ ∧ ψ`. -/
  | andR {Γ Δ : Bunch (BIFormula α)} {φ ψ : BIFormula α} :
      BIDeriv Γ φ → BIDeriv Δ ψ → BIDeriv (.add Γ Δ) (.and φ ψ)
  /-- Left additive conjunction `C(φ ; ψ) ▷ χ ⇒ C(φ ∧ ψ) ▷ χ`. -/
  | andL (C : BunchContext (BIFormula α)) (φ ψ : BIFormula α) {χ : BIFormula α} :
      BIDeriv (C.fill (.add (.leaf φ) (.leaf ψ))) χ → BIDeriv (C.fill (.leaf (.and φ ψ))) χ
  /-- Right multiplicative conjunction `Γ ▷ φ` and `Δ ▷ ψ ⇒ Γ , Δ ▷ φ * ψ`. -/
  | mandR {Γ Δ : Bunch (BIFormula α)} {φ ψ : BIFormula α} :
      BIDeriv Γ φ → BIDeriv Δ ψ → BIDeriv (.mul Γ Δ) (.mand φ ψ)
  /-- Left multiplicative conjunction `C(φ , ψ) ▷ χ ⇒ C(φ * ψ) ▷ χ`. -/
  | mandL (C : BunchContext (BIFormula α)) (φ ψ : BIFormula α) {χ : BIFormula α} :
      BIDeriv (C.fill (.mul (.leaf φ) (.leaf ψ))) χ → BIDeriv (C.fill (.leaf (.mand φ ψ))) χ
  /-- First right additive disjunction `Γ ▷ φ ⇒ Γ ▷ φ ∨ ψ`. -/
  | orR₁ {Γ : Bunch (BIFormula α)} (φ ψ : BIFormula α) : BIDeriv Γ φ → BIDeriv Γ (.or φ ψ)
  /-- Second right additive disjunction `Γ ▷ ψ ⇒ Γ ▷ φ ∨ ψ`. -/
  | orR₂ {Γ : Bunch (BIFormula α)} (φ ψ : BIFormula α) : BIDeriv Γ ψ → BIDeriv Γ (.or φ ψ)
  /-- Left additive disjunction `C(φ) ▷ χ` and `C(ψ) ▷ χ ⇒ C(φ ∨ ψ) ▷ χ`. -/
  | orL (C : BunchContext (BIFormula α)) (φ ψ : BIFormula α) {χ : BIFormula α} :
      BIDeriv (C.fill (.leaf φ)) χ → BIDeriv (C.fill (.leaf ψ)) χ →
        BIDeriv (C.fill (.leaf (.or φ ψ))) χ
  /-- Right additive implication `Γ ; φ ▷ ψ ⇒ Γ ▷ φ → ψ`. -/
  | impR {Γ : Bunch (BIFormula α)} (φ ψ : BIFormula α) :
      BIDeriv (.add Γ (.leaf φ)) ψ → BIDeriv Γ (.imp φ ψ)
  /-- Left additive implication `Δ ▷ φ` and `C(ψ) ▷ χ ⇒ C(Δ ; (φ → ψ)) ▷ χ`. -/
  | impL (C : BunchContext (BIFormula α)) {Δ : Bunch (BIFormula α)} (φ ψ : BIFormula α)
      {χ : BIFormula α} :
      BIDeriv Δ φ → BIDeriv (C.fill (.leaf ψ)) χ →
        BIDeriv (C.fill (.add Δ (.leaf (.imp φ ψ)))) χ
  /-- Right multiplicative implication `Γ , φ ▷ ψ ⇒ Γ ▷ φ -* ψ`. -/
  | wandR {Γ : Bunch (BIFormula α)} (φ ψ : BIFormula α) :
      BIDeriv (.mul Γ (.leaf φ)) ψ → BIDeriv Γ (.wand φ ψ)
  /-- Left multiplicative implication `Δ ▷ φ` and `C(ψ) ▷ χ ⇒ C(Δ , (φ -* ψ)) ▷ χ`. -/
  | wandL (C : BunchContext (BIFormula α)) {Δ : Bunch (BIFormula α)} (φ ψ : BIFormula α)
      {χ : BIFormula α} :
      BIDeriv Δ φ → BIDeriv (C.fill (.leaf ψ)) χ →
        BIDeriv (C.fill (.mul Δ (.leaf (.wand φ ψ)))) χ

namespace BIDeriv
section Basic
variable {α : Type u} {β : Type v}

/-- Transport of `BIDeriv` along top-level coherent equivalence `Γ ≡ Γ'`. -/
theorem of_equiv {Γ Γ' : Bunch (BIFormula α)} {χ : BIFormula α}
    (heq : Γ ≡ Γ') (h : BIDeriv Γ χ) : BIDeriv Γ' χ := exch .hole h heq
/-- Left `BunchEquiv` congruence for `BIDeriv`. -/
theorem congr_left {Γ Γ' : Bunch (BIFormula α)} (χ : BIFormula α) (heq : Γ ≡ Γ') :
    BIDeriv Γ χ ↔ BIDeriv Γ' χ := ⟨of_equiv heq, of_equiv heq.symm⟩
/-- Antitonicity of `BIDeriv` in the antecedent with respect to bunch extension `Γ ⪰ Γ'`. -/
theorem of_bunchExt {Γ Γ' : Bunch (BIFormula α)} {χ : BIFormula α}
    (hext : Γ ⪰ Γ') (h : BIDeriv Γ' χ) : BIDeriv Γ χ := by
  induction hext with
  | weakening C Δ Δ' h₁ h₂ => exact of_equiv h₁.symm (weak C Δ Δ' (of_equiv h₂ h))
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ h)

/-- Functorial renaming `BIDeriv.map f` along `f : α → β`. -/
theorem map (f : α → β) {Γ : Bunch (BIFormula α)} {χ : BIFormula α}
    (h : BIDeriv Γ χ) : BIDeriv (Γ.map (BIFormula.map f)) (χ.map f) := by
  induction h with
  | id φ => exact BIDeriv.id (φ.map f)
  | weak C Δ Δ' _ ih =>
    rw [← BunchContext.map_fill, Bunch.map_add]; rw [← BunchContext.map_fill] at ih
    exact BIDeriv.weak (BunchContext.map (BIFormula.map f) C)
      (Bunch.map (BIFormula.map f) Δ) (Bunch.map (BIFormula.map f) Δ') ih
  | cont C Δ _ ih =>
    rw [← BunchContext.map_fill]; rw [← BunchContext.map_fill, Bunch.map_add] at ih
    exact BIDeriv.cont (BunchContext.map (BIFormula.map f) C) (Bunch.map (BIFormula.map f) Δ) ih
  | exch C _ heq ih =>
    rw [← BunchContext.map_fill]; rw [← BunchContext.map_fill] at ih
    exact BIDeriv.exch (BunchContext.map (BIFormula.map f) C) ih (BunchEquiv.map heq)
  | cut C Δ _ _ ih₁ ih₂ =>
    rw [← BunchContext.map_fill]; rw [← BunchContext.map_fill, Bunch.map_leaf] at ih₂
    exact BIDeriv.cut (BunchContext.map (BIFormula.map f) C) (Bunch.map (BIFormula.map f) Δ) ih₁ ih₂
  | topR => exact BIDeriv.topR
  | topL C _ ih =>
    rw [← BunchContext.map_fill, Bunch.map_leaf, BIFormula.map_top]
    rw [← BunchContext.map_fill, Bunch.map_addUnit] at ih
    exact BIDeriv.topL (BunchContext.map (BIFormula.map f) C) ih
  | mtopR => exact BIDeriv.mtopR
  | mtopL C _ ih =>
    rw [← BunchContext.map_fill, Bunch.map_leaf, BIFormula.map_mtop]
    rw [← BunchContext.map_fill, Bunch.map_mulUnit] at ih
    exact BIDeriv.mtopL (BunchContext.map (BIFormula.map f) C) ih
  | botL C χ =>
    rw [← BunchContext.map_fill, Bunch.map_leaf, BIFormula.map_bot]
    exact BIDeriv.botL (BunchContext.map (BIFormula.map f) C) (χ.map f)
  | andR _ _ ih₁ ih₂ => exact BIDeriv.andR ih₁ ih₂
  | andL C φ ψ _ ih =>
    rw [← BunchContext.map_fill, Bunch.map_leaf, BIFormula.map_and]
    rw [← BunchContext.map_fill, Bunch.map_add, Bunch.map_leaf, Bunch.map_leaf] at ih
    exact BIDeriv.andL (BunchContext.map (BIFormula.map f) C) (φ.map f) (ψ.map f) ih
  | mandR _ _ ih₁ ih₂ => exact BIDeriv.mandR ih₁ ih₂
  | mandL C φ ψ _ ih =>
    rw [← BunchContext.map_fill, Bunch.map_leaf, BIFormula.map_mand]
    rw [← BunchContext.map_fill, Bunch.map_mul, Bunch.map_leaf, Bunch.map_leaf] at ih
    exact BIDeriv.mandL (BunchContext.map (BIFormula.map f) C) (φ.map f) (ψ.map f) ih
  | orR₁ φ ψ _ ih => exact BIDeriv.orR₁ (φ.map f) (ψ.map f) ih
  | orR₂ φ ψ _ ih => exact BIDeriv.orR₂ (φ.map f) (ψ.map f) ih
  | orL C φ ψ _ _ ih₁ ih₂ =>
    rw [← BunchContext.map_fill, Bunch.map_leaf, BIFormula.map_or]
    rw [← BunchContext.map_fill, Bunch.map_leaf] at ih₁ ih₂
    exact BIDeriv.orL (BunchContext.map (BIFormula.map f) C) (φ.map f) (ψ.map f) ih₁ ih₂
  | impR φ ψ _ ih =>
    rw [Bunch.map_add, Bunch.map_leaf] at ih; exact BIDeriv.impR (φ.map f) (ψ.map f) ih
  | impL C φ ψ _ _ ih₁ ih₂ =>
    rw [← BunchContext.map_fill, Bunch.map_add, Bunch.map_leaf, BIFormula.map_imp]
    rw [← BunchContext.map_fill, Bunch.map_leaf] at ih₂
    exact BIDeriv.impL (BunchContext.map (BIFormula.map f) C) (φ.map f) (ψ.map f) ih₁ ih₂
  | wandR φ ψ _ ih =>
    rw [Bunch.map_mul, Bunch.map_leaf] at ih; exact BIDeriv.wandR (φ.map f) (ψ.map f) ih
  | wandL C φ ψ _ _ ih₁ ih₂ =>
    rw [← BunchContext.map_fill, Bunch.map_mul, Bunch.map_leaf, BIFormula.map_wand]
    rw [← BunchContext.map_fill, Bunch.map_leaf] at ih₂
    exact BIDeriv.wandL (BunchContext.map (BIFormula.map f) C) (φ.map f) (ψ.map f) ih₁ ih₂

end Basic
end BIDeriv

/-! ### Atomic Rules, Bases, and Base Derivability -/

/-- Sequent-style atomic inference rule `P ▷ p` with premises `P₁ ▷ p₁, ..., Pₙ ▷ pₙ`. -/
@[ext] structure BunchAtomicRule (α : Type u) where
  /-- Antecedent bunch of the conclusion sequent. -/
  ant : Bunch α
  /-- Consequent atom of the conclusion sequent. -/
  concl : α
  /-- List of atomic sequent premises. -/
  premises : List (Bunch α × α)
  deriving DecidableEq

namespace BunchAtomicRule
section Basic
variable {α : Type u}

/-- Zero-premise atomic rule `P ▷ p`. -/
@[expose] def axiomRule (P : Bunch α) (p : α) : BunchAtomicRule α := ⟨P, p, []⟩
/-- Multi-premise atomic inference rule `P ▷ p` from `premises`. -/
@[expose] def rule (P : Bunch α) (p : α) (premises : List (Bunch α × α)) : BunchAtomicRule α :=
  ⟨P, p, premises⟩

@[simp, grind =] theorem axiomRule_ant (P : Bunch α) (p : α) : (axiomRule P p).ant = P := rfl
@[simp, grind =] theorem axiomRule_concl (P : Bunch α) (p : α) : (axiomRule P p).concl = p := rfl
@[simp, grind =] theorem axiomRule_premises (P : Bunch α) (p : α) :
    (axiomRule P p).premises = [] := rfl
@[simp, grind =] theorem rule_ant (P : Bunch α) (p : α) (premises : List (Bunch α × α)) :
    (rule P p premises).ant = P := rfl
@[simp, grind =] theorem rule_concl (P : Bunch α) (p : α) (premises : List (Bunch α × α)) :
    (rule P p premises).concl = p := rfl
@[simp, grind =] theorem rule_premises (P : Bunch α) (p : α) (premises : List (Bunch α × α)) :
    (rule P p premises).premises = premises := rfl
@[simp] theorem rule_nil (P : Bunch α) (p : α) : rule P p [] = axiomRule P p := rfl

end Basic
end BunchAtomicRule

/-- An atomic base over `α : Type u` is a set of atomic sequent rules. -/
abbrev BunchAtomicBase (α : Type u) := Set (BunchAtomicRule α)

/-- Sequent-calculus derivability `BunchBaseDerives B P p` (`P ⊢_B p`) in an atomic base `B`. -/
inductive BunchBaseDerives {α : Type u} (B : BunchAtomicBase α) : Bunch α → α → Prop where
  /-- Tautology `p ⊢_B p`. -/
  | taut (p : α) : BunchBaseDerives B (.leaf p) p
  /-- Application of a zero-premise rule `P ▷ p ∈ B`. -/
  | initial {P : Bunch α} {p : α} (h : BunchAtomicRule.axiomRule P p ∈ B) :
      BunchBaseDerives B P p
  /-- Application of an atomic rule `P ▷ p` with premises in `B`. -/
  | rule {P : Bunch α} {p : α} {premises : List (Bunch α × α)}
      (h : BunchAtomicRule.rule P p premises ∈ B)
      (hpre : ∀ pr ∈ premises, BunchBaseDerives B pr.1 pr.2) :
      BunchBaseDerives B P p
  /-- Additive weakening in atomic context `C(Q) ⊢_B p ⇒ C(Q ; Q') ⊢_B p`. -/
  | weak (C : BunchContext α) (Q Q' : Bunch α) {p : α} :
      BunchBaseDerives B (C.fill Q) p → BunchBaseDerives B (C.fill (.add Q Q')) p
  /-- Additive contraction in atomic context `C(Q ; Q) ⊢_B p ⇒ C(Q) ⊢_B p`. -/
  | cont (C : BunchContext α) (Q : Bunch α) {p : α} :
      BunchBaseDerives B (C.fill (.add Q Q)) p → BunchBaseDerives B (C.fill Q) p
  /-- Coherent equivalence exchange in atomic context `C(Q) ⊢_B p` with `Q ≡ Q' ⇒ C(Q') ⊢_B p`. -/
  | exch (C : BunchContext α) {Q Q' : Bunch α} {p : α} :
      BunchBaseDerives B (C.fill Q) p → BunchEquiv Q Q' → BunchBaseDerives B (C.fill Q') p
  /-- Atomic cut `T ⊢_B q` and `C(q) ⊢_B p ⇒ C(T) ⊢_B p`. -/
  | cut (C : BunchContext α) (T : Bunch α) {q p : α} :
      BunchBaseDerives B T q → BunchBaseDerives B (C.fill (.leaf q)) p →
        BunchBaseDerives B (C.fill T) p

namespace BunchBaseDerives
section Basic
variable {α : Type u}

/-- Monotonicity of base derivability along base inclusion `B₁ ⊆ B₂`. -/
theorem mono_base {B₁ B₂ : BunchAtomicBase α} (hsub : B₁ ⊆ B₂)
    {P : Bunch α} {p : α} (h : BunchBaseDerives B₁ P p) : BunchBaseDerives B₂ P p := by
  induction h with
  | taut p => exact taut p
  | initial h => exact initial (hsub h)
  | rule h _ ih => exact rule (hsub h) (fun pr hpr ↦ ih pr hpr)
  | weak C Q Q' _ ih => exact weak C Q Q' ih
  | cont C Q _ ih => exact cont C Q ih
  | exch C _ heq ih => exact exch C ih heq
  | cut C T _ _ ih₁ ih₂ => exact cut C T ih₁ ih₂

/-- Transport of base derivability along top-level coherent equivalence `P ≡ Q`. -/
theorem of_equiv {B : BunchAtomicBase α} {P Q : Bunch α} {p : α}
    (heq : P ≡ Q) (h : BunchBaseDerives B P p) : BunchBaseDerives B Q p := exch .hole h heq
/-- Left `BunchEquiv` congruence for `BunchBaseDerives`. -/
theorem congr_left {B : BunchAtomicBase α} {P Q : Bunch α} (p : α) (heq : P ≡ Q) :
    BunchBaseDerives B P p ↔ BunchBaseDerives B Q p := ⟨of_equiv heq, of_equiv heq.symm⟩
/-- Antitonicity of base derivability in the antecedent with respect to bunch extension `P ⪰ Q`. -/
theorem of_bunchExt {B : BunchAtomicBase α} {P Q : Bunch α} {p : α}
    (hext : P ⪰ Q) (h : BunchBaseDerives B Q p) : BunchBaseDerives B P p := by
  induction hext with
  | weakening C Δ Δ' h₁ h₂ => exact of_equiv h₁.symm (weak C Δ Δ' (of_equiv h₂ h))
  | trans _ _ ih₁ ih₂ => exact ih₁ (ih₂ h)

end Basic
end BunchBaseDerives

/-! ### Base-Extension Semantics -/

/-- Support judgment `φ.BaseSupports B S` (`S ⊩_B φ`) for BI formulas `φ : BIFormula α` relative to
atomic base `B : BunchAtomicBase α` and atomic resource bunch `S : Bunch α`. -/
@[expose] def BIFormula.BaseSupports {α : Type u} (B : BunchAtomicBase α) :
    Bunch α → BIFormula α → Prop
  | S, .var p => BunchBaseDerives B S p
  | S, .and φ ψ =>
      ∀ X : BunchAtomicBase α, B ⊆ X → ∀ U : BunchContext α, ∀ p : α,
        (∀ Y : BunchAtomicBase α, X ⊆ Y → ∀ V : Bunch α,
          (∃ Q₁ Q₂, BunchExt V Q₁ ∧ BunchExt V Q₂ ∧
            φ.BaseSupports Y Q₁ ∧ ψ.BaseSupports Y Q₂) →
          BunchBaseDerives Y (U.fill V) p) →
        BunchBaseDerives X (U.fill S) p
  | S, .mand φ ψ =>
      ∀ X : BunchAtomicBase α, B ⊆ X → ∀ U : BunchContext α, ∀ p : α,
        (∀ Y : BunchAtomicBase α, X ⊆ Y → ∀ V : Bunch α,
          (∃ Q₁ Q₂, BunchExt V (.mul Q₁ Q₂) ∧
            φ.BaseSupports Y Q₁ ∧ ψ.BaseSupports Y Q₂) →
          BunchBaseDerives Y (U.fill V) p) →
        BunchBaseDerives X (U.fill S) p
  | S, .or φ ψ =>
      ∀ X : BunchAtomicBase α, B ⊆ X → ∀ U : BunchContext α, ∀ p : α,
        (∀ Y : BunchAtomicBase α, X ⊆ Y → ∀ V : Bunch α,
          φ.BaseSupports Y V → BunchBaseDerives Y (U.fill V) p) →
        (∀ Y : BunchAtomicBase α, X ⊆ Y → ∀ V : Bunch α,
          ψ.BaseSupports Y V → BunchBaseDerives Y (U.fill V) p) →
        BunchBaseDerives X (U.fill S) p
  | S, .imp φ ψ =>
      ∀ X : BunchAtomicBase α, B ⊆ X → ∀ U : Bunch α,
        φ.BaseSupports X U → ψ.BaseSupports X (.add S U)
  | S, .wand φ ψ =>
      ∀ X : BunchAtomicBase α, B ⊆ X → ∀ U : Bunch α,
        φ.BaseSupports X U → ψ.BaseSupports X (.mul S U)
  | S, .bot => ∀ U : BunchContext α, ∀ p : α, BunchBaseDerives B (U.fill S) p
  | S, .top =>
      ∀ X : BunchAtomicBase α, B ⊆ X → ∀ U : BunchContext α, ∀ p : α,
        BunchBaseDerives X (U.fill .addUnit) p → BunchBaseDerives X (U.fill S) p
  | S, .mtop =>
      ∀ X : BunchAtomicBase α, B ⊆ X → ∀ U : BunchContext α, ∀ p : α,
        BunchBaseDerives X (U.fill .mulUnit) p → BunchBaseDerives X (U.fill S) p

namespace BIFormula
section BaseSupportsAPI
variable {α : Type u}

@[simp, grind =] theorem baseSupports_var (B : BunchAtomicBase α) (S : Bunch α) (p : α) :
    (var p).BaseSupports B S ↔ BunchBaseDerives B S p := Iff.rfl
@[simp, grind =] theorem baseSupports_and (B : BunchAtomicBase α) (S : Bunch α)
    (φ ψ : BIFormula α) :
    (and φ ψ).BaseSupports B S ↔ ∀ X, B ⊆ X → ∀ U : BunchContext α, ∀ p,
      (∀ Y, X ⊆ Y → ∀ V, (∃ Q₁ Q₂, BunchExt V Q₁ ∧ BunchExt V Q₂ ∧
        φ.BaseSupports Y Q₁ ∧ ψ.BaseSupports Y Q₂) → BunchBaseDerives Y (U.fill V) p) →
      BunchBaseDerives X (U.fill S) p := Iff.rfl
@[simp, grind =] theorem baseSupports_mand (B : BunchAtomicBase α) (S : Bunch α)
    (φ ψ : BIFormula α) :
    (mand φ ψ).BaseSupports B S ↔ ∀ X, B ⊆ X → ∀ U : BunchContext α, ∀ p,
      (∀ Y, X ⊆ Y → ∀ V, (∃ Q₁ Q₂, BunchExt V (.mul Q₁ Q₂) ∧
        φ.BaseSupports Y Q₁ ∧ ψ.BaseSupports Y Q₂) → BunchBaseDerives Y (U.fill V) p) →
      BunchBaseDerives X (U.fill S) p := Iff.rfl
@[simp, grind =] theorem baseSupports_or (B : BunchAtomicBase α) (S : Bunch α)
    (φ ψ : BIFormula α) :
    (or φ ψ).BaseSupports B S ↔ ∀ X, B ⊆ X → ∀ U : BunchContext α, ∀ p,
      (∀ Y, X ⊆ Y → ∀ V, φ.BaseSupports Y V → BunchBaseDerives Y (U.fill V) p) →
      (∀ Y, X ⊆ Y → ∀ V, ψ.BaseSupports Y V → BunchBaseDerives Y (U.fill V) p) →
      BunchBaseDerives X (U.fill S) p := Iff.rfl
@[simp, grind =] theorem baseSupports_imp (B : BunchAtomicBase α) (S : Bunch α)
    (φ ψ : BIFormula α) :
    (imp φ ψ).BaseSupports B S ↔
      ∀ X, B ⊆ X → ∀ U, φ.BaseSupports X U → ψ.BaseSupports X (.add S U) := Iff.rfl
@[simp, grind =] theorem baseSupports_wand (B : BunchAtomicBase α) (S : Bunch α)
    (φ ψ : BIFormula α) :
    (wand φ ψ).BaseSupports B S ↔
      ∀ X, B ⊆ X → ∀ U, φ.BaseSupports X U → ψ.BaseSupports X (.mul S U) := Iff.rfl
@[simp, grind =] theorem baseSupports_bot (B : BunchAtomicBase α) (S : Bunch α) :
    (bot : BIFormula α).BaseSupports B S ↔
      ∀ U : BunchContext α, ∀ p, BunchBaseDerives B (U.fill S) p := Iff.rfl
@[simp, grind =] theorem baseSupports_top (B : BunchAtomicBase α) (S : Bunch α) :
    (top : BIFormula α).BaseSupports B S ↔ ∀ X, B ⊆ X → ∀ U : BunchContext α, ∀ p,
      BunchBaseDerives X (U.fill .addUnit) p → BunchBaseDerives X (U.fill S) p := Iff.rfl
@[simp, grind =] theorem baseSupports_mtop (B : BunchAtomicBase α) (S : Bunch α) :
    (mtop : BIFormula α).BaseSupports B S ↔ ∀ X, B ⊆ X → ∀ U : BunchContext α, ∀ p,
      BunchBaseDerives X (U.fill .mulUnit) p → BunchBaseDerives X (U.fill S) p := Iff.rfl

end BaseSupportsAPI
end BIFormula

namespace Bunch

/-- Support judgment `Γ.BaseSupports B S` (`S ⊩_B Γ`) for formula bunches
`Γ : Bunch (BIFormula α)` relative to atomic base `B` and atomic resource bunch `S`. -/
@[expose] def BaseSupports {α : Type u} (B : BunchAtomicBase α) :
    Bunch (BIFormula α) → Bunch α → Prop
  | .leaf φ, S => φ.BaseSupports B S
  | .addUnit, _ => True
  | .mulUnit, S => BunchExt S .mulUnit
  | .add Γ Δ, S =>
      ∃ Q₁ Q₂, BunchExt S Q₁ ∧ BunchExt S Q₂ ∧ Γ.BaseSupports B Q₁ ∧ Δ.BaseSupports B Q₂
  | .mul Γ Δ, S =>
      ∃ Q₁ Q₂, BunchExt S (.mul Q₁ Q₂) ∧ Γ.BaseSupports B Q₁ ∧ Δ.BaseSupports B Q₂

section BaseSupportsAPI
variable {α : Type u}

@[simp, grind =] theorem baseSupports_leaf (B : BunchAtomicBase α) (S : Bunch α)
    (φ : BIFormula α) : (leaf φ).BaseSupports B S ↔ φ.BaseSupports B S := Iff.rfl
@[simp, grind =] theorem baseSupports_addUnit (B : BunchAtomicBase α) (S : Bunch α) :
    (addUnit : Bunch (BIFormula α)).BaseSupports B S ↔ True := Iff.rfl
@[simp, grind =] theorem baseSupports_mulUnit (B : BunchAtomicBase α) (S : Bunch α) :
    (mulUnit : Bunch (BIFormula α)).BaseSupports B S ↔ BunchExt S .mulUnit := Iff.rfl
@[simp, grind =] theorem baseSupports_add (B : BunchAtomicBase α) (S : Bunch α)
    (Γ Δ : Bunch (BIFormula α)) :
    (add Γ Δ).BaseSupports B S ↔
      ∃ Q₁ Q₂, BunchExt S Q₁ ∧ BunchExt S Q₂ ∧ Γ.BaseSupports B Q₁ ∧ Δ.BaseSupports B Q₂ := Iff.rfl
@[simp, grind =] theorem baseSupports_mul (B : BunchAtomicBase α) (S : Bunch α)
    (Γ Δ : Bunch (BIFormula α)) :
    (mul Γ Δ).BaseSupports B S ↔
      ∃ Q₁ Q₂, BunchExt S (.mul Q₁ Q₂) ∧ Γ.BaseSupports B Q₁ ∧ Δ.BaseSupports B Q₂ := Iff.rfl

/-- Contextual base entailment `Γ ⊩_B^{R(·)} ψ`: for every extension `X ⊇ B` and atomic bunch `U`
supporting `Γ` in `X`, `R.fill U` supports `ψ` in `X`. -/
@[expose] def BaseEntailsIn (B : BunchAtomicBase α) (R : BunchContext α)
    (Γ : Bunch (BIFormula α)) (ψ : BIFormula α) : Prop :=
  ∀ X : BunchAtomicBase α, B ⊆ X → ∀ U : Bunch α,
    Γ.BaseSupports X U → ψ.BaseSupports X (R.fill U)

/-- Definitional unfolding of `Bunch.BaseEntailsIn`. -/
theorem baseEntailsIn_def (B : BunchAtomicBase α) (R : BunchContext α)
    (Γ : Bunch (BIFormula α)) (ψ : BIFormula α) :
    Γ.BaseEntailsIn B R ψ =
      ∀ X : BunchAtomicBase α, B ⊆ X → ∀ U : Bunch α,
        Γ.BaseSupports X U → ψ.BaseSupports X (R.fill U) := rfl

/-- Semantic entailment `Γ ⊩ ψ` in Base-extension Semantics: `Γ.BaseEntailsIn B .hole ψ` holds
for every atomic base `B : BunchAtomicBase α`. -/
@[expose] def BaseEntails (Γ : Bunch (BIFormula α)) (ψ : BIFormula α) : Prop :=
  ∀ B : BunchAtomicBase α, Γ.BaseEntailsIn B .hole ψ

/-- Characterization of `Bunch.BaseEntails` across all atomic bases and resource bunches. -/
theorem baseEntails_iff (Γ : Bunch (BIFormula α)) (ψ : BIFormula α) :
    Γ.BaseEntails ψ ↔
      ∀ B : BunchAtomicBase α, ∀ U : Bunch α, Γ.BaseSupports B U → ψ.BaseSupports B U :=
  ⟨fun h B U hU ↦ h B B Set.Subset.rfl U hU, fun h _ X _ U hU ↦ h X U hU⟩

end BaseSupportsAPI
end Bunch

/-! ### Monotonicity, Equivalence, and Refinement Preservation -/

namespace BIFormula
section Monotonicity
variable {α : Type u}

/-- Persistence of formula support along base extension `B₁ ⊆ B₂`. -/
theorem BaseSupports.mono_base {B₁ B₂ : BunchAtomicBase α} (hsub : B₁ ⊆ B₂)
    {S : Bunch α} {φ : BIFormula α} (h : φ.BaseSupports B₁ S) : φ.BaseSupports B₂ S := by
  cases φ with
  | var => exact BunchBaseDerives.mono_base hsub h
  | bot => exact fun U p ↦ BunchBaseDerives.mono_base hsub (h U p)
  | and _ _ | mand _ _ | or _ _ | imp _ _ | wand _ _ | top | mtop =>
    exact fun X hX ↦ h X (hsub.trans hX)

/-- Persistence of formula support along bunch extension `S' ⪰ S`. -/
theorem BaseSupports.of_bunchExt {B : BunchAtomicBase α} {S' S : Bunch α}
    (hext : S' ⪰ S) {φ : BIFormula α} (h : φ.BaseSupports B S) : φ.BaseSupports B S' := by
  induction φ generalizing B S' S with
  | var => exact BunchBaseDerives.of_bunchExt hext h
  | imp _ _ _ ihψ =>
    exact fun X hX U hU ↦ ihψ (BunchExt.add_mono hext (BunchExt.refl U)) (h X hX U hU)
  | wand _ _ _ ihψ =>
    exact fun X hX U hU ↦ ihψ (BunchExt.mul_mono hext (BunchExt.refl U)) (h X hX U hU)
  | bot => exact fun U p ↦ BunchBaseDerives.of_bunchExt (BunchExt.context_mono hext) (h U p)
  | or _ _ =>
    exact fun X hX U p h₁ h₂ ↦
      BunchBaseDerives.of_bunchExt (BunchExt.context_mono hext) (h X hX U p h₁ h₂)
  | and _ _ | mand _ _ | top | mtop =>
    exact fun X hX U p h₁ ↦
      BunchBaseDerives.of_bunchExt (BunchExt.context_mono hext) (h X hX U p h₁)

/-- Invariance of formula support under coherent equivalence `S ≡ S'`. -/
theorem BaseSupports.of_equiv {B : BunchAtomicBase α} {S S' : Bunch α}
    (heq : S ≡ S') {φ : BIFormula α} (h : φ.BaseSupports B S) : φ.BaseSupports B S' :=
  BaseSupports.of_bunchExt (BunchExt.of_equiv heq.symm) h

/-- Coherent equivalence congruence for `BIFormula.BaseSupports`. -/
theorem BaseSupports.congr_bunch {B : BunchAtomicBase α} {S S' : Bunch α}
    (heq : S ≡ S') (φ : BIFormula α) : φ.BaseSupports B S ↔ φ.BaseSupports B S' :=
  ⟨BaseSupports.of_equiv heq, BaseSupports.of_equiv heq.symm⟩

end Monotonicity
end BIFormula

namespace Bunch
section Monotonicity
variable {α : Type u}

/-- Persistence of bunch support along base extension `B₁ ⊆ B₂`. -/
theorem BaseSupports.mono_base {B₁ B₂ : BunchAtomicBase α} (hsub : B₁ ⊆ B₂)
    {S : Bunch α} {Γ : Bunch (BIFormula α)} (h : Γ.BaseSupports B₁ S) :
    Γ.BaseSupports B₂ S := by
  induction Γ generalizing S with
  | leaf => exact BIFormula.BaseSupports.mono_base hsub h
  | addUnit => trivial
  | mulUnit => exact h
  | add _ _ ihΓ ihΔ =>
    rcases h with ⟨Q₁, Q₂, h₁, h₂, hΓ, hΔ⟩; exact ⟨Q₁, Q₂, h₁, h₂, ihΓ hΓ, ihΔ hΔ⟩
  | mul _ _ ihΓ ihΔ =>
    rcases h with ⟨Q₁, Q₂, h₁, hΓ, hΔ⟩; exact ⟨Q₁, Q₂, h₁, ihΓ hΓ, ihΔ hΔ⟩

/-- Persistence of bunch support along bunch extension `S' ⪰ S`. -/
theorem BaseSupports.of_bunchExt {B : BunchAtomicBase α} {S' S : Bunch α}
    (hext : S' ⪰ S) {Γ : Bunch (BIFormula α)} (h : Γ.BaseSupports B S) :
    Γ.BaseSupports B S' := by
  cases Γ with
  | leaf => exact BIFormula.BaseSupports.of_bunchExt hext h
  | addUnit => trivial
  | mulUnit => exact hext.trans h
  | add _ _ =>
    rcases h with ⟨Q₁, Q₂, h₁, h₂, hΓ, hΔ⟩
    exact ⟨Q₁, Q₂, hext.trans h₁, hext.trans h₂, hΓ, hΔ⟩
  | mul _ _ =>
    rcases h with ⟨Q₁, Q₂, h₁, hΓ, hΔ⟩
    exact ⟨Q₁, Q₂, hext.trans h₁, hΓ, hΔ⟩

/-- Invariance of bunch support under coherent equivalence `S ≡ S'`. -/
theorem BaseSupports.of_equiv {B : BunchAtomicBase α} {S S' : Bunch α}
    (heq : S ≡ S') {Γ : Bunch (BIFormula α)} (h : Γ.BaseSupports B S) :
    Γ.BaseSupports B S' :=
  BaseSupports.of_bunchExt (BunchExt.of_equiv heq.symm) h

/-- Coherent equivalence congruence for `Bunch.BaseSupports`. -/
theorem BaseSupports.congr_bunch {B : BunchAtomicBase α} {S S' : Bunch α}
    (heq : S ≡ S') (Γ : Bunch (BIFormula α)) :
    Γ.BaseSupports B S ↔ Γ.BaseSupports B S' :=
  ⟨BaseSupports.of_equiv heq, BaseSupports.of_equiv heq.symm⟩

end Monotonicity
end Bunch

namespace BIFormula
section Refinement
variable {α : Type u}

private lemma derives_union_of_subset {B₁ B₂ X : BunchAtomicBase α}
    (hder : ∀ Z : BunchAtomicBase α, ∀ P p,
      BunchBaseDerives (B₁ ∪ Z) P p → BunchBaseDerives (B₂ ∪ Z) P p)
    (hX : B₂ ⊆ X) {P : Bunch α} {p : α} (h : BunchBaseDerives (B₁ ∪ X) P p) :
    BunchBaseDerives X P p := by
  have hBX : B₂ ∪ X = X := Set.union_eq_self_of_subset_left hX
  simpa only [hBX] using hder X P p h

/-- Preservation of formula support under extension-closed derivability refinement: if every
extension `B₁ ∪ X` has its atomic derivations simulated in `B₂ ∪ X`, then `φ.BaseSupports B₁ S`
implies `φ.BaseSupports B₂ S`. -/
theorem BaseSupports.of_derives_le {B₁ B₂ : BunchAtomicBase α}
    (hder : ∀ X : BunchAtomicBase α, ∀ P p,
      BunchBaseDerives (B₁ ∪ X) P p → BunchBaseDerives (B₂ ∪ X) P p)
    {S : Bunch α} {φ : BIFormula α} (h : φ.BaseSupports B₁ S) : φ.BaseSupports B₂ S := by
  induction φ generalizing B₁ B₂ S with
  | var p =>
    simpa only [baseSupports_var, Set.union_empty] using hder ∅ S p (by simpa using h)
  | bot =>
    intro U p; simpa only [Set.union_empty] using hder ∅ (U.fill S) p (by simpa using h U p)
  | top | mtop =>
    intro X hX U p hunit
    exact derives_union_of_subset hder hX
      (h (B₁ ∪ X) Set.subset_union_left U p
        (BunchBaseDerives.mono_base Set.subset_union_right hunit))
  | and _ _ | mand _ _ =>
    intro X hX U p hprem
    exact derives_union_of_subset hder hX
      (h (B₁ ∪ X) Set.subset_union_left U p
        (fun Y hY V hV ↦ hprem Y (Set.subset_union_right.trans hY) V hV))
  | or _ _ =>
    intro X hX U p hprem₁ hprem₂
    exact derives_union_of_subset hder hX
      (h (B₁ ∪ X) Set.subset_union_left U p
        (fun Y hY V hV ↦ hprem₁ Y (Set.subset_union_right.trans hY) V hV)
        (fun Y hY V hV ↦ hprem₂ Y (Set.subset_union_right.trans hY) V hV))
  | imp _ _ _ ihψ | wand _ _ _ ihψ =>
    intro X hX U hU
    refine ihψ (fun Y P p hPY ↦ ?_)
      (h (B₁ ∪ X) Set.subset_union_left U (BaseSupports.mono_base Set.subset_union_right hU))
    rw [Set.union_assoc] at hPY
    have hBX : B₂ ∪ (X ∪ Y) = X ∪ Y :=
      Set.union_eq_self_of_subset_left (hX.trans Set.subset_union_left)
    simpa only [hBX] using hder (X ∪ Y) P p hPY

private lemma derives_union_of_axiom_base {B₁ B₂ : BunchAtomicBase α}
    (hax : ∀ r ∈ B₁, r.premises = [])
    (hder : ∀ P p, BunchBaseDerives B₁ P p → BunchBaseDerives B₂ P p)
    (X : BunchAtomicBase α) {P : Bunch α} {p : α}
    (h : BunchBaseDerives (B₁ ∪ X) P p) : BunchBaseDerives (B₂ ∪ X) P p := by
  induction h with
  | taut p => exact BunchBaseDerives.taut p
  | initial h =>
    rcases h with h₁ | hX
    · exact BunchBaseDerives.mono_base Set.subset_union_left
        (hder _ _ (BunchBaseDerives.initial h₁))
    · exact BunchBaseDerives.initial (Or.inr hX)
  | @rule P p premises h _ ih =>
    rcases h with h₁ | hX
    · have hnil : premises = [] := hax ⟨P, p, premises⟩ h₁
      subst hnil
      exact BunchBaseDerives.mono_base Set.subset_union_left
        (hder _ _ (BunchBaseDerives.initial h₁))
    · exact BunchBaseDerives.rule (Or.inr hX) ih
  | weak C Q Q' _ ih => exact BunchBaseDerives.weak C Q Q' ih
  | cont C Q _ ih => exact BunchBaseDerives.cont C Q ih
  | exch C _ heq ih => exact BunchBaseDerives.exch C ih heq
  | cut C T _ _ ih₁ ih₂ => exact BunchBaseDerives.cut C T ih₁ ih₂

/-- Specialization of derivability-order refinement preservation to axiom-only bases `B₁`: if
every rule in `B₁` has empty premises and
`∀ P p, BunchBaseDerives B₁ P p → BunchBaseDerives B₂ P p`, then
`φ.BaseSupports B₁ S → φ.BaseSupports B₂ S`. -/
theorem BaseSupports.of_axiom_derives_le {B₁ B₂ : BunchAtomicBase α}
    (hax : ∀ r ∈ B₁, r.premises = [])
    (hder : ∀ P p, BunchBaseDerives B₁ P p → BunchBaseDerives B₂ P p)
    {S : Bunch α} {φ : BIFormula α} (h : φ.BaseSupports B₁ S) : φ.BaseSupports B₂ S :=
  BaseSupports.of_derives_le (derives_union_of_axiom_base hax hder) h

end Refinement
end BIFormula

namespace Bunch
section Refinement
variable {α : Type u}

/-- Preservation of bunch support under extension-closed derivability refinement. -/
theorem BaseSupports.of_derives_le {B₁ B₂ : BunchAtomicBase α}
    (hder : ∀ X : BunchAtomicBase α, ∀ P p,
      BunchBaseDerives (B₁ ∪ X) P p → BunchBaseDerives (B₂ ∪ X) P p)
    {S : Bunch α} {Γ : Bunch (BIFormula α)} (h : Γ.BaseSupports B₁ S) :
    Γ.BaseSupports B₂ S := by
  induction Γ generalizing S with
  | leaf => exact BIFormula.BaseSupports.of_derives_le hder h
  | addUnit => trivial
  | mulUnit => exact h
  | add _ _ ihΓ ihΔ =>
    rcases h with ⟨Q₁, Q₂, h₁, h₂, hΓ, hΔ⟩; exact ⟨Q₁, Q₂, h₁, h₂, ihΓ hΓ, ihΔ hΔ⟩
  | mul _ _ ihΓ ihΔ =>
    rcases h with ⟨Q₁, Q₂, h₁, hΓ, hΔ⟩; exact ⟨Q₁, Q₂, h₁, ihΓ hΓ, ihΔ hΔ⟩

end Refinement
end Bunch

/-! ### Sharpness Counterexample for Pointwise Derivability Order -/

namespace BIFormula
section Counterexample
variable {α : Type u}

private def hasFreeLeaf (q : α) : Bunch α → Prop
  | .leaf a => a = q
  | .addUnit | .mulUnit => False
  | .add Γ Δ => hasFreeLeaf q Γ ∨ hasFreeLeaf q Δ
  | .mul Γ Δ => (hasFreeLeaf q Γ ∧ Δ.hasMulUnit) ∨ (Γ.hasMulUnit ∧ hasFreeLeaf q Δ)

private lemma hasFreeLeaf_congr (q : α) {Γ Γ' : Bunch α} (heq : Γ ≡ Γ') :
    hasFreeLeaf q Γ ↔ hasFreeLeaf q Γ' := by
  induction heq with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_comm => exact or_comm
  | add_assoc => exact or_assoc
  | add_unit_left | mul_unit_left => simp [hasFreeLeaf]
  | mul_comm | mul_assoc => simp only [hasFreeLeaf, Bunch.hasMulUnit_mul]; tauto
  | add_congr _ _ ih₁ ih₂ => simp [hasFreeLeaf, ih₁, ih₂]
  | mul_congr h₁ h₂ ih₁ ih₂ =>
    simp [hasFreeLeaf, ih₁, ih₂, BunchEquiv.hasMulUnit_iff h₁, BunchEquiv.hasMulUnit_iff h₂]

private lemma hasFreeLeaf_fill_mono {q : α} (C : BunchContext α) {A B : Bunch α}
    (hleaf : hasFreeLeaf q A → hasFreeLeaf q B) (hmul : A.hasMulUnit → B.hasMulUnit) :
    (hasFreeLeaf q (C.fill A) → hasFreeLeaf q (C.fill B)) ∧
      ((C.fill A).hasMulUnit → (C.fill B).hasMulUnit) := by
  induction C with
  | hole => exact ⟨hleaf, hmul⟩
  | addLeft C Δ ih => exact ⟨Or.imp ih.1 id, Or.imp ih.2 id⟩
  | addRight Γ C ih => exact ⟨Or.imp id ih.1, Or.imp id ih.2⟩
  | mulLeft C Δ ih => exact ⟨Or.imp (And.imp ih.1 id) (And.imp ih.2 id), And.imp ih.2 id⟩
  | mulRight Γ C ih => exact ⟨Or.imp (And.imp id ih.2) (And.imp id ih.1), And.imp id ih.2⟩

private lemma singleton_axiom_derives_mem [DecidableEq α] (P₀ : Bunch α) (q₀ : α)
    {R : Bunch α} {q : α}
    (h : BunchBaseDerives ({BunchAtomicRule.axiomRule P₀ q₀} : BunchAtomicBase α) R q) :
    q ∈ R.leafFinset ∨ q = q₀ := by
  induction h with
  | taut p => exact Or.inl (Finset.mem_singleton_self p)
  | initial h => cases h; exact Or.inr rfl
  | rule h _ => cases h; exact Or.inr rfl
  | weak C Q Q' _ ih =>
    exact Or.imp (fun hmem ↦
      BunchExt.leafFinset_subset (BunchExt.context_mono (BunchExt.add_left Q Q')) hmem) id ih
  | cont C Q _ ih =>
    simpa only [BunchContext.leafFinset_fill, Bunch.leafFinset_add,
      Finset.union_self] using ih
  | exch C _ heq ih => rwa [← BunchEquiv.leafFinset_eq (BunchEquiv.fill_congr heq)]
  | cut C T _ _ ih₁ ih₂ =>
    rcases ih₂ with hmem | rfl
    · simp only [BunchContext.leafFinset_fill, Bunch.leafFinset_leaf, Finset.mem_union,
        Finset.mem_singleton] at hmem ⊢
      rcases hmem with hC | rfl
      · exact Or.inl (Or.inl hC)
      · exact Or.imp Or.inr id ih₁
    · exact Or.inr rfl

/-- Counterexample showing that pointwise base-derivability inclusion
`∀ P p, BunchBaseDerives B₁ P p → BunchBaseDerives B₂ P p` does not preserve
`BIFormula.BaseSupports` when `B₁` contains multi-premise rules (even when `B₁` and `B₂` derive
the exact same sequents). -/
theorem not_baseSupports_of_pointwise_derives_le :
    ∃ (B₁ B₂ : BunchAtomicBase (Fin 4)) (S : Bunch (Fin 4)) (φ : BIFormula (Fin 4)),
      (∀ P p, BunchBaseDerives B₁ P p → BunchBaseDerives B₂ P p) ∧
        φ.BaseSupports B₁ S ∧ ¬ φ.BaseSupports B₂ S := by
  let P : Bunch (Fin 4) → Bunch (Fin 4) := fun Q ↦ .mul (.mul (.leaf 0) .addUnit) Q
  let B₁ : BunchAtomicBase (Fin 4) :=
    { r | ∃ Q : Bunch (Fin 4), r = BunchAtomicRule.rule (.leaf 2) 3 [(P Q, 1)] }
  let B₂ : BunchAtomicBase (Fin 4) := ∅
  let φ : BIFormula (Fin 4) := .imp (.wand (.mand (.var 0) .top) (.var 1)) (.var 3)
  refine ⟨B₁, B₂, .leaf 2, φ, ?_, ?_, ?_⟩
  · intro R q h
    have hclaim : hasFreeLeaf q R ∧ BunchBaseDerives B₂ R q := by
      induction h with
      | taut p => exact ⟨rfl, BunchBaseDerives.taut p⟩
      | initial h =>
        rcases h with ⟨Q, hQ⟩
        simp [BunchAtomicRule.axiomRule, BunchAtomicRule.rule] at hQ
      | @rule R' q' premises h _ ih =>
        rcases h with ⟨Q, hQ⟩; cases hQ
        exact False.elim (by simpa [P, hasFreeLeaf] using (ih (P Q, 1) (by simp)).1)
      | weak C Q Q' _ ih =>
        exact ⟨(hasFreeLeaf_fill_mono C (A := Q) (B := .add Q Q') Or.inl Or.inl).1 ih.1,
          BunchBaseDerives.weak C Q Q' ih.2⟩
      | cont C Q _ ih =>
        exact ⟨(hasFreeLeaf_fill_mono C (A := .add Q Q) (B := Q)
          (fun h ↦ Or.elim h id id) (fun h ↦ Or.elim h id id)).1 ih.1,
          BunchBaseDerives.cont C Q ih.2⟩
      | exch C _ heq ih =>
        exact ⟨(hasFreeLeaf_congr _ (BunchEquiv.fill_congr (C := C) heq)).mp ih.1,
          BunchBaseDerives.exch C ih.2 heq⟩
      | cut C T _ _ ih₁ ih₂ =>
        exact ⟨(hasFreeLeaf_fill_mono C (A := .leaf _) (B := T)
          (fun h ↦ h ▸ ih₁.1) False.elim).1 ih₂.1,
          BunchBaseDerives.cut C T ih₁.2 ih₂.2⟩
    exact hclaim.2
  · intro X hX U hU
    have hmand : BaseSupports X (.mul (.leaf 0) .addUnit) (.mand (.var 0) .top) :=
      fun Z _ W q hW ↦ hW Z Set.Subset.rfl (.mul (.leaf 0) .addUnit)
        ⟨.leaf 0, .addUnit, BunchExt.refl _, BunchBaseDerives.taut 0, fun _ _ _ _ h ↦ h⟩
    have hderP : BunchBaseDerives X (P U) 1 := BunchBaseDerives.of_equiv
      (BunchEquiv.mul_comm U (.mul (.leaf 0) .addUnit))
      (hU X Set.Subset.rfl (.mul (.leaf 0) .addUnit) hmand)
    exact BunchBaseDerives.weak .hole (.leaf 2) U
      (BunchBaseDerives.rule (hX ⟨U, rfl⟩)
        (fun pr hpr ↦ by simp only [List.mem_singleton] at hpr; subst hpr; exact hderP))
  · intro h
    let X : BunchAtomicBase (Fin 4) :=
      { BunchAtomicRule.axiomRule (.mul (.leaf 1) (.mul (.leaf 0) .addUnit)) 1 }
    have hU : BaseSupports X (.leaf 1) (.wand (.mand (.var 0) .top) (.var 1)) := by
      intro Y hY V hV
      refine hV Y Set.Subset.rfl (.mulRight (.leaf 1) .hole) 1 (fun Z hZ W hW ↦ ?_)
      rcases hW with ⟨Q₁, Q₂, hWext, hQ₁, hQ₂⟩
      have h0 : BunchBaseDerives Z (.mul (.leaf 1) (.mul (.leaf 0) .addUnit)) 1 :=
        BunchBaseDerives.initial (hZ (hY (Set.mem_singleton _)))
      have h1 : BunchBaseDerives Z (.mul (.leaf 1) (.mul Q₁ .addUnit)) 1 :=
        BunchBaseDerives.cut (.mulRight (.leaf 1) (.mulLeft .hole .addUnit)) Q₁ hQ₁ h0
      have h2 : BunchBaseDerives Z (.mul (.leaf 1) (.mul Q₁ Q₂)) 1 :=
        hQ₂ Z Set.Subset.rfl (.mulRight (.leaf 1) (.mulRight Q₁ .hole)) 1 h1
      exact BunchBaseDerives.of_bunchExt
        (BunchExt.context_mono (C := .mulRight (.leaf 1) .hole) hWext) h2
    have h3 : BunchBaseDerives X (.add (.leaf 2) (.leaf 1)) 3 :=
      h X (Set.empty_subset X) (.leaf 1) hU
    have hmem := singleton_axiom_derives_mem (.mul (.leaf 1) (.mul (.leaf 0) .addUnit)) 1 h3
    simp at hmem

end Counterexample
end BIFormula

/-! ### Context Replacement and Elimination -/

namespace Bunch
section ContextReplacement
variable {α : Type u}

/-- Context replacement for `Bunch.BaseSupports`: if every bunch supporting `Δ₁` in `B` also
supports `Δ₂` in `B`, then every bunch supporting `C.fill Δ₁` in `B` supports `C.fill Δ₂` in `B`. -/
theorem BaseSupports.replace_context {B : BunchAtomicBase α} {Δ₁ Δ₂ : Bunch (BIFormula α)}
    (hΔ : ∀ U : Bunch α, Δ₁.BaseSupports B U → Δ₂.BaseSupports B U)
    (C : BunchContext (BIFormula α)) {U : Bunch α}
    (hU : (C.fill Δ₁).BaseSupports B U) : (C.fill Δ₂).BaseSupports B U := by
  induction C generalizing U with
  | hole => exact hΔ U hU
  | addLeft _ _ ih => rcases hU with ⟨Q₁, Q₂, h₁, h₂, hC, hΘ⟩; exact ⟨Q₁, Q₂, h₁, h₂, ih hC, hΘ⟩
  | addRight _ _ ih => rcases hU with ⟨Q₁, Q₂, h₁, h₂, hΓ, hC⟩; exact ⟨Q₁, Q₂, h₁, h₂, hΓ, ih hC⟩
  | mulLeft _ _ ih => rcases hU with ⟨Q₁, Q₂, h₁, hC, hΘ⟩; exact ⟨Q₁, Q₂, h₁, ih hC, hΘ⟩
  | mulRight _ _ ih => rcases hU with ⟨Q₁, Q₂, h₁, hΓ, hC⟩; exact ⟨Q₁, Q₂, h₁, hΓ, ih hC⟩

/-- Coherent equivalence congruence for `Bunch.BaseSupports` in the formula bunch argument. -/
theorem BaseSupports.congr_formula {B : BunchAtomicBase α} {Γ Γ' : Bunch (BIFormula α)}
    (heq : Γ ≡ Γ') (U : Bunch α) : Γ.BaseSupports B U ↔ Γ'.BaseSupports B U := by
  induction heq generalizing U with
  | refl => exact Iff.rfl
  | symm _ ih => exact (ih U).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ U).trans (ih₂ U)
  | add_comm =>
    exact ⟨fun ⟨Q₁, Q₂, h₁, h₂, hΓ, hΔ⟩ ↦ ⟨Q₂, Q₁, h₂, h₁, hΔ, hΓ⟩,
           fun ⟨Q₁, Q₂, h₁, h₂, hΔ, hΓ⟩ ↦ ⟨Q₂, Q₁, h₂, h₁, hΓ, hΔ⟩⟩
  | add_assoc =>
    constructor
    · rintro ⟨Q₁₂, Q₃, h₁₂, h₃, ⟨Q₁, Q₂, h₁, h₂, hΓ₁, hΓ₂⟩, hΓ₃⟩
      exact ⟨Q₁, U, h₁₂.trans h₁, BunchExt.refl U, hΓ₁, ⟨Q₂, Q₃, h₁₂.trans h₂, h₃, hΓ₂, hΓ₃⟩⟩
    · rintro ⟨Q₁, Q₂₃, h₁, h₂₃, hΓ₁, ⟨Q₂, Q₃, h₂, h₃, hΓ₂, hΓ₃⟩⟩
      exact ⟨U, Q₃, BunchExt.refl U, h₂₃.trans h₃, ⟨Q₁, Q₂, h₁, h₂₃.trans h₂, hΓ₁, hΓ₂⟩, hΓ₃⟩
  | add_unit_left =>
    exact ⟨fun ⟨_, _, _, h₂, _, hΓ⟩ ↦ BaseSupports.of_bunchExt h₂ hΓ,
           fun hΓ ↦ ⟨.addUnit, U, BunchExt.addUnit_le U, BunchExt.refl U, trivial, hΓ⟩⟩
  | mul_comm =>
    exact ⟨fun ⟨Q₁, Q₂, h₁, hΓ, hΔ⟩ ↦ ⟨Q₂, Q₁, h₁.congr_right (BunchEquiv.mul_comm Q₁ Q₂), hΔ, hΓ⟩,
           fun ⟨Q₁, Q₂, h₁, hΔ, hΓ⟩ ↦ ⟨Q₂, Q₁, h₁.congr_right (BunchEquiv.mul_comm Q₁ Q₂), hΓ, hΔ⟩⟩
  | mul_assoc =>
    constructor
    · rintro ⟨Q₁₂, Q₃, h₁₂, ⟨Q₁, Q₂, h₁, hΓ₁, hΓ₂⟩, hΓ₃⟩
      exact ⟨Q₁, .mul Q₂ Q₃, (h₁₂.trans (BunchExt.mul_mono h₁ (BunchExt.refl Q₃))).congr_right
        (BunchEquiv.mul_assoc Q₁ Q₂ Q₃), hΓ₁, ⟨Q₂, Q₃, BunchExt.refl _, hΓ₂, hΓ₃⟩⟩
    · rintro ⟨Q₁, Q₂₃, h₁, hΓ₁, ⟨Q₂, Q₃, h₂, hΓ₂, hΓ₃⟩⟩
      exact ⟨.mul Q₁ Q₂, Q₃, (h₁.trans (BunchExt.mul_mono (BunchExt.refl Q₁) h₂)).congr_right
        (BunchEquiv.mul_assoc Q₁ Q₂ Q₃).symm, ⟨Q₁, Q₂, BunchExt.refl _, hΓ₁, hΓ₂⟩, hΓ₃⟩
  | mul_unit_left =>
    constructor
    · rintro ⟨_, Q₂, h₁, hunit, hΓ⟩
      exact BaseSupports.of_bunchExt
        ((h₁.trans (BunchExt.mul_mono hunit (BunchExt.refl Q₂))).congr_right
          (BunchEquiv.mul_unit_left Q₂)) hΓ
    · intro hΓ
      exact ⟨.mulUnit, U, BunchExt.of_equiv (BunchEquiv.mul_unit_left U).symm,
        BunchExt.refl .mulUnit, hΓ⟩
  | add_congr _ _ ih₁ ih₂ =>
    simp only [baseSupports_add]
    exact ⟨fun ⟨Q₁, Q₂, h₁, h₂, hΓ, hΔ⟩ ↦ ⟨Q₁, Q₂, h₁, h₂, (ih₁ Q₁).mp hΓ, (ih₂ Q₂).mp hΔ⟩,
           fun ⟨Q₁, Q₂, h₁, h₂, hΓ, hΔ⟩ ↦ ⟨Q₁, Q₂, h₁, h₂, (ih₁ Q₁).mpr hΓ, (ih₂ Q₂).mpr hΔ⟩⟩
  | mul_congr _ _ ih₁ ih₂ =>
    simp only [baseSupports_mul]
    exact ⟨fun ⟨Q₁, Q₂, h₁, hΓ, hΔ⟩ ↦ ⟨Q₁, Q₂, h₁, (ih₁ Q₁).mp hΓ, (ih₂ Q₂).mp hΔ⟩,
           fun ⟨Q₁, Q₂, h₁, hΓ, hΔ⟩ ↦ ⟨Q₁, Q₂, h₁, (ih₁ Q₁).mpr hΓ, (ih₂ Q₂).mpr hΔ⟩⟩

/-- Invariance of `Bunch.BaseSupports` under coherent equivalence of formula bunches `Γ ≡ Γ'`. -/
theorem BaseSupports.of_formula_equiv {B : BunchAtomicBase α} {Γ Γ' : Bunch (BIFormula α)}
    (heq : Γ ≡ Γ') {U : Bunch α} (hU : Γ.BaseSupports B U) : Γ'.BaseSupports B U :=
  (BaseSupports.congr_formula heq U).mp hU

end ContextReplacement
end Bunch

namespace BIFormula
section Elimination
variable {α : Type u}

/-- Contraction admissibility for formula support in an arbitrary atomic context `C`:
`φ.BaseSupports B (C.fill (.add Q Q)) → φ.BaseSupports B (C.fill Q)`. -/
theorem BaseSupports.cont {B : BunchAtomicBase α} (C : BunchContext α) (Q : Bunch α)
    {φ : BIFormula α} (h : φ.BaseSupports B (C.fill (.add Q Q))) :
    φ.BaseSupports B (C.fill Q) := by
  induction φ generalizing B C with
  | var => exact BunchBaseDerives.cont C Q h
  | bot =>
    intro U p; rw [← BunchContext.fill_comp]
    exact BunchBaseDerives.cont (U.comp C) Q (by simpa only [BunchContext.fill_comp] using h U p)
  | top | mtop =>
    intro X hX U p hunit; rw [← BunchContext.fill_comp]
    exact BunchBaseDerives.cont (U.comp C) Q
      (by simpa only [BunchContext.fill_comp] using h X hX U p hunit)
  | and _ _ | mand _ _ =>
    intro X hX U p hprem; rw [← BunchContext.fill_comp]
    exact BunchBaseDerives.cont (U.comp C) Q
      (by simpa only [BunchContext.fill_comp] using h X hX U p hprem)
  | or _ _ =>
    intro X hX U p h₁ h₂; rw [← BunchContext.fill_comp]
    exact BunchBaseDerives.cont (U.comp C) Q
      (by simpa only [BunchContext.fill_comp] using h X hX U p h₁ h₂)
  | imp _ _ _ ihψ => exact fun X hX U hU ↦ ihψ (.addLeft C U) (h X hX U hU)
  | wand _ _ _ ihψ => exact fun X hX U hU ↦ ihψ (.mulLeft C U) (h X hX U hU)

private def AtomicReduces (A U : Bunch α) : Prop :=
  ∀ (X : BunchAtomicBase α) (W : BunchContext α) (p : α),
    BunchBaseDerives X (W.fill A) p → BunchBaseDerives X (W.fill U) p

private lemma atomicReduces_of_bunchExt {A U : Bunch α} (h : U ⪰ A) : AtomicReduces A U :=
  fun _ _ _ hder ↦ BunchBaseDerives.of_bunchExt (BunchExt.context_mono h) hder

private lemma atomicReduces_context {A U : Bunch α} (h : AtomicReduces A U)
    (R : BunchContext α) : AtomicReduces (R.fill A) (R.fill U) := by
  intro X W p hder; rw [← BunchContext.fill_comp] at hder ⊢; exact h X (W.comp R) p hder

private lemma atomicReduces_of_add {A Q₁ Q₂ U : Bunch α}
    (h₁ : U ⪰ Q₁) (h₂ : U ⪰ Q₂) (hred : AtomicReduces A Q₁) :
    AtomicReduces (.add A Q₂) U := fun X W p hder ↦
  BunchBaseDerives.cont W U
    ((atomicReduces_of_bunchExt (BunchExt.add_mono h₁ h₂)) X W p
      (atomicReduces_context hred (.addLeft .hole Q₂) X W p hder))

private lemma atomicReduces_of_mul {A Q₁ Q₂ U : Bunch α}
    (h : U ⪰ .mul Q₁ Q₂) (hred : AtomicReduces A Q₁) :
    AtomicReduces (.mul A Q₂) U := fun X W p hder ↦
  (atomicReduces_of_bunchExt h) X W p
    (atomicReduces_context hred (.mulLeft .hole Q₂) X W p hder)

private lemma baseSupports_of_atomicReduces {B : BunchAtomicBase α} {A U : Bunch α}
    (hred : AtomicReduces A U) {χ : BIFormula α} (h : χ.BaseSupports B A) :
    χ.BaseSupports B U := by
  induction χ generalizing B A U with
  | var p => exact hred B .hole p h
  | bot => exact fun W p ↦ hred B W p (h W p)
  | top | mtop => exact fun X hX W p hunit ↦ hred X W p (h X hX W p hunit)
  | and _ _ | mand _ _ => exact fun X hX W p hprem ↦ hred X W p (h X hX W p hprem)
  | or _ _ => exact fun X hX W p h₁ h₂ ↦ hred X W p (h X hX W p h₁ h₂)
  | imp _ _ _ ihψ =>
    exact fun X hX V hV ↦ ihψ (atomicReduces_context hred (.addLeft .hole V)) (h X hX V hV)
  | wand _ _ _ ihψ =>
    exact fun X hX V hV ↦ ihψ (atomicReduces_context hred (.mulLeft .hole V)) (h X hX V hV)

end Elimination
end BIFormula

namespace BunchContext
section BaseSupports
variable {α : Type u}

/-- Witness predicate `BunchContext.BaseSupports B S C U` expressing that the atomic resource
bunch `U : Bunch α` supports the contextual formula bunch `C : BunchContext (BIFormula α)` in
base `B` when the hole of `C` is instantiated with atomic bunch `S : Bunch α`. -/
@[expose] def BaseSupports (B : BunchAtomicBase α) (S : Bunch α) :
    BunchContext (BIFormula α) → Bunch α → Prop
  | .hole, U => U ⪰ S
  | .addLeft C Θ, U =>
      ∃ Q₁ Q₂, U ⪰ Q₁ ∧ U ⪰ Q₂ ∧ C.BaseSupports B S Q₁ ∧ Θ.BaseSupports B Q₂
  | .addRight Γ C, U =>
      ∃ Q₁ Q₂, U ⪰ Q₁ ∧ U ⪰ Q₂ ∧ Γ.BaseSupports B Q₁ ∧ C.BaseSupports B S Q₂
  | .mulLeft C Θ, U =>
      ∃ Q₁ Q₂, U ⪰ .mul Q₁ Q₂ ∧ C.BaseSupports B S Q₁ ∧ Θ.BaseSupports B Q₂
  | .mulRight Γ C, U =>
      ∃ Q₁ Q₂, U ⪰ .mul Q₁ Q₂ ∧ Γ.BaseSupports B Q₁ ∧ C.BaseSupports B S Q₂

end BaseSupports
end BunchContext

namespace BIFormula
section Elimination
variable {α : Type u}

private lemma exists_context_baseSupports_of_fill_leaf {B : BunchAtomicBase α}
    (C : BunchContext (BIFormula α)) (φ : BIFormula α) {U : Bunch α}
    (h : (C.fill (.leaf φ)).BaseSupports B U) :
    ∃ S : Bunch α, φ.BaseSupports B S ∧ C.BaseSupports B S U := by
  induction C generalizing U with
  | hole => exact ⟨U, h, BunchExt.refl U⟩
  | addLeft _ _ ih =>
    rcases h with ⟨Q₁, Q₂, h₁, h₂, hC, hΘ⟩; rcases ih hC with ⟨S, hS, hCS⟩
    exact ⟨S, hS, Q₁, Q₂, h₁, h₂, hCS, hΘ⟩
  | addRight _ _ ih =>
    rcases h with ⟨Q₁, Q₂, h₁, h₂, hΓ, hC⟩; rcases ih hC with ⟨S, hS, hCS⟩
    exact ⟨S, hS, Q₁, Q₂, h₁, h₂, hΓ, hCS⟩
  | mulLeft _ _ ih =>
    rcases h with ⟨Q₁, Q₂, h₁, hC, hΘ⟩; rcases ih hC with ⟨S, hS, hCS⟩
    exact ⟨S, hS, Q₁, Q₂, h₁, hCS, hΘ⟩
  | mulRight _ _ ih =>
    rcases h with ⟨Q₁, Q₂, h₁, hΓ, hC⟩; rcases ih hC with ⟨S, hS, hCS⟩
    exact ⟨S, hS, Q₁, Q₂, h₁, hΓ, hCS⟩

private lemma exists_atomicContext_of_context_baseSupports {B : BunchAtomicBase α} {S : Bunch α}
    (C : BunchContext (BIFormula α)) {U : Bunch α} (h : C.BaseSupports B S U) :
    ∃ K : BunchContext α, AtomicReduces (K.fill S) U ∧
      ∀ (Y : BunchAtomicBase α), B ⊆ Y → ∀ (Δ : Bunch (BIFormula α)) (V : Bunch α),
        Δ.BaseSupports Y V → (C.fill Δ).BaseSupports Y (K.fill V) := by
  induction C generalizing U with
  | hole => exact ⟨.hole, atomicReduces_of_bunchExt h, fun _ _ _ _ hV ↦ hV⟩
  | addLeft _ Θ ih =>
    rcases h with ⟨Q₁, Q₂, h₁, h₂, hCS, hΘ⟩
    rcases ih hCS with ⟨K₁, hred₁, hfill₁⟩
    exact ⟨.addLeft K₁ Q₂, atomicReduces_of_add h₁ h₂ hred₁,
      fun Y hY Δ V hV ↦ ⟨K₁.fill V, Q₂, BunchExt.add_left _ _, BunchExt.add_right _ _,
        hfill₁ Y hY Δ V hV, Bunch.BaseSupports.mono_base hY hΘ⟩⟩
  | addRight Γ _ ih =>
    rcases h with ⟨Q₁, Q₂, h₁, h₂, hΓ, hCS⟩
    rcases ih hCS with ⟨K₂, hred₂, hfill₂⟩
    refine ⟨.addRight Q₁ K₂, fun X W p hder ↦ ?_,
      fun Y hY Δ V hV ↦ ⟨Q₁, K₂.fill V, BunchExt.add_left _ _, BunchExt.add_right _ _,
        Bunch.BaseSupports.mono_base hY hΓ, hfill₂ Y hY Δ V hV⟩⟩
    exact atomicReduces_of_add h₂ h₁ hred₂ X W p
      (BunchBaseDerives.of_equiv (BunchEquiv.fill_congr (BunchEquiv.add_comm Q₁ (K₂.fill S))) hder)
  | mulLeft _ Θ ih =>
    rcases h with ⟨Q₁, Q₂, h₁, hCS, hΘ⟩
    rcases ih hCS with ⟨K₁, hred₁, hfill₁⟩
    exact ⟨.mulLeft K₁ Q₂, atomicReduces_of_mul h₁ hred₁,
      fun Y hY Δ V hV ↦ ⟨K₁.fill V, Q₂, BunchExt.refl _,
        hfill₁ Y hY Δ V hV, Bunch.BaseSupports.mono_base hY hΘ⟩⟩
  | mulRight Γ _ ih =>
    rcases h with ⟨Q₁, Q₂, h₁, hΓ, hCS⟩
    rcases ih hCS with ⟨K₂, hred₂, hfill₂⟩
    refine ⟨.mulRight Q₁ K₂, fun X W p hder ↦ ?_,
      fun Y hY Δ V hV ↦ ⟨Q₁, K₂.fill V, BunchExt.refl _,
        Bunch.BaseSupports.mono_base hY hΓ, hfill₂ Y hY Δ V hV⟩⟩
    exact atomicReduces_of_mul (h₁.congr_right (BunchEquiv.mul_comm Q₁ Q₂)) hred₂ X W p
      (BunchBaseDerives.of_equiv (BunchEquiv.fill_congr (BunchEquiv.mul_comm Q₁ (K₂.fill S))) hder)

private lemma elim_context_list {B : BunchAtomicBase α} {S : Bunch α} (M : BunchContext α)
    (Ps : List (BunchAtomicBase α → Bunch α → Prop))
    (hS : ∀ X : BunchAtomicBase α, B ⊆ X → ∀ W : BunchContext α, ∀ p : α,
      (∀ P ∈ Ps, ∀ Y : BunchAtomicBase α, X ⊆ Y → ∀ V : Bunch α,
        P Y V → BunchBaseDerives Y (W.fill V) p) →
      BunchBaseDerives X (W.fill S) p)
    {χ : BIFormula α}
    (hχ : ∀ P ∈ Ps, ∀ Y : BunchAtomicBase α, B ⊆ Y → ∀ V : Bunch α,
      P Y V → χ.BaseSupports Y (M.fill V)) :
    χ.BaseSupports B (M.fill S) := by
  induction χ generalizing B M with
  | var p => exact hS B Set.Subset.rfl M p (fun P hP Y hY V hPV ↦ hχ P hP Y hY V hPV)
  | bot =>
    intro W p; rw [← BunchContext.fill_comp]
    exact hS B Set.Subset.rfl (W.comp M) p (fun P hP Y hY V hPV ↦ by
      simpa only [BunchContext.fill_comp] using hχ P hP Y hY V hPV W p)
  | top | mtop =>
    intro X hX W p hunit; rw [← BunchContext.fill_comp]
    exact hS X hX (W.comp M) p (fun P hP Y hY V hPV ↦ by
      simpa only [BunchContext.fill_comp] using
        hχ P hP Y (hX.trans hY) V hPV Y Set.Subset.rfl W p (BunchBaseDerives.mono_base hY hunit))
  | and _ _ | mand _ _ =>
    intro X hX W p hprem; rw [← BunchContext.fill_comp]
    exact hS X hX (W.comp M) p (fun P hP Y hY V hPV ↦ by
      simpa only [BunchContext.fill_comp] using
        hχ P hP Y (hX.trans hY) V hPV Y Set.Subset.rfl W p
          (fun Y' hY' V' hV' ↦ hprem Y' (hY.trans hY') V' hV'))
  | or _ _ =>
    intro X hX W p h₁ h₂; rw [← BunchContext.fill_comp]
    exact hS X hX (W.comp M) p (fun P hP Y hY V hPV ↦ by
      simpa only [BunchContext.fill_comp] using
        hχ P hP Y (hX.trans hY) V hPV Y Set.Subset.rfl W p
          (fun Y' hY' V' hV' ↦ h₁ Y' (hY.trans hY') V' hV')
          (fun Y' hY' V' hV' ↦ h₂ Y' (hY.trans hY') V' hV'))
  | imp _ _ _ ihψ =>
    intro X hX U' hU'
    have hgoal : _ := ihψ ((BunchContext.addLeft .hole U').comp M) (fun Z hZ ↦ hS Z (hX.trans hZ))
      (fun P hP Y hY V hPV ↦ by
        simpa only [BunchContext.fill_comp, BunchContext.fill_addLeft, BunchContext.fill_hole]
          using hχ P hP Y (hX.trans hY) V hPV Y Set.Subset.rfl U' (BaseSupports.mono_base hY hU'))
    simpa only [BunchContext.fill_comp, BunchContext.fill_addLeft, BunchContext.fill_hole]
      using hgoal
  | wand _ _ _ ihψ =>
    intro X hX U' hU'
    have hgoal : _ := ihψ ((BunchContext.mulLeft .hole U').comp M) (fun Z hZ ↦ hS Z (hX.trans hZ))
      (fun P hP Y hY V hPV ↦ by
        simpa only [BunchContext.fill_comp, BunchContext.fill_mulLeft, BunchContext.fill_hole]
          using hχ P hP Y (hX.trans hY) V hPV Y Set.Subset.rfl U' (BaseSupports.mono_base hY hU'))
    simpa only [BunchContext.fill_comp, BunchContext.fill_mulLeft, BunchContext.fill_hole]
      using hgoal

/-- Fundamental context-elimination lemma for Base-extension Semantics: if `S` satisfies the
elimination rule for `Δ` in base `B`, `C.BaseSupports B S U`, and `C.fill Δ` entails `χ` in
context `R` across extensions of `B`, then `χ.BaseSupports B (R.fill U)`. -/
theorem BaseSupports.elim_context {B : BunchAtomicBase α} {S U : Bunch α}
    {Δ : Bunch (BIFormula α)} {χ : BIFormula α}
    (C : BunchContext (BIFormula α)) (R : BunchContext α)
    (hS : ∀ X : BunchAtomicBase α, B ⊆ X → ∀ W : BunchContext α, ∀ p : α,
      (∀ Y : BunchAtomicBase α, X ⊆ Y → ∀ V : Bunch α,
        Δ.BaseSupports Y V → BunchBaseDerives Y (W.fill V) p) →
      BunchBaseDerives X (W.fill S) p)
    (hCS : C.BaseSupports B S U)
    (hχ : ∀ Y : BunchAtomicBase α, B ⊆ Y → ∀ V : Bunch α,
      (C.fill Δ).BaseSupports Y V → χ.BaseSupports Y (R.fill V)) :
    χ.BaseSupports B (R.fill U) := by
  rcases exists_atomicContext_of_context_baseSupports C hCS with ⟨K, hred, hfill⟩
  let P₀ : BunchAtomicBase α → Bunch α → Prop := fun Y V ↦ Δ.BaseSupports Y V
  have hgoal : χ.BaseSupports B ((R.comp K).fill S) := by
    refine elim_context_list (R.comp K) [P₀]
      (fun X hX W p hprem ↦ hS X hX W p (hprem P₀ (by simp)))
      (fun P hP Y hY V hPV ↦ ?_)
    simp only [List.mem_singleton] at hP; subst hP; rw [BunchContext.fill_comp]
    exact hχ Y hY (K.fill V) (hfill Y hY Δ V hPV)
  rw [BunchContext.fill_comp] at hgoal
  exact baseSupports_of_atomicReduces (atomicReduces_context hred R) hgoal

private lemma sound_left_single {B : BunchAtomicBase α} {φ χ : BIFormula α}
    (Δ : Bunch (BIFormula α)) (C : BunchContext (BIFormula α))
    {U : Bunch α} (hU : (C.fill (.leaf φ)).BaseSupports B U)
    (hφ : ∀ S : Bunch α, φ.BaseSupports B S →
      ∀ X : BunchAtomicBase α, B ⊆ X → ∀ W : BunchContext α, ∀ p : α,
        (∀ Y : BunchAtomicBase α, X ⊆ Y → ∀ V : Bunch α,
          Δ.BaseSupports Y V → BunchBaseDerives Y (W.fill V) p) →
        BunchBaseDerives X (W.fill S) p)
    (hih : ∀ Y : BunchAtomicBase α, ∀ V : Bunch α,
      (C.fill Δ).BaseSupports Y V → χ.BaseSupports Y V) :
    χ.BaseSupports B U := by
  rcases exists_context_baseSupports_of_fill_leaf C φ hU with ⟨S, hφS, hCS⟩
  simpa only [BunchContext.fill_hole] using
    BaseSupports.elim_context C .hole (hφ S hφS) hCS (fun Y _ V hV ↦ hih Y V hV)

end Elimination
end BIFormula

/-! ### Soundness and Consistency -/

section Soundness
variable {α : Type u}

/-- Soundness of the `LBI` sequent calculus with respect to Base-extension Semantics: every
derivable sequent `BIDeriv Γ ψ` is semantically valid (`Bunch.BaseEntails Γ ψ`). -/
theorem BIDeriv.baseEntails {Γ : Bunch (BIFormula α)} {ψ : BIFormula α}
    (h : BIDeriv Γ ψ) : Bunch.BaseEntails Γ ψ := by
  rw [Bunch.baseEntails_iff]
  induction h with
  | id => exact fun _ _ hU ↦ hU
  | weak C _ _ _ ih =>
    intro B U hU
    refine ih B U (Bunch.BaseSupports.replace_context (fun V hV ↦ ?_) C hU)
    rcases hV with ⟨_, _, h₁, _, hΔ, _⟩; exact Bunch.BaseSupports.of_bunchExt h₁ hΔ
  | cont C _ _ ih =>
    exact fun B U hU ↦ ih B U (Bunch.BaseSupports.replace_context (fun V hV ↦ by
      rw [Bunch.baseSupports_add]; exact ⟨V, V, BunchExt.refl V, BunchExt.refl V, hV, hV⟩) C hU)
  | exch C _ heq ih =>
    exact fun B U hU ↦ ih B U (Bunch.BaseSupports.replace_context
      (fun V hV ↦ Bunch.BaseSupports.of_formula_equiv heq.symm hV) C hU)
  | cut C _ _ _ ih₁ ih₂ =>
    exact fun B U hU ↦ ih₂ B U (Bunch.BaseSupports.replace_context
      (fun V hV ↦ by rw [Bunch.baseSupports_leaf]; exact ih₁ B V hV) C hU)
  | topR =>
    exact fun _ U _ _ _ W p hunit ↦
      BunchBaseDerives.of_bunchExt (BunchExt.context_mono (BunchExt.addUnit_le U)) hunit
  | topL C _ ih =>
    exact fun _ _ hU ↦ BIFormula.sound_left_single .addUnit C hU
      (fun _ hS X hX W p hprem ↦ hS X hX W p (hprem X Set.Subset.rfl .addUnit trivial)) ih
  | mtopR =>
    exact fun _ _ hU _ _ W p hunit ↦ BunchBaseDerives.of_bunchExt (BunchExt.context_mono hU) hunit
  | mtopL C _ ih =>
    exact fun _ _ hU ↦ BIFormula.sound_left_single .mulUnit C hU (fun _ hS X hX W p hprem ↦
      hS X hX W p (hprem X Set.Subset.rfl .mulUnit (BunchExt.refl .mulUnit))) ih
  | botL C χ =>
    intro B U hU
    rcases BIFormula.exists_context_baseSupports_of_fill_leaf C .bot hU with ⟨S, hbot, hCS⟩
    rcases BIFormula.exists_atomicContext_of_context_baseSupports C hCS with ⟨K, hred, _⟩
    exact BIFormula.baseSupports_of_atomicReduces hred
      (BIFormula.elim_context_list K []
        (fun X hX W p _ ↦ BunchBaseDerives.mono_base hX (hbot W p))
        (fun _ hP ↦ by simp at hP))
  | andR _ _ ih₁ ih₂ =>
    intro B U hU X hX W p hprem
    rcases hU with ⟨Q₁, Q₂, h₁, h₂, hΓ, hΔ⟩
    exact hprem X Set.Subset.rfl U ⟨Q₁, Q₂, h₁, h₂,
      BIFormula.BaseSupports.mono_base hX (ih₁ B Q₁ hΓ),
      BIFormula.BaseSupports.mono_base hX (ih₂ B Q₂ hΔ)⟩
  | andL C φ ψ _ ih =>
    exact fun _ _ hU ↦ BIFormula.sound_left_single (.add (.leaf φ) (.leaf ψ)) C hU
      (fun _ hS ↦ hS) ih
  | mandR _ _ ih₁ ih₂ =>
    intro B U hU X hX W p hprem
    rcases hU with ⟨Q₁, Q₂, h₁, hΓ, hΔ⟩
    exact hprem X Set.Subset.rfl U ⟨Q₁, Q₂, h₁,
      BIFormula.BaseSupports.mono_base hX (ih₁ B Q₁ hΓ),
      BIFormula.BaseSupports.mono_base hX (ih₂ B Q₂ hΔ)⟩
  | mandL C φ ψ _ ih =>
    exact fun _ _ hU ↦ BIFormula.sound_left_single (.mul (.leaf φ) (.leaf ψ)) C hU
      (fun _ hS ↦ hS) ih
  | orR₁ _ _ _ ih =>
    exact fun B U hU X hX W p h₁ _ ↦
      h₁ X Set.Subset.rfl U (BIFormula.BaseSupports.mono_base hX (ih B U hU))
  | orR₂ _ _ _ ih =>
    exact fun B U hU X hX W p _ h₂ ↦
      h₂ X Set.Subset.rfl U (BIFormula.BaseSupports.mono_base hX (ih B U hU))
  | orL C φ ψ _ _ ih₁ ih₂ =>
    intro B U hU
    rcases BIFormula.exists_context_baseSupports_of_fill_leaf C (.or φ ψ) hU with ⟨S, hor, hCS⟩
    rcases BIFormula.exists_atomicContext_of_context_baseSupports C hCS with ⟨K, hred, hfill⟩
    let P₁ : BunchAtomicBase α → Bunch α → Prop := fun Y V ↦ φ.BaseSupports Y V
    let P₂ : BunchAtomicBase α → Bunch α → Prop := fun Y V ↦ ψ.BaseSupports Y V
    refine BIFormula.baseSupports_of_atomicReduces hred (BIFormula.elim_context_list K [P₁, P₂]
      (fun X hX W p hprem ↦ hor X hX W p (hprem P₁ (by simp)) (hprem P₂ (by simp)))
      (fun P hP Y hY V hPV ↦ ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact ih₁ Y (K.fill V) (hfill Y hY (.leaf φ) V hPV)
    · exact ih₂ Y (K.fill V) (hfill Y hY (.leaf ψ) V hPV)
  | impR _ _ _ ih =>
    exact fun _ U hU X hX V hV ↦
      ih X (.add U V) ⟨U, V, BunchExt.add_left U V, BunchExt.add_right U V,
        Bunch.BaseSupports.mono_base hX hU, hV⟩
  | impL C _ ψ _ _ ih₁ ih₂ =>
    intro B U hU
    refine ih₂ B U (Bunch.BaseSupports.replace_context (fun V hV ↦ ?_) C hU)
    rcases hV with ⟨Q₁, Q₂, h₁, h₂, hΔ, himp⟩
    exact BIFormula.BaseSupports.cont .hole V
      (BIFormula.BaseSupports.of_bunchExt (BunchExt.add_mono h₂ h₁)
        (himp B Set.Subset.rfl Q₁ (ih₁ B Q₁ hΔ)))
  | wandR _ _ _ ih =>
    exact fun _ U hU X hX V hV ↦
      ih X (.mul U V) ⟨U, V, BunchExt.refl (.mul U V), Bunch.BaseSupports.mono_base hX hU, hV⟩
  | wandL C _ ψ _ _ ih₁ ih₂ =>
    intro B U hU
    refine ih₂ B U (Bunch.BaseSupports.replace_context (fun V hV ↦ ?_) C hU)
    rcases hV with ⟨Q₁, Q₂, h₁, hΔ, hwand⟩
    exact BIFormula.BaseSupports.of_bunchExt (h₁.congr_right (BunchEquiv.mul_comm Q₁ Q₂))
      (hwand B Set.Subset.rfl Q₁ (ih₁ B Q₁ hΔ))

private lemma empty_base_derives_mem_leafFinset [DecidableEq α] {R : Bunch α} {q : α}
    (h : BunchBaseDerives (∅ : BunchAtomicBase α) R q) : q ∈ R.leafFinset := by
  induction h with
  | taut p => exact Finset.mem_singleton_self p
  | initial h => exact False.elim h
  | rule h _ => exact False.elim h
  | weak C Q Q' _ ih =>
    exact BunchExt.leafFinset_subset (BunchExt.context_mono (BunchExt.add_left Q Q')) ih
  | cont C Q _ ih =>
    simpa only [BunchContext.leafFinset_fill, Bunch.leafFinset_add,
      Finset.union_self] using ih
  | exch C _ heq ih => rwa [← BunchEquiv.leafFinset_eq (BunchEquiv.fill_congr heq)]
  | cut C T _ _ ih₁ ih₂ =>
    simp only [BunchContext.leafFinset_fill, Bunch.leafFinset_leaf, Finset.mem_union,
      Finset.mem_singleton] at ih₂ ⊢
    rcases ih₂ with hC | rfl
    · exact Or.inl hC
    · exact Or.inr ih₁

/-- Consistency of `LBI` under additive unit: `.addUnit ▷ .bot` is not derivable whenever `α` has
an atom `p : α`. -/
theorem not_biDeriv_addUnit_bot (p : α) :
    ¬ BIDeriv (.addUnit : Bunch (BIFormula α)) .bot := by
  classical
  intro h
  have hbot : (BIFormula.bot : BIFormula α).BaseSupports ∅ .addUnit :=
    (Bunch.baseEntails_iff _ _).mp h.baseEntails ∅ .addUnit trivial
  have hmem := empty_base_derives_mem_leafFinset (hbot .hole p)
  simp at hmem

/-- Consistency of `LBI` under multiplicative unit: `.mulUnit ▷ .bot` is not derivable whenever
`α` has an atom `p : α`. -/
theorem not_biDeriv_mulUnit_bot (p : α) :
    ¬ BIDeriv (.mulUnit : Bunch (BIFormula α)) .bot := by
  classical
  intro h
  have hbot : (BIFormula.bot : BIFormula α).BaseSupports ∅ .mulUnit :=
    (Bunch.baseEntails_iff _ _).mp h.baseEntails ∅ .mulUnit (BunchExt.refl .mulUnit)
  have hmem := empty_base_derives_mem_leafFinset (hbot .hole p)
  simp at hmem

/-- Non-derivability of distinct atomic sequents: if `p ≠ q`, then `.leaf (.var p) ▷ .var q` is
not derivable in `LBI`. -/
theorem not_biDeriv_var_of_ne {p q : α} (hne : p ≠ q) :
    ¬ BIDeriv (.leaf (.var p) : Bunch (BIFormula α)) (.var q) := by
  classical
  intro h
  have hvar : BunchBaseDerives (∅ : BunchAtomicBase α) (.leaf p) q :=
    (Bunch.baseEntails_iff _ _).mp h.baseEntails ∅ (.leaf p) (BunchBaseDerives.taut p)
  have hmem := empty_base_derives_mem_leafFinset hvar
  simp [hne.symm] at hmem

end Soundness

end PaperLib.BunchedLogic
