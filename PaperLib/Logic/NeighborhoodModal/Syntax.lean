module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Indexed

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.List

/-!
# Multimodal Propositional Syntax, Tautologies, and Normal Multimodal Logics

Multimodal propositional syntax over an arbitrary modality index type $I$ and variable type $P$,
uniform substitution, modality relabelling, modal depth, subformula closure, classical
propositional tautologies, standard modal axiom schemas ($\mathrm{K}$, $\mathrm{T}$, $\mathrm{D}$,
$4$, $\mathrm{sub}$, $\mathrm{mix}$, $\mathrm{com}$, $\mathrm{chr}$), and normal multimodal logics
(`IsNormalLogic`, `normalLogicClosure`, `logicK`, `logicAdd`, `logicAddSet`, `logicFusion`, and
unimodal $\mathbf{K}, \mathbf{T}, \mathbf{D}, \mathbf{K4}, \mathbf{S4}$).

## Main declarations

- `MultiModal.Formula`: inductive multimodal syntax over $I$ and $P$, with derived connectives
  `top`, `or`, `imp`, `iff`, `dia`, `conjList`, and `disjList`.
- `MultiModal.Formula.mapModality`, `MultiModal.Formula.subst`, `MultiModal.Formula.substSingle`,
  `MultiModal.Formula.modalDepth`, `MultiModal.Formula.subformulaList`,
  `MultiModal.Formula.IsSubformulaClosed`: syntax operations, simultaneous and single-variable
  substitution, modal depth, and finite subformula closure.
- `MultiModal.Formula.propEval`, `MultiModal.Formula.IsPropositionalTautology`: propositional
  evaluation treating atoms and boxed formulas as letters, and classical propositional tautologies.
- `MultiModal.Formula.axiomK`, `axiomT`, `axiomD`, `axiomFour`, `axiomSub`, `axiomMix`,
  `axiomCom`, `axiomChr`: standard normal and interaction modal axiom schemas.
- `MultiModal.IsNormalLogic`, `MultiModal.NormalLogicClosure`, `MultiModal.normalLogicClosure`,
  `MultiModal.logicK`, `MultiModal.logicAdd`, `MultiModal.logicAddSet`,
  `MultiModal.logicFusion`, `MultiModal.logicUniK`, `MultiModal.logicUniT`,
  `MultiModal.logicUniD`, `MultiModal.logicUniK4`, `MultiModal.logicUniS4`: normal multimodal
  logics, closure operator, extensions, fusions, and standard unimodal logics.
- `MultiModal.IsNormalLogic.of_substSingle_closed`, `MultiModal.IsNormalLogic.of_axiomK_var`,
  `MultiModal.IsNormalLogic.mem_axiomSub_of_axiomMix_axiomT`,
  `MultiModal.IsNormalLogic.mem_axiomMix_of_axiomSub_axiomFour`,
  `MultiModal.logicFusion_S4_add_axiomSub_eq_add_axiomMix`: equivalence with single-variable
  substitution over infinite $P$ and syntactic comparison of $(\mathrm{sub})$ and $(\mathrm{mix})$.

## References

* Rajab Aghamov, Andrey Kudinov, Maik Thanh Nguyen, Jakob Piribauer (2026), On Modal Logics of
  Full Products of Neighborhood Frames, arXiv:2606.31852 (CC-BY-4.0) — originating paper
  introducing the (mix) interaction axiom, (sub)/(mix) equivalence over S4^3, mix-augmented
  filtrations, and FMP for trimodal K/D/T + (mix)
-/

@[expose] public section

universe u v

namespace MultiModal

section Syntax

/-! ### Multimodal Propositional Syntax and Derived Connectives -/

/-- Formulas of multimodal propositional logic over modality index type `I` and variable type `P`,
built from falsum `bot`, atoms `var p`, negation `neg`, conjunction `and`, and `box i`. -/
inductive Formula (I : Type u) (P : Type v) : Type (max u v)
  /-- Falsum $\bot$. -/
  | bot : Formula I P
  /-- Propositional variable $p \in P$. -/
  | var (p : P) : Formula I P
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : Formula I P) : Formula I P
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : Formula I P) : Formula I P
  /-- Indexed necessity modality $\Box_i \varphi$. -/
  | box (i : I) (φ : Formula I P) : Formula I P
  deriving DecidableEq

namespace Formula

/-- Default multimodal formula $\bot$. -/
instance instInhabited (I : Type u) (P : Type v) : Inhabited (Formula I P) := ⟨.bot⟩

/-- Every multimodal formula type is nontrivial ($\bot \ne \neg \bot$). -/
instance instNontrivial (I : Type u) (P : Type v) : Nontrivial (Formula I P) :=
  ⟨⟨.bot, .neg .bot, by rintro ⟨⟩⟩⟩

variable {I : Type u} {P : Type v}

/-- Derived verum $\top := \neg \bot$. -/
def top : Formula I P := .neg .bot

lemma top_def : (top : Formula I P) = .neg .bot := rfl

/-- Derived disjunction $\varphi \lor \psi := \neg(\neg \varphi \land \neg \psi)$. -/
def or (φ ψ : Formula I P) : Formula I P := .neg (.and (.neg φ) (.neg ψ))

lemma or_def (φ ψ : Formula I P) : φ.or ψ = .neg (.and (.neg φ) (.neg ψ)) := rfl

/-- Derived material implication $\varphi \to \psi := \neg(\varphi \land \neg \psi)$. -/
def imp (φ ψ : Formula I P) : Formula I P := .neg (.and φ (.neg ψ))

lemma imp_def (φ ψ : Formula I P) : φ.imp ψ = .neg (.and φ (.neg ψ)) := rfl

/-- Derived biconditional $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land
(\psi \to \varphi)$. -/
def iff (φ ψ : Formula I P) : Formula I P := .and (φ.imp ψ) (ψ.imp φ)

lemma iff_def (φ ψ : Formula I P) : φ.iff ψ = .and (φ.imp ψ) (ψ.imp φ) := rfl

/-- Derived indexed possibility $\Diamond_i \varphi := \neg \Box_i \neg \varphi$. -/
def dia (i : I) (φ : Formula I P) : Formula I P := .neg (.box i (.neg φ))

lemma dia_def (i : I) (φ : Formula I P) : dia i φ = .neg (.box i (.neg φ)) := rfl

/-- Finite conjunction $\bigwedge_{\varphi \in l} \varphi$ of a list, defaulting to $\top$. -/
def conjList : List (Formula I P) → Formula I P
  | [] => top
  | φ :: l => .and φ (conjList l)

lemma conjList_def (l : List (Formula I P)) :
    conjList l = match l with | [] => top | φ :: tl => .and φ (conjList tl) := by
  cases l <;> rfl

@[simp, grind =] theorem conjList_nil : conjList ([] : List (Formula I P)) = top := rfl

@[simp, grind =] theorem conjList_cons (φ : Formula I P) (l : List (Formula I P)) :
    conjList (φ :: l) = .and φ (conjList l) := rfl

/-- Finite disjunction $\bigvee_{\varphi \in l} \varphi$ of a list, defaulting to $\bot$. -/
def disjList : List (Formula I P) → Formula I P
  | [] => .bot
  | φ :: l => or φ (disjList l)

lemma disjList_def (l : List (Formula I P)) :
    disjList l = match l with | [] => .bot | φ :: tl => or φ (disjList tl) := by
  cases l <;> rfl

@[simp, grind =] theorem disjList_nil : disjList ([] : List (Formula I P)) = .bot := rfl

@[simp, grind =] theorem disjList_cons (φ : Formula I P) (l : List (Formula I P)) :
    disjList (φ :: l) = or φ (disjList l) := rfl

/-! ### Modality Relabelling, Substitution, Modal Depth, and Subformula Closure -/

section Operations

variable {I₁ I₂ I₃ : Type*} {P' P'' : Type*}

/-- Relabel modality indices in a formula along `f : I₁ → I₂`. -/
def mapModality (f : I₁ → I₂) : Formula I₁ P → Formula I₂ P
  | .bot => .bot
  | .var p => .var p
  | .neg φ => .neg (mapModality f φ)
  | .and φ ψ => .and (mapModality f φ) (mapModality f ψ)
  | .box i φ => .box (f i) (mapModality f φ)

lemma mapModality_def (f : I₁ → I₂) (φ : Formula I₁ P) :
    φ.mapModality f = match φ with
      | .bot => .bot | .var p => .var p | .neg ψ => .neg (ψ.mapModality f)
      | .and ψ χ => .and (ψ.mapModality f) (χ.mapModality f)
      | .box i ψ => .box (f i) (ψ.mapModality f) := by cases φ <;> rfl

@[simp, grind =] theorem mapModality_bot (f : I₁ → I₂) :
    (Formula.bot : Formula I₁ P).mapModality f = .bot := rfl

@[simp, grind =] theorem mapModality_var (f : I₁ → I₂) (p : P) :
    (Formula.var p : Formula I₁ P).mapModality f = .var p := rfl

@[simp, grind =] theorem mapModality_neg (f : I₁ → I₂) (φ : Formula I₁ P) :
    φ.neg.mapModality f = (φ.mapModality f).neg := rfl

@[simp, grind =] theorem mapModality_and (f : I₁ → I₂) (φ ψ : Formula I₁ P) :
    (φ.and ψ).mapModality f = (φ.mapModality f).and (ψ.mapModality f) := rfl

@[simp, grind =] theorem mapModality_box (f : I₁ → I₂) (i : I₁) (φ : Formula I₁ P) :
    (Formula.box i φ).mapModality f = .box (f i) (φ.mapModality f) := rfl

@[simp, grind =] theorem mapModality_top (f : I₁ → I₂) :
    (Formula.top : Formula I₁ P).mapModality f = .top := rfl

@[simp, grind =] theorem mapModality_or (f : I₁ → I₂) (φ ψ : Formula I₁ P) :
    (φ.or ψ).mapModality f = (φ.mapModality f).or (ψ.mapModality f) := rfl

@[simp, grind =] theorem mapModality_imp (f : I₁ → I₂) (φ ψ : Formula I₁ P) :
    (φ.imp ψ).mapModality f = (φ.mapModality f).imp (ψ.mapModality f) := rfl

@[simp, grind =] theorem mapModality_iff (f : I₁ → I₂) (φ ψ : Formula I₁ P) :
    (φ.iff ψ).mapModality f = (φ.mapModality f).iff (ψ.mapModality f) := rfl

@[simp, grind =] theorem mapModality_dia (f : I₁ → I₂) (i : I₁) (φ : Formula I₁ P) :
    (Formula.dia i φ).mapModality f = .dia (f i) (φ.mapModality f) := rfl

/-- Relabelling modalities along the identity map fixes every formula. -/
@[simp, grind =] theorem mapModality_id (φ : Formula I P) : φ.mapModality id = φ := by
  induction φ with
  | bot | var _ => rfl
  | neg _ ih | box _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Functoriality of `Formula.mapModality` under function composition. -/
@[simp, grind =] theorem mapModality_comp (g : I₂ → I₃) (f : I₁ → I₂) (φ : Formula I₁ P) :
    φ.mapModality (g ∘ f) = (φ.mapModality f).mapModality g := by
  induction φ with
  | bot | var _ => rfl
  | neg _ ih | box _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Simultaneous uniform substitution `φ.subst σ` replacing each variable `p : P` by `σ p`. -/
def subst (σ : P → Formula I P') : Formula I P → Formula I P'
  | .bot => .bot
  | .var p => σ p
  | .neg φ => .neg (subst σ φ)
  | .and φ ψ => .and (subst σ φ) (subst σ ψ)
  | .box i φ => .box i (subst σ φ)

lemma subst_def (σ : P → Formula I P') (φ : Formula I P) :
    φ.subst σ = match φ with
      | .bot => .bot | .var p => σ p | .neg ψ => .neg (ψ.subst σ)
      | .and ψ χ => .and (ψ.subst σ) (χ.subst σ)
      | .box i ψ => .box i (ψ.subst σ) := by cases φ <;> rfl

@[simp, grind =] theorem subst_bot (σ : P → Formula I P') :
    (Formula.bot : Formula I P).subst σ = .bot := rfl

@[simp, grind =] theorem subst_var_apply (σ : P → Formula I P') (p : P) :
    (Formula.var p : Formula I P).subst σ = σ p := rfl

@[simp, grind =] theorem subst_neg (σ : P → Formula I P') (φ : Formula I P) :
    φ.neg.subst σ = (φ.subst σ).neg := rfl

@[simp, grind =] theorem subst_and (σ : P → Formula I P') (φ ψ : Formula I P) :
    (φ.and ψ).subst σ = (φ.subst σ).and (ψ.subst σ) := rfl

@[simp, grind =] theorem subst_box (σ : P → Formula I P') (i : I) (φ : Formula I P) :
    (Formula.box i φ).subst σ = .box i (φ.subst σ) := rfl

@[simp, grind =] theorem subst_top (σ : P → Formula I P') :
    (Formula.top : Formula I P).subst σ = .top := rfl

@[simp, grind =] theorem subst_or (σ : P → Formula I P') (φ ψ : Formula I P) :
    (φ.or ψ).subst σ = (φ.subst σ).or (ψ.subst σ) := rfl

@[simp, grind =] theorem subst_imp (σ : P → Formula I P') (φ ψ : Formula I P) :
    (φ.imp ψ).subst σ = (φ.subst σ).imp (ψ.subst σ) := rfl

@[simp, grind =] theorem subst_iff (σ : P → Formula I P') (φ ψ : Formula I P) :
    (φ.iff ψ).subst σ = (φ.subst σ).iff (ψ.subst σ) := rfl

@[simp, grind =] theorem subst_dia (σ : P → Formula I P') (i : I) (φ : Formula I P) :
    (Formula.dia i φ).subst σ = .dia i (φ.subst σ) := rfl

/-- Substituting every variable by itself fixes every formula. -/
@[simp, grind =] theorem subst_var (φ : Formula I P) : φ.subst Formula.var = φ := by
  induction φ with
  | bot | var _ => rfl
  | neg _ ih | box _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Associativity of simultaneous uniform substitution. -/
@[simp, grind =] theorem subst_comp (τ : P' → Formula I P'') (σ : P → Formula I P')
    (φ : Formula I P) : (φ.subst σ).subst τ = φ.subst (fun p ↦ (σ p).subst τ) := by
  induction φ with
  | bot | var _ => rfl
  | neg _ ih | box _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Modality relabelling commutes with simultaneous uniform substitution. -/
theorem mapModality_subst (f : I₁ → I₂) (σ : P → Formula I₁ P') (φ : Formula I₁ P) :
    (φ.subst σ).mapModality f = (φ.mapModality f).subst (fun p ↦ (σ p).mapModality f) := by
  induction φ with
  | bot | var _ => rfl
  | neg _ ih | box _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Single-variable uniform substitution `φ[p := ψ]` replacing `p` by `ψ` and fixing all other
variables. -/
noncomputable def substSingle (φ : Formula I P) (p : P) (ψ : Formula I P) : Formula I P := by
  classical
  exact φ.subst (fun q ↦ if q = p then ψ else .var q)

lemma substSingle_def (φ : Formula I P) (p : P) (ψ : Formula I P) :
    φ.substSingle p ψ = @Formula.subst I P P
      (fun q ↦ @ite (Formula I P) (q = p) (Classical.propDecidable (q = p)) ψ (.var q)) φ := rfl

@[simp, grind =] theorem substSingle_bot (p : P) (ψ : Formula I P) :
    (Formula.bot : Formula I P).substSingle p ψ = .bot := rfl

@[simp, grind =] theorem substSingle_var_self (p : P) (ψ : Formula I P) :
    (Formula.var p : Formula I P).substSingle p ψ = ψ := by classical simp [substSingle]

@[simp] theorem substSingle_var_ne {p q : P} (h : q ≠ p) (ψ : Formula I P) :
    (Formula.var q : Formula I P).substSingle p ψ = .var q := by classical simp [substSingle, h]

@[simp, grind =] theorem substSingle_neg (φ : Formula I P) (p : P) (ψ : Formula I P) :
    φ.neg.substSingle p ψ = (φ.substSingle p ψ).neg := rfl

@[simp, grind =] theorem substSingle_and (φ₁ φ₂ : Formula I P) (p : P) (ψ : Formula I P) :
    (φ₁.and φ₂).substSingle p ψ = (φ₁.substSingle p ψ).and (φ₂.substSingle p ψ) := rfl

@[simp, grind =] theorem substSingle_box (i : I) (φ : Formula I P) (p : P) (ψ : Formula I P) :
    (Formula.box i φ).substSingle p ψ = .box i (φ.substSingle p ψ) := rfl

@[simp, grind =] theorem substSingle_top (p : P) (ψ : Formula I P) :
    (Formula.top : Formula I P).substSingle p ψ = .top := rfl

@[simp, grind =] theorem substSingle_or (φ₁ φ₂ : Formula I P) (p : P) (ψ : Formula I P) :
    (φ₁.or φ₂).substSingle p ψ = (φ₁.substSingle p ψ).or (φ₂.substSingle p ψ) := rfl

@[simp, grind =] theorem substSingle_imp (φ₁ φ₂ : Formula I P) (p : P) (ψ : Formula I P) :
    (φ₁.imp φ₂).substSingle p ψ = (φ₁.substSingle p ψ).imp (φ₂.substSingle p ψ) := rfl

@[simp, grind =] theorem substSingle_iff (φ₁ φ₂ : Formula I P) (p : P) (ψ : Formula I P) :
    (φ₁.iff φ₂).substSingle p ψ = (φ₁.substSingle p ψ).iff (φ₂.substSingle p ψ) := rfl

@[simp, grind =] theorem substSingle_dia (i : I) (φ : Formula I P) (p : P) (ψ : Formula I P) :
    (Formula.dia i φ).substSingle p ψ = .dia i (φ.substSingle p ψ) := rfl

end Operations

/-- Modal operator nesting depth $\mathrm{md}(\varphi) \in \mathbb{N}$ of a multimodal formula. -/
@[simp, grind =]
def modalDepth : Formula I P → ℕ
  | .bot => 0
  | .var _ => 0
  | .neg φ => φ.modalDepth
  | .and φ ψ => max φ.modalDepth ψ.modalDepth
  | .box _ φ => φ.modalDepth + 1

lemma modalDepth_def (φ : Formula I P) :
    φ.modalDepth = match φ with
      | .bot => 0 | .var _ => 0 | .neg ψ => ψ.modalDepth
      | .and ψ χ => max ψ.modalDepth χ.modalDepth | .box _ ψ => ψ.modalDepth + 1 := by
  cases φ <;> rfl

@[simp, grind =] theorem modalDepth_top : (Formula.top : Formula I P).modalDepth = 0 := rfl

@[simp, grind =] theorem modalDepth_or (φ ψ : Formula I P) :
    (φ.or ψ).modalDepth = max φ.modalDepth ψ.modalDepth := rfl

@[simp, grind =] theorem modalDepth_imp (φ ψ : Formula I P) :
    (φ.imp ψ).modalDepth = max φ.modalDepth ψ.modalDepth := rfl

@[simp, grind =] theorem modalDepth_iff (φ ψ : Formula I P) :
    (φ.iff ψ).modalDepth = max φ.modalDepth ψ.modalDepth := by simp [iff_def, max_comm]

@[simp, grind =] theorem modalDepth_dia (i : I) (φ : Formula I P) :
    (Formula.dia i φ).modalDepth = φ.modalDepth + 1 := rfl

/-- Finite recursive subformula list $\mathrm{subf}(\varphi)$ of a multimodal formula $\varphi$. -/
@[simp, grind =]
def subformulaList : Formula I P → List (Formula I P)
  | .bot => [.bot]
  | .var p => [.var p]
  | .neg φ => (.neg φ) :: φ.subformulaList
  | .and φ ψ => (.and φ ψ) :: (φ.subformulaList ++ ψ.subformulaList)
  | .box i φ => (.box i φ) :: φ.subformulaList

lemma subformulaList_def (φ : Formula I P) :
    φ.subformulaList = match φ with
      | .bot => [.bot] | .var p => [.var p]
      | .neg ψ => (.neg ψ) :: ψ.subformulaList
      | .and ψ χ => (.and ψ χ) :: (ψ.subformulaList ++ χ.subformulaList)
      | .box i ψ => (.box i ψ) :: ψ.subformulaList := by cases φ <;> rfl

/-- Every multimodal formula $\varphi$ belongs to `φ.subformulaList`. -/
theorem self_mem_subformulaList (φ : Formula I P) : φ ∈ φ.subformulaList := by cases φ <;> simp

/-- A set $S$ of multimodal formulas is *subformula-closed* if membership of any compound formula
in $S$ implies membership of its immediate subformulas in $S$. -/
def IsSubformulaClosed (S : Set (Formula I P)) : Prop :=
  (∀ φ : Formula I P, φ.neg ∈ S → φ ∈ S) ∧
    (∀ φ ψ : Formula I P, φ.and ψ ∈ S → φ ∈ S ∧ ψ ∈ S) ∧
    (∀ (i : I) (φ : Formula I P), Formula.box i φ ∈ S → φ ∈ S)

lemma isSubformulaClosed_def (S : Set (Formula I P)) :
    IsSubformulaClosed S =
      ((∀ φ : Formula I P, φ.neg ∈ S → φ ∈ S) ∧
        (∀ φ ψ : Formula I P, φ.and ψ ∈ S → φ ∈ S ∧ ψ ∈ S) ∧
        (∀ (i : I) (φ : Formula I P), Formula.box i φ ∈ S → φ ∈ S)) := rfl

@[simp, grind =] theorem isSubformulaClosed_iff {S : Set (Formula I P)} :
    IsSubformulaClosed S ↔
      (∀ φ : Formula I P, φ.neg ∈ S → φ ∈ S) ∧
        (∀ φ ψ : Formula I P, φ.and ψ ∈ S → φ ∈ S ∧ ψ ∈ S) ∧
        (∀ (i : I) (φ : Formula I P), Formula.box i φ ∈ S → φ ∈ S) := Iff.rfl

/-- A subformula-closed set containing $\neg \varphi$ contains $\varphi$. -/
lemma IsSubformulaClosed.of_neg {S : Set (Formula I P)} (hS : IsSubformulaClosed S)
    {φ : Formula I P} (h : φ.neg ∈ S) : φ ∈ S := hS.1 φ h

/-- A subformula-closed set containing $\varphi \land \psi$ contains $\varphi$. -/
lemma IsSubformulaClosed.and_left {S : Set (Formula I P)} (hS : IsSubformulaClosed S)
    {φ ψ : Formula I P} (h : φ.and ψ ∈ S) : φ ∈ S := (hS.2.1 φ ψ h).1

/-- A subformula-closed set containing $\varphi \land \psi$ contains $\psi$. -/
lemma IsSubformulaClosed.and_right {S : Set (Formula I P)} (hS : IsSubformulaClosed S)
    {φ ψ : Formula I P} (h : φ.and ψ ∈ S) : ψ ∈ S := (hS.2.1 φ ψ h).2

/-- A subformula-closed set containing $\Box_i \varphi$ contains $\varphi$. -/
lemma IsSubformulaClosed.of_box {S : Set (Formula I P)} (hS : IsSubformulaClosed S)
    {i : I} {φ : Formula I P} (h : Formula.box i φ ∈ S) : φ ∈ S := hS.2.2 i φ h

private lemma subformulaList_subset_of_mem {φ χ : Formula I P}
    (h : χ ∈ φ.subformulaList) : χ.subformulaList ⊆ φ.subformulaList := by
  induction φ with
  | bot | var _ => simp only [subformulaList, List.mem_singleton] at h; exact h ▸ .refl _
  | neg ψ ih | box _ ψ ih =>
    exact (List.mem_cons.mp h).elim (fun e ↦ e ▸ .refl _)
      fun hψ _ hθ ↦ List.mem_cons_of_mem _ (ih hψ hθ)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rcases List.mem_cons.mp h with rfl | hmem
    · exact .refl _
    · exact (List.mem_append.mp hmem).elim
        (fun h₁ _ hθ ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (ih₁ h₁ hθ)))
        (fun h₂ _ hθ ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (ih₂ h₂ hθ)))

/-- The set of entries of `φ.subformulaList` is subformula-closed for every formula $\varphi$. -/
theorem isSubformulaClosed_setOf_mem_subformulaList (φ : Formula I P) :
    IsSubformulaClosed {ψ : Formula I P | ψ ∈ φ.subformulaList} :=
  ⟨fun ψ h ↦ subformulaList_subset_of_mem h (List.mem_cons_of_mem _ ψ.self_mem_subformulaList),
    fun ψ₁ ψ₂ h ↦
      ⟨subformulaList_subset_of_mem h
          (List.mem_cons_of_mem _ (List.mem_append_left _ ψ₁.self_mem_subformulaList)),
        subformulaList_subset_of_mem h
          (List.mem_cons_of_mem _ (List.mem_append_right _ ψ₂.self_mem_subformulaList))⟩,
    fun _ ψ h ↦ subformulaList_subset_of_mem h (List.mem_cons_of_mem _ ψ.self_mem_subformulaList)⟩

/-- The set of entries of `φ.subformulaList` is finite for every formula $\varphi$. -/
theorem finite_setOf_mem_subformulaList (φ : Formula I P) :
    {ψ : Formula I P | ψ ∈ φ.subformulaList}.Finite := φ.subformulaList.finite_toSet

/-- The union of two subformula-closed sets of formulas is subformula-closed. -/
theorem IsSubformulaClosed.union {S₁ S₂ : Set (Formula I P)}
    (h₁ : IsSubformulaClosed S₁) (h₂ : IsSubformulaClosed S₂) :
    IsSubformulaClosed (S₁ ∪ S₂) :=
  ⟨fun _ h ↦ h.elim (fun h' ↦ Or.inl (h₁.of_neg h')) (fun h' ↦ Or.inr (h₂.of_neg h')),
    fun _ _ h ↦ h.elim (fun h' ↦ ⟨Or.inl (h₁.and_left h'), Or.inl (h₁.and_right h')⟩)
      (fun h' ↦ ⟨Or.inr (h₂.and_left h'), Or.inr (h₂.and_right h')⟩),
    fun _ _ h ↦ h.elim (fun h' ↦ Or.inl (h₁.of_box h')) (fun h' ↦ Or.inr (h₂.of_box h'))⟩

/-! ### Classical Propositional Evaluation and Tautologies -/

/-- Classical propositional evaluation of a multimodal formula under an assignment
`v : Formula I P → Prop`, treating atoms and boxed formulas as opaque propositional letters. -/
def propEval (v : Formula I P → Prop) : Formula I P → Prop
  | .bot => False
  | .var p => v (.var p)
  | .neg φ => ¬ propEval v φ
  | .and φ ψ => propEval v φ ∧ propEval v ψ
  | .box i φ => v (.box i φ)

lemma propEval_def (v : Formula I P → Prop) (φ : Formula I P) :
    propEval v φ = match φ with
      | .bot => False | .var p => v (.var p) | .neg ψ => ¬ propEval v ψ
      | .and ψ χ => propEval v ψ ∧ propEval v χ | .box i ψ => v (.box i ψ) := by
  cases φ <;> rfl

@[simp, grind =] theorem propEval_bot (v : Formula I P → Prop) :
    propEval v (.bot : Formula I P) ↔ False := Iff.rfl

@[simp, grind =] theorem propEval_var (v : Formula I P → Prop) (p : P) :
    propEval v (.var p : Formula I P) ↔ v (.var p) := Iff.rfl

@[simp, grind =] theorem propEval_neg (v : Formula I P → Prop) (φ : Formula I P) :
    propEval v φ.neg ↔ ¬ propEval v φ := Iff.rfl

@[simp, grind =] theorem propEval_and (v : Formula I P → Prop) (φ ψ : Formula I P) :
    propEval v (φ.and ψ) ↔ propEval v φ ∧ propEval v ψ := Iff.rfl

@[simp, grind =] theorem propEval_box (v : Formula I P → Prop) (i : I) (φ : Formula I P) :
    propEval v (.box i φ) ↔ v (.box i φ) := Iff.rfl

@[simp, grind =] theorem propEval_top (v : Formula I P → Prop) :
    propEval v (.top : Formula I P) ↔ True := by simp [top_def]

@[simp, grind =] theorem propEval_or (v : Formula I P → Prop) (φ ψ : Formula I P) :
    propEval v (φ.or ψ) ↔ propEval v φ ∨ propEval v ψ := by
  classical simp [or_def, imp_iff_not_or]

@[simp, grind =] theorem propEval_imp (v : Formula I P → Prop) (φ ψ : Formula I P) :
    propEval v (φ.imp ψ) ↔ (propEval v φ → propEval v ψ) := by
  classical simp [imp_def, imp_iff_not_or]

@[simp, grind =] theorem propEval_iff (v : Formula I P → Prop) (φ ψ : Formula I P) :
    propEval v (φ.iff ψ) ↔ (propEval v φ ↔ propEval v ψ) := by
  simp [iff_def, iff_iff_implies_and_implies]

@[simp, grind =] theorem propEval_dia (v : Formula I P → Prop) (i : I) (φ : Formula I P) :
    propEval v (.dia i φ) ↔ ¬ v (.box i φ.neg) := Iff.rfl

/-- A multimodal formula $\varphi$ is a *classical propositional tautology* if `propEval v φ`
holds for every assignment `v : Formula I P → Prop`. -/
def IsPropositionalTautology (φ : Formula I P) : Prop :=
  ∀ v : Formula I P → Prop, propEval v φ

lemma isPropositionalTautology_def (φ : Formula I P) :
    IsPropositionalTautology φ = ∀ v : Formula I P → Prop, propEval v φ := rfl

@[simp, grind =] theorem isPropositionalTautology_iff {φ : Formula I P} :
    IsPropositionalTautology φ ↔ ∀ v : Formula I P → Prop, propEval v φ := Iff.rfl

private lemma propEval_subst {P' : Type*} (v : Formula I P' → Prop)
    (σ : P → Formula I P') (φ : Formula I P) :
    propEval v (φ.subst σ) ↔ propEval (fun ψ ↦ propEval v (ψ.subst σ)) φ := by
  induction φ with
  | bot | var _ | box _ _ => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Classical propositional tautologies are closed under simultaneous uniform substitution. -/
theorem IsPropositionalTautology.subst {P' : Type*} {φ : Formula I P}
    (hφ : IsPropositionalTautology φ) (σ : P → Formula I P') :
    IsPropositionalTautology (φ.subst σ) := fun v ↦
  (propEval_subst v σ φ).mpr (hφ fun ψ ↦ propEval v (ψ.subst σ))

private lemma propEval_mapModality {I₁ I₂ : Type*} (v : Formula I₂ P → Prop)
    (f : I₁ → I₂) (φ : Formula I₁ P) :
    propEval v (φ.mapModality f) ↔ propEval (fun ψ ↦ v (ψ.mapModality f)) φ := by
  induction φ with
  | bot | var _ | box _ _ => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Classical propositional tautologies are preserved by arbitrary modality relabelling. -/
theorem IsPropositionalTautology.mapModality {I₁ I₂ : Type*} {φ : Formula I₁ P}
    (hφ : IsPropositionalTautology φ) (f : I₁ → I₂) :
    IsPropositionalTautology (φ.mapModality f) := fun v ↦
  (propEval_mapModality v f φ).mpr (hφ fun ψ ↦ v (ψ.mapModality f))

/-- Modus ponens preserves classical propositional tautologies. -/
theorem IsPropositionalTautology.mp {φ ψ : Formula I P}
    (hφ : IsPropositionalTautology φ) (himp : IsPropositionalTautology (φ.imp ψ)) :
    IsPropositionalTautology ψ := fun v ↦ (propEval_imp v φ ψ).mp (himp v) (hφ v)

/-! ### Standard Modal Axiom Schemas -/

/-- Distribution axiom $\mathrm{K}_i(\varphi, \psi) := \Box_i(\varphi \to \psi) \to
(\Box_i \varphi \to \Box_i \psi)$. -/
def axiomK (i : I) (φ ψ : Formula I P) : Formula I P :=
  (box i (φ.imp ψ)).imp ((box i φ).imp (box i ψ))

lemma axiomK_def (i : I) (φ ψ : Formula I P) :
    axiomK i φ ψ = (box i (φ.imp ψ)).imp ((box i φ).imp (box i ψ)) := rfl

/-- Reflexivity axiom $\mathrm{T}_i(\varphi) := \Box_i \varphi \to \varphi$. -/
def axiomT (i : I) (φ : Formula I P) : Formula I P := (box i φ).imp φ

lemma axiomT_def (i : I) (φ : Formula I P) : axiomT i φ = (box i φ).imp φ := rfl

/-- Seriality axiom $\mathrm{D}_i(\varphi) := \Box_i \varphi \to \Diamond_i \varphi$. -/
def axiomD (i : I) (φ : Formula I P) : Formula I P := (box i φ).imp (dia i φ)

lemma axiomD_def (i : I) (φ : Formula I P) : axiomD i φ = (box i φ).imp (dia i φ) := rfl

/-- Transitivity axiom $4_i(\varphi) := \Box_i \varphi \to \Box_i \Box_i \varphi$. -/
def axiomFour (i : I) (φ : Formula I P) : Formula I P := (box i φ).imp (box i (box i φ))

lemma axiomFour_def (i : I) (φ : Formula I P) :
    axiomFour i φ = (box i φ).imp (box i (box i φ)) := rfl

/-- Subsumption interaction axiom $\mathrm{sub}_{i_0, i_1, i_2}(\varphi) :=
\Box_{i_0} \varphi \to (\Box_{i_1} \varphi \land \Box_{i_2} \varphi)$. -/
def axiomSub (i₀ i₁ i₂ : I) (φ : Formula I P) : Formula I P :=
  (box i₀ φ).imp ((box i₁ φ).and (box i₂ φ))

lemma axiomSub_def (i₀ i₁ i₂ : I) (φ : Formula I P) :
    axiomSub i₀ i₁ i₂ φ = (box i₀ φ).imp ((box i₁ φ).and (box i₂ φ)) := rfl

/-- Mixing interaction axiom $\mathrm{mix}_{i_0, i_1, i_2}(\varphi) :=
\Box_{i_0} \varphi \to (\Box_{i_1} \Box_{i_2} \varphi \land \Box_{i_2} \Box_{i_1} \varphi)$. -/
def axiomMix (i₀ i₁ i₂ : I) (φ : Formula I P) : Formula I P :=
  (box i₀ φ).imp ((box i₁ (box i₂ φ)).and (box i₂ (box i₁ φ)))

lemma axiomMix_def (i₀ i₁ i₂ : I) (φ : Formula I P) :
    axiomMix i₀ i₁ i₂ φ = (box i₀ φ).imp ((box i₁ (box i₂ φ)).and (box i₂ (box i₁ φ))) := rfl

/-- Commutativity interaction axiom $\mathrm{com}_{i_1, i_2}(\varphi) :=
\Box_{i_1} \Box_{i_2} \varphi \leftrightarrow \Box_{i_2} \Box_{i_1} \varphi$. -/
def axiomCom (i₁ i₂ : I) (φ : Formula I P) : Formula I P :=
  (box i₁ (box i₂ φ)).iff (box i₂ (box i₁ φ))

lemma axiomCom_def (i₁ i₂ : I) (φ : Formula I P) :
    axiomCom i₁ i₂ φ = (box i₁ (box i₂ φ)).iff (box i₂ (box i₁ φ)) := rfl

/-- Church–Rosser confluence axiom $\mathrm{chr}_{i_1, i_2}(\varphi) :=
\Diamond_{i_1} \Box_{i_2} \varphi \to \Box_{i_2} \Diamond_{i_1} \varphi$. -/
def axiomChr (i₁ i₂ : I) (φ : Formula I P) : Formula I P :=
  (dia i₁ (box i₂ φ)).imp (box i₂ (dia i₁ φ))

lemma axiomChr_def (i₁ i₂ : I) (φ : Formula I P) :
    axiomChr i₁ i₂ φ = (dia i₁ (box i₂ φ)).imp (box i₂ (dia i₁ φ)) := rfl

section AxiomCommutation

variable {I₁ I₂ : Type*} {P' : Type*}

@[simp, grind =] theorem subst_axiomK (σ : P → Formula I P') (i : I) (φ ψ : Formula I P) :
    (axiomK i φ ψ).subst σ = axiomK i (φ.subst σ) (ψ.subst σ) := rfl

@[simp, grind =] theorem subst_axiomT (σ : P → Formula I P') (i : I) (φ : Formula I P) :
    (axiomT i φ).subst σ = axiomT i (φ.subst σ) := rfl

@[simp, grind =] theorem subst_axiomD (σ : P → Formula I P') (i : I) (φ : Formula I P) :
    (axiomD i φ).subst σ = axiomD i (φ.subst σ) := rfl

@[simp, grind =] theorem subst_axiomFour (σ : P → Formula I P') (i : I) (φ : Formula I P) :
    (axiomFour i φ).subst σ = axiomFour i (φ.subst σ) := rfl

@[simp, grind =] theorem subst_axiomSub (σ : P → Formula I P') (i₀ i₁ i₂ : I) (φ : Formula I P) :
    (axiomSub i₀ i₁ i₂ φ).subst σ = axiomSub i₀ i₁ i₂ (φ.subst σ) := rfl

@[simp, grind =] theorem subst_axiomMix (σ : P → Formula I P') (i₀ i₁ i₂ : I) (φ : Formula I P) :
    (axiomMix i₀ i₁ i₂ φ).subst σ = axiomMix i₀ i₁ i₂ (φ.subst σ) := rfl

@[simp, grind =] theorem subst_axiomCom (σ : P → Formula I P') (i₁ i₂ : I) (φ : Formula I P) :
    (axiomCom i₁ i₂ φ).subst σ = axiomCom i₁ i₂ (φ.subst σ) := rfl

@[simp, grind =] theorem subst_axiomChr (σ : P → Formula I P') (i₁ i₂ : I) (φ : Formula I P) :
    (axiomChr i₁ i₂ φ).subst σ = axiomChr i₁ i₂ (φ.subst σ) := rfl

@[simp, grind =] theorem mapModality_axiomK (f : I₁ → I₂) (i : I₁) (φ ψ : Formula I₁ P) :
    (axiomK i φ ψ).mapModality f = axiomK (f i) (φ.mapModality f) (ψ.mapModality f) := rfl

@[simp, grind =] theorem mapModality_axiomT (f : I₁ → I₂) (i : I₁) (φ : Formula I₁ P) :
    (axiomT i φ).mapModality f = axiomT (f i) (φ.mapModality f) := rfl

@[simp, grind =] theorem mapModality_axiomD (f : I₁ → I₂) (i : I₁) (φ : Formula I₁ P) :
    (axiomD i φ).mapModality f = axiomD (f i) (φ.mapModality f) := rfl

@[simp, grind =] theorem mapModality_axiomFour (f : I₁ → I₂) (i : I₁) (φ : Formula I₁ P) :
    (axiomFour i φ).mapModality f = axiomFour (f i) (φ.mapModality f) := rfl

@[simp, grind =] theorem mapModality_axiomSub (f : I₁ → I₂) (i₀ i₁ i₂ : I₁) (φ : Formula I₁ P) :
    (axiomSub i₀ i₁ i₂ φ).mapModality f =
      axiomSub (f i₀) (f i₁) (f i₂) (φ.mapModality f) := rfl

@[simp, grind =] theorem mapModality_axiomMix (f : I₁ → I₂) (i₀ i₁ i₂ : I₁) (φ : Formula I₁ P) :
    (axiomMix i₀ i₁ i₂ φ).mapModality f =
      axiomMix (f i₀) (f i₁) (f i₂) (φ.mapModality f) := rfl

@[simp, grind =] theorem mapModality_axiomCom (f : I₁ → I₂) (i₁ i₂ : I₁) (φ : Formula I₁ P) :
    (axiomCom i₁ i₂ φ).mapModality f = axiomCom (f i₁) (f i₂) (φ.mapModality f) := rfl

@[simp, grind =] theorem mapModality_axiomChr (f : I₁ → I₂) (i₁ i₂ : I₁) (φ : Formula I₁ P) :
    (axiomChr i₁ i₂ φ).mapModality f = axiomChr (f i₁) (f i₂) (φ.mapModality f) := rfl

end AxiomCommutation

/-- Non-tautology witness: for every modality index `i : I` and variable `p : P`, the reflexivity
axiom $\Box_i p \to p$ is not a classical propositional tautology. -/
theorem exists_not_isPropositionalTautology_axiomT (i : I) (p : P) :
    ¬ IsPropositionalTautology (axiomT i (.var p)) := by
  intro h
  have hv := h (fun ψ ↦ ψ = .box i (.var p))
  simp [axiomT_def] at hv

end Formula

end Syntax

section NormalLogics

/-! ### Normal Multimodal Logics and Closure Operator -/

variable {I : Type u} {P : Type v}

/-- A set $\Lambda \subseteq \mathrm{Formula}\;I\;P$ is a *normal multimodal logic* if it contains
all classical propositional tautologies and distribution axioms $\mathrm{K}_i$, and is closed under
modus ponens, necessitation for every $i \in I$, and simultaneous uniform substitution. -/
structure IsNormalLogic (Λ : Set (Formula I P)) : Prop where
  /-- Every classical propositional tautology belongs to $\Lambda$. -/
  taut : ∀ φ : Formula I P, φ.IsPropositionalTautology → φ ∈ Λ
  /-- Every distribution axiom $\mathrm{K}_i(\varphi, \psi)$ belongs to $\Lambda$. -/
  k_axiom : ∀ (i : I) (φ ψ : Formula I P), Formula.axiomK i φ ψ ∈ Λ
  /-- Closure under modus ponens. -/
  mp : ∀ {φ ψ : Formula I P}, φ ∈ Λ → φ.imp ψ ∈ Λ → ψ ∈ Λ
  /-- Closure under necessitation for every modality $i \in I$. -/
  nec : ∀ (i : I) {φ : Formula I P}, φ ∈ Λ → Formula.box i φ ∈ Λ
  /-- Closure under simultaneous uniform substitution. -/
  subst_closed : ∀ {φ : Formula I P}, φ ∈ Λ → ∀ σ : P → Formula I P, φ.subst σ ∈ Λ

namespace IsNormalLogic

/-- Any normal multimodal logic is closed under single-variable uniform substitution. -/
theorem substSingle_mem {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ) {φ : Formula I P}
    (hφ : φ ∈ Λ) (p : P) (ψ : Formula I P) : φ.substSingle p ψ ∈ Λ :=
  hΛ.subst_closed hφ _

private def varsOf [DecidableEq P] : Formula I P → Finset P
  | .bot => ∅
  | .var p => {p}
  | .neg φ => varsOf φ
  | .and φ ψ => varsOf φ ∪ varsOf ψ
  | .box _ φ => varsOf φ

private lemma subst_congr_of_varsOf [DecidableEq P] {σ₁ σ₂ : P → Formula I P}
    {φ : Formula I P} (h : ∀ p ∈ varsOf φ, σ₁ p = σ₂ p) :
    φ.subst σ₁ = φ.subst σ₂ := by
  induction φ with
  | bot => rfl
  | var p => exact h p (Finset.mem_singleton_self p)
  | neg ψ ih => exact congrArg Formula.neg (ih h)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    exact congrArg₂ Formula.and
      (ih₁ fun p hp ↦ h p (Finset.mem_union_left _ hp))
      (ih₂ fun p hp ↦ h p (Finset.mem_union_right _ hp))
  | box i ψ ih => exact congrArg (Formula.box i) (ih h)

private lemma substSingle_seq_apply [DecidableEq P] {Λ : Set (Formula I P)}
    (hsub : ∀ {φ : Formula I P}, φ ∈ Λ → ∀ (p : P) (ψ : Formula I P), φ.substSingle p ψ ∈ Λ)
    (pairs : List (P × Formula I P)) (σ : P → Formula I P)
    (hnd : (pairs.map Prod.fst).Nodup)
    (hfresh : ∀ (x : P × Formula I P), x ∈ pairs → ∀ (y : P × Formula I P), y ∈ pairs →
      x.1 ∉ varsOf y.2)
    (hσ : ∀ x ∈ pairs, σ x.1 = x.2) {φ : Formula I P} (hφ : φ ∈ Λ) :
    ∃ χ ∈ Λ, χ = φ.subst (fun q ↦ if q ∈ pairs.map Prod.fst then σ q else .var q) := by
  induction pairs generalizing φ with
  | nil => exact ⟨φ, hφ, by simp⟩
  | cons hd tl ih =>
    rcases hd with ⟨p, ψ⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hp_eq : σ p = ψ := hσ (p, ψ) List.mem_cons_self
    obtain ⟨χ, hχ_mem, hχ_eq⟩ := ih hnd.2
      (fun x hx y hy ↦ hfresh x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      (fun x hx ↦ hσ x (List.mem_cons_of_mem _ hx)) (hsub hφ p ψ)
    refine ⟨χ, hχ_mem, ?_⟩
    rw [hχ_eq, Formula.substSingle_def, Formula.subst_comp]
    apply subst_congr_of_varsOf
    intro q _
    by_cases hqp : q = p
    · subst hqp
      simp only [↓reduceIte, List.map_cons, List.mem_cons, true_or, hp_eq]
      calc
        ψ.subst (fun r ↦ if r ∈ tl.map Prod.fst then σ r else .var r) =
            ψ.subst Formula.var := by
          apply subst_congr_of_varsOf
          intro r hr
          have hr_not : r ∉ tl.map Prod.fst := fun hr_mem ↦ by
            rcases List.mem_map.mp hr_mem with ⟨x, hx, rfl⟩
            exact hfresh x (List.mem_cons_of_mem _ hx) (q, ψ) List.mem_cons_self hr
          simp [hr_not]
        _ = ψ := Formula.subst_var ψ
    · simp only [hqp, ↓reduceIte, Formula.subst_var_apply, List.map_cons, List.mem_cons, false_or]

private lemma exists_fresh_list [Infinite P] (avoid : Finset P) :
    ∀ n : ℕ, ∃ l : List P, l.length = n ∧ l.Nodup ∧ ∀ p ∈ l, p ∉ avoid
  | 0 => ⟨[], rfl, List.nodup_nil, by simp⟩
  | n + 1 => by
    classical
    obtain ⟨l, hlen, hnd, hav⟩ := exists_fresh_list avoid n
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (avoid ∪ l.toFinset)
    simp only [Finset.mem_union, List.mem_toFinset, not_or] at hx
    refine ⟨x :: l, by simp [hlen], List.nodup_cons.mpr ⟨hx.2, hnd⟩, fun p hp ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hx.1
    · exact hav p hp'

private lemma lookup_eq_of_nodup [DecidableEq P] (pairs : List (P × Formula I P))
    (hnd : (pairs.map Prod.fst).Nodup) {x : P × Formula I P} (hx : x ∈ pairs) :
    (match pairs.find? (fun z ↦ decide (z.1 = x.1)) with | some z => z.2 | none => .var x.1) =
      x.2 := by
  cases hfind : pairs.find? (fun z ↦ decide (z.1 = x.1)) with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind x hx
    simp at hfalse
  | some z =>
    have hz_mem : z ∈ pairs := List.mem_of_find?_eq_some hfind
    have hz_eq : z.1 = x.1 := of_decide_eq_true
      (List.find?_some (p := fun w : P × Formula I P ↦ decide (w.1 = x.1)) hfind)
    rcases List.mem_iff_getElem.mp hz_mem with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    have hi' : i < (pairs.map Prod.fst).length := by simpa using hi
    have hj' : j < (pairs.map Prod.fst).length := by simpa using hj
    have hfin : (⟨i, hi'⟩ : Fin (pairs.map Prod.fst).length) = ⟨j, hj'⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd)
        (show (pairs.map Prod.fst)[i]'hi' = (pairs.map Prod.fst)[j]'hj' by simpa using hz_eq)
    have hij : i = j := congrArg Fin.val hfin
    subst hij
    rfl

/-- Over an infinite supply of propositional variables, closure under single-variable uniform
substitution (together with tautologies, $\mathrm{K}_i$, modus ponens, and necessitation) implies
closure under simultaneous uniform substitution, hence `IsNormalLogic`. -/
theorem of_substSingle_closed [Infinite P] {Λ : Set (Formula I P)}
    (htaut : ∀ φ : Formula I P, φ.IsPropositionalTautology → φ ∈ Λ)
    (hk : ∀ (i : I) (φ ψ : Formula I P), Formula.axiomK i φ ψ ∈ Λ)
    (hmp : ∀ {φ ψ : Formula I P}, φ ∈ Λ → φ.imp ψ ∈ Λ → ψ ∈ Λ)
    (hnec : ∀ (i : I) {φ : Formula I P}, φ ∈ Λ → Formula.box i φ ∈ Λ)
    (hsub : ∀ {φ : Formula I P}, φ ∈ Λ → ∀ (p : P) (ψ : Formula I P), φ.substSingle p ψ ∈ Λ) :
    IsNormalLogic Λ := by
  classical
  refine ⟨htaut, hk, hmp, hnec, fun {φ} hφ σ ↦ ?_⟩
  let vs : List P := (varsOf φ).toList
  have hvs_nd : vs.Nodup := (varsOf φ).nodup_toList
  let avoid : Finset P := varsOf φ ∪ (varsOf φ).biUnion (fun p ↦ varsOf (σ p))
  obtain ⟨fs, hlen, hfs_nd, hfs_av⟩ := exists_fresh_list avoid vs.length
  let fsVar : List (Formula I P) := fs.map Formula.var
  let renPairs : List (P × Formula I P) := vs.zip fsVar
  let σ₁ : P → Formula I P := fun p ↦
    match renPairs.find? (fun x ↦ decide (x.1 = p)) with | some x => x.2 | none => .var p
  have hren_fst : renPairs.map Prod.fst = vs :=
    List.map_fst_zip (le_of_eq (show vs.length = fsVar.length by simp [fsVar, hlen]))
  have hren_nd : (renPairs.map Prod.fst).Nodup := hren_fst ▸ hvs_nd
  have hren_fresh : ∀ x ∈ renPairs, ∀ y ∈ renPairs, x.1 ∉ varsOf y.2 := by
    intro x hx y hy hmem
    have hy2 : y.2 ∈ fsVar := by
      have h' : y.2 ∈ renPairs.map Prod.snd := List.mem_map_of_mem hy
      rwa [List.map_snd_zip (le_of_eq (show fsVar.length = vs.length by simp [fsVar, hlen]))] at h'
    rcases List.mem_map.mp hy2 with ⟨f, hf, hfy⟩
    rw [← hfy] at hmem
    have hx1 : x.1 ∈ varsOf φ := by
      have hm : x.1 ∈ renPairs.map Prod.fst := List.mem_map_of_mem hx
      rw [hren_fst] at hm
      exact Finset.mem_toList.mp hm
    exact hfs_av f hf (Finset.mem_union_left _ (Finset.mem_singleton.mp hmem ▸ hx1))
  have hren_σ₁ : ∀ x ∈ renPairs, σ₁ x.1 = x.2 := fun _ hx ↦ lookup_eq_of_nodup renPairs hren_nd hx
  obtain ⟨χ₁, hχ₁_mem, hχ₁_eq⟩ :=
    substSingle_seq_apply hsub renPairs σ₁ hren_nd hren_fresh hren_σ₁ hφ
  let appPairs : List (P × Formula I P) := fs.zip (vs.map σ)
  let σ₂ : P → Formula I P := fun f ↦
    match appPairs.find? (fun x ↦ decide (x.1 = f)) with | some x => x.2 | none => .var f
  have happ_fst : appPairs.map Prod.fst = fs :=
    List.map_fst_zip (le_of_eq (show fs.length = (vs.map σ).length by simp [hlen]))
  have happ_nd : (appPairs.map Prod.fst).Nodup := happ_fst ▸ hfs_nd
  have happ_fresh : ∀ x ∈ appPairs, ∀ y ∈ appPairs, x.1 ∉ varsOf y.2 := by
    intro x hx y hy hmem
    have hx1 : x.1 ∈ fs := happ_fst ▸ List.mem_map_of_mem (f := Prod.fst) hx
    have hy2 : y.2 ∈ vs.map σ := by
      have h' : y.2 ∈ appPairs.map Prod.snd := List.mem_map_of_mem hy
      rwa [List.map_snd_zip (le_of_eq (show (vs.map σ).length = fs.length by simp [hlen]))] at h'
    rcases List.mem_map.mp hy2 with ⟨p, hp, hpy⟩
    rw [← hpy] at hmem
    exact hfs_av x.1 hx1 (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨p, Finset.mem_toList.mp hp, hmem⟩))
  have happ_σ₂ : ∀ x ∈ appPairs, σ₂ x.1 = x.2 := fun _ hx ↦ lookup_eq_of_nodup appPairs happ_nd hx
  obtain ⟨χ₂, hχ₂_mem, hχ₂_eq⟩ :=
    substSingle_seq_apply hsub appPairs σ₂ happ_nd happ_fresh happ_σ₂ hχ₁_mem
  have hχ₂_target : χ₂ = φ.subst σ := by
    rw [hχ₂_eq, hχ₁_eq, Formula.subst_comp]
    apply subst_congr_of_varsOf
    intro p hp
    have hp_vs : p ∈ vs := Finset.mem_toList.mpr hp
    rcases List.mem_iff_getElem.mp hp_vs with ⟨idx, hidx, hp_eq⟩
    have hidx_fs : idx < fs.length := hlen.symm ▸ hidx
    have hren_idx : (vs[idx], Formula.var fs[idx]) ∈ renPairs := by
      have hi : idx < renPairs.length := by simp [renPairs, fsVar, hlen, hidx]
      exact (show renPairs[idx]'hi = (vs[idx], Formula.var fs[idx]) by simp [renPairs, fsVar]) ▸
        List.getElem_mem hi
    have happ_idx : (fs[idx], σ vs[idx]) ∈ appPairs := by
      have hi : idx < appPairs.length := by simp [appPairs, hlen, hidx]
      exact (show appPairs[idx]'hi = (fs[idx], σ vs[idx]) by simp [appPairs]) ▸ List.getElem_mem hi
    have h1 : σ₁ p = .var fs[idx] := hp_eq ▸ hren_σ₁ _ hren_idx
    have h2 : σ₂ fs[idx] = σ p := hp_eq ▸ happ_σ₂ _ happ_idx
    have hp_ren : p ∈ renPairs.map Prod.fst := hren_fst ▸ hp_vs
    have hf_app : fs[idx] ∈ appPairs.map Prod.fst := by
      rw [happ_fst]; exact List.getElem_mem hidx_fs
    simp only [hp_ren, ↓reduceIte, h1, Formula.subst_var_apply, hf_app, h2]
  exact hχ₂_target ▸ hχ₂_mem

/-- If `P` contains two distinct variables `p ≠ q`, then having `axiomK i (var p) (var q) ∈ Λ` for
every `i` together with simultaneous substitution closure implies the full distribution schema. -/
theorem of_axiomK_var {Λ : Set (Formula I P)} {p q : P} (hpq : p ≠ q)
    (htaut : ∀ φ : Formula I P, φ.IsPropositionalTautology → φ ∈ Λ)
    (hk_var : ∀ i : I, Formula.axiomK i (.var p) (.var q) ∈ Λ)
    (hmp : ∀ {φ ψ : Formula I P}, φ ∈ Λ → φ.imp ψ ∈ Λ → ψ ∈ Λ)
    (hnec : ∀ (i : I) {φ : Formula I P}, φ ∈ Λ → Formula.box i φ ∈ Λ)
    (hsub : ∀ {φ : Formula I P}, φ ∈ Λ → ∀ σ : P → Formula I P, φ.subst σ ∈ Λ) :
    IsNormalLogic Λ := by
  classical
  refine ⟨htaut, fun i φ ψ ↦ ?_, hmp, hnec, hsub⟩
  let σ : P → Formula I P := fun r ↦ if r = p then φ else if r = q then ψ else .var r
  have hmem := hsub (hk_var i) σ
  have hqp : q ≠ p := hpq.symm
  simpa [σ, hqp] using hmem

end IsNormalLogic

/-- Inductive characterization of the smallest normal multimodal logic generated by `Γ`. -/
inductive NormalLogicClosure (Γ : Set (Formula I P)) : Formula I P → Prop
  /-- Every generator in $\Gamma$ lies in the closure. -/
  | mem_gen {φ : Formula I P} (h : φ ∈ Γ) : NormalLogicClosure Γ φ
  /-- Every classical propositional tautology lies in the closure. -/
  | taut {φ : Formula I P} (h : φ.IsPropositionalTautology) : NormalLogicClosure Γ φ
  /-- Every distribution axiom $\mathrm{K}_i(\varphi, \psi)$ lies in the closure. -/
  | k_axiom (i : I) (φ ψ : Formula I P) : NormalLogicClosure Γ (Formula.axiomK i φ ψ)
  /-- Closure under modus ponens. -/
  | mp {φ ψ : Formula I P} (hφ : NormalLogicClosure Γ φ)
      (himp : NormalLogicClosure Γ (φ.imp ψ)) : NormalLogicClosure Γ ψ
  /-- Closure under necessitation for every modality $i \in I$. -/
  | nec (i : I) {φ : Formula I P} (hφ : NormalLogicClosure Γ φ) :
      NormalLogicClosure Γ (.box i φ)
  /-- Closure under simultaneous uniform substitution. -/
  | subst {φ : Formula I P} (hφ : NormalLogicClosure Γ φ) (σ : P → Formula I P) :
      NormalLogicClosure Γ (φ.subst σ)

/-- The smallest normal multimodal logic containing `Γ : Set (Formula I P)`. -/
def normalLogicClosure (Γ : Set (Formula I P)) : Set (Formula I P) :=
  {φ : Formula I P | NormalLogicClosure Γ φ}

lemma normalLogicClosure_def (Γ : Set (Formula I P)) :
    normalLogicClosure Γ = {φ : Formula I P | NormalLogicClosure Γ φ} := rfl

@[simp, grind =] theorem mem_normalLogicClosure_iff {Γ : Set (Formula I P)} {φ : Formula I P} :
    φ ∈ normalLogicClosure Γ ↔ NormalLogicClosure Γ φ := Iff.rfl

/-- `normalLogicClosure Γ` is a normal multimodal logic for every generator set `Γ`. -/
theorem isNormalLogic_normalLogicClosure (Γ : Set (Formula I P)) :
    IsNormalLogic (normalLogicClosure Γ) :=
  ⟨fun _ h ↦ .taut h, fun i φ ψ ↦ .k_axiom i φ ψ, fun hφ himp ↦ .mp hφ himp,
    fun i _ hφ ↦ .nec i hφ, fun hφ σ ↦ .subst hφ σ⟩

/-- Every generator set `Γ` is contained in `normalLogicClosure Γ`. -/
theorem subset_normalLogicClosure (Γ : Set (Formula I P)) : Γ ⊆ normalLogicClosure Γ :=
  fun _ h ↦ .mem_gen h

/-- Minimality of `normalLogicClosure Γ` among normal multimodal logics containing `Γ`. -/
theorem normalLogicClosure_minimal {Γ Λ : Set (Formula I P)} (hΓ : Γ ⊆ Λ)
    (hΛ : IsNormalLogic Λ) : normalLogicClosure Γ ⊆ Λ := by
  intro φ hφ
  induction hφ with
  | mem_gen h => exact hΓ h
  | taut h => exact hΛ.taut _ h
  | k_axiom i ψ χ => exact hΛ.k_axiom i ψ χ
  | mp _ _ ihφ ihimp => exact hΛ.mp ihφ ihimp
  | nec i _ ih => exact hΛ.nec i ih
  | subst _ σ ih => exact hΛ.subst_closed ih σ

/-- `normalLogicClosure Γ` equals the intersection of all normal multimodal logics containing
`Γ`. -/
theorem normalLogicClosure_eq_sInter (Γ : Set (Formula I P)) :
    normalLogicClosure Γ = ⋂₀ {Λ : Set (Formula I P) | IsNormalLogic Λ ∧ Γ ⊆ Λ} := by
  ext φ
  refine ⟨fun hφ Λ ⟨hΛ, hΓΛ⟩ ↦ normalLogicClosure_minimal hΓΛ hΛ hφ, fun h ↦ ?_⟩
  exact h (normalLogicClosure Γ)
    ⟨isNormalLogic_normalLogicClosure Γ, subset_normalLogicClosure Γ⟩

/-- Monotonicity of `normalLogicClosure` with respect to set inclusion. -/
theorem normalLogicClosure_mono {Γ₁ Γ₂ : Set (Formula I P)} (h : Γ₁ ⊆ Γ₂) :
    normalLogicClosure Γ₁ ⊆ normalLogicClosure Γ₂ :=
  normalLogicClosure_minimal (h.trans (subset_normalLogicClosure Γ₂))
    (isNormalLogic_normalLogicClosure Γ₂)

/-- Idempotence of `normalLogicClosure`. -/
@[simp] theorem normalLogicClosure_idem (Γ : Set (Formula I P)) :
    normalLogicClosure (normalLogicClosure Γ) = normalLogicClosure Γ :=
  Set.Subset.antisymm
    (normalLogicClosure_minimal Set.Subset.rfl (isNormalLogic_normalLogicClosure Γ))
    (subset_normalLogicClosure _)

/-- Any normal multimodal logic is fixed by `normalLogicClosure`. -/
theorem IsNormalLogic.normalLogicClosure_eq {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ) :
    normalLogicClosure Λ = Λ :=
  Set.Subset.antisymm (normalLogicClosure_minimal Set.Subset.rfl hΛ)
    (subset_normalLogicClosure Λ)

/-- Closing `normalLogicClosure Γ₁ ∪ Γ₂` equals closing `Γ₁ ∪ Γ₂`. -/
@[simp] theorem normalLogicClosure_union_left (Γ₁ Γ₂ : Set (Formula I P)) :
    normalLogicClosure (normalLogicClosure Γ₁ ∪ Γ₂) = normalLogicClosure (Γ₁ ∪ Γ₂) := by
  apply Set.Subset.antisymm
  · refine normalLogicClosure_minimal (Set.union_subset ?_ ?_)
      (isNormalLogic_normalLogicClosure (Γ₁ ∪ Γ₂))
    · exact normalLogicClosure_mono Set.subset_union_left
    · exact Set.subset_union_right.trans (subset_normalLogicClosure (Γ₁ ∪ Γ₂))
  · exact normalLogicClosure_mono
      (Set.union_subset_union_left Γ₂ (subset_normalLogicClosure Γ₁))

/-- Closing `insert φ (normalLogicClosure Γ)` equals closing `insert φ Γ`. -/
@[simp] theorem normalLogicClosure_insert_eq (φ : Formula I P) (Γ : Set (Formula I P)) :
    normalLogicClosure (insert φ (normalLogicClosure Γ)) = normalLogicClosure (insert φ Γ) := by
  have h1 : insert φ (normalLogicClosure Γ) = normalLogicClosure Γ ∪ {φ} := by ext ψ; simp
  have h2 : insert φ Γ = Γ ∪ {φ} := by ext ψ; simp
  rw [h1, h2, normalLogicClosure_union_left]

/-! ### Logic Combinators and Standard Unimodal Logics -/

/-- Minimal normal multimodal logic $\mathbf{K}_I$ over index type $I$ and variable type $P$. -/
def logicK : Set (Formula I P) := normalLogicClosure ∅

lemma logicK_def : (logicK : Set (Formula I P)) = normalLogicClosure ∅ := rfl

/-- `logicK` is a normal multimodal logic. -/
theorem isNormalLogic_logicK : IsNormalLogic (logicK : Set (Formula I P)) :=
  isNormalLogic_normalLogicClosure ∅

/-- `logicK` is contained in every normal multimodal logic. -/
theorem logicK_subset {Λ : Set (Formula I P)} (hΛ : IsNormalLogic Λ) : logicK ⊆ Λ :=
  normalLogicClosure_minimal (Set.empty_subset Λ) hΛ

/-- Extension $\Lambda \oplus \varphi$ of a set of formulas `Λ` by an additional axiom `φ`. -/
def logicAdd (Λ : Set (Formula I P)) (φ : Formula I P) : Set (Formula I P) :=
  normalLogicClosure (insert φ Λ)

lemma logicAdd_def (Λ : Set (Formula I P)) (φ : Formula I P) :
    logicAdd Λ φ = normalLogicClosure (insert φ Λ) := rfl

/-- `logicAdd Λ φ` is a normal multimodal logic. -/
theorem isNormalLogic_logicAdd (Λ : Set (Formula I P)) (φ : Formula I P) :
    IsNormalLogic (logicAdd Λ φ) := isNormalLogic_normalLogicClosure _

/-- Extension $\Lambda \oplus \Gamma$ of a set of formulas `Λ` by an axiom set `Γ`. -/
def logicAddSet (Λ Γ : Set (Formula I P)) : Set (Formula I P) := normalLogicClosure (Λ ∪ Γ)

lemma logicAddSet_def (Λ Γ : Set (Formula I P)) :
    logicAddSet Λ Γ = normalLogicClosure (Λ ∪ Γ) := rfl

/-- `logicAddSet Λ Γ` is a normal multimodal logic. -/
theorem isNormalLogic_logicAddSet (Λ Γ : Set (Formula I P)) :
    IsNormalLogic (logicAddSet Λ Γ) := isNormalLogic_normalLogicClosure _

/-- Fusion $\bigotimes_{j \in J} L_j$ of a family of unimodal logics $L_j$ over index type $J$. -/
def logicFusion {J : Type*} (L : J → Set (Formula Unit P)) : Set (Formula J P) :=
  normalLogicClosure (⋃ j : J, (Formula.mapModality (fun _ ↦ j)) '' L j)

lemma logicFusion_def {J : Type*} (L : J → Set (Formula Unit P)) :
    logicFusion L = normalLogicClosure (⋃ j : J, (Formula.mapModality (fun _ ↦ j)) '' L j) := rfl

/-- The fusion of any family of unimodal logics is a normal multimodal logic. -/
theorem isNormalLogic_logicFusion {J : Type*} (L : J → Set (Formula Unit P)) :
    IsNormalLogic (logicFusion L) := isNormalLogic_normalLogicClosure _

/-- Any formula `φ ∈ L j` embeds into `logicFusion L` along `Formula.mapModality (fun _ ↦ j)`. -/
theorem mapModality_mem_logicFusion {J : Type*} (L : J → Set (Formula Unit P)) {j : J}
    {φ : Formula Unit P} (hφ : φ ∈ L j) :
    φ.mapModality (fun _ ↦ j) ∈ logicFusion L :=
  subset_normalLogicClosure _ (Set.mem_iUnion.mpr ⟨j, ⟨φ, hφ, rfl⟩⟩)

/-- Unimodal minimal normal logic $\mathbf{K}$. -/
def logicUniK : Set (Formula Unit P) := logicK

lemma logicUniK_def : (logicUniK : Set (Formula Unit P)) = logicK := rfl

/-- Unimodal reflexive logic $\mathbf{T} = \mathbf{K} \oplus \mathrm{T}$. -/
def logicUniT : Set (Formula Unit P) :=
  normalLogicClosure {φ : Formula Unit P | ∃ ψ, φ = Formula.axiomT () ψ}

lemma logicUniT_def : (logicUniT : Set (Formula Unit P)) =
    normalLogicClosure {φ : Formula Unit P | ∃ ψ, φ = Formula.axiomT () ψ} := rfl

/-- Unimodal serial logic $\mathbf{D} = \mathbf{K} \oplus \mathrm{D}$. -/
def logicUniD : Set (Formula Unit P) :=
  normalLogicClosure {φ : Formula Unit P | ∃ ψ, φ = Formula.axiomD () ψ}

lemma logicUniD_def : (logicUniD : Set (Formula Unit P)) =
    normalLogicClosure {φ : Formula Unit P | ∃ ψ, φ = Formula.axiomD () ψ} := rfl

/-- Unimodal transitive logic $\mathbf{K4} = \mathbf{K} \oplus 4$. -/
def logicUniK4 : Set (Formula Unit P) :=
  normalLogicClosure {φ : Formula Unit P | ∃ ψ, φ = Formula.axiomFour () ψ}

lemma logicUniK4_def : (logicUniK4 : Set (Formula Unit P)) =
    normalLogicClosure {φ : Formula Unit P | ∃ ψ, φ = Formula.axiomFour () ψ} := rfl

/-- Unimodal reflexive transitive logic $\mathbf{S4} = \mathbf{K} \oplus \mathrm{T} \oplus 4$. -/
def logicUniS4 : Set (Formula Unit P) :=
  normalLogicClosure
    ({φ : Formula Unit P | ∃ ψ, φ = Formula.axiomT () ψ} ∪
      {φ : Formula Unit P | ∃ ψ, φ = Formula.axiomFour () ψ})

lemma logicUniS4_def : (logicUniS4 : Set (Formula Unit P)) =
    normalLogicClosure
      ({φ : Formula Unit P | ∃ ψ, φ = Formula.axiomT () ψ} ∪
        {φ : Formula Unit P | ∃ ψ, φ = Formula.axiomFour () ψ}) := rfl

/-- `logicUniK` is a normal unimodal logic. -/
theorem isNormalLogic_logicUniK : IsNormalLogic (logicUniK : Set (Formula Unit P)) :=
  isNormalLogic_logicK

/-- `logicUniT` is a normal unimodal logic. -/
theorem isNormalLogic_logicUniT : IsNormalLogic (logicUniT : Set (Formula Unit P)) :=
  isNormalLogic_normalLogicClosure _

/-- `logicUniD` is a normal unimodal logic. -/
theorem isNormalLogic_logicUniD : IsNormalLogic (logicUniD : Set (Formula Unit P)) :=
  isNormalLogic_normalLogicClosure _

/-- `logicUniK4` is a normal unimodal logic. -/
theorem isNormalLogic_logicUniK4 : IsNormalLogic (logicUniK4 : Set (Formula Unit P)) :=
  isNormalLogic_normalLogicClosure _

/-- `logicUniS4` is a normal unimodal logic. -/
theorem isNormalLogic_logicUniS4 : IsNormalLogic (logicUniS4 : Set (Formula Unit P)) :=
  isNormalLogic_normalLogicClosure _

private lemma logicUniSchema_eq_logicAdd_var (schema : Formula Unit P → Formula Unit P)
    (hsubst : ∀ (σ : P → Formula Unit P) (φ : Formula Unit P),
      (schema φ).subst σ = schema (φ.subst σ)) (p : P) :
    normalLogicClosure {φ : Formula Unit P | ∃ ψ, φ = schema ψ} =
      logicAdd logicK (schema (.var p)) := by
  apply Set.Subset.antisymm
  · refine normalLogicClosure_minimal ?_ (isNormalLogic_logicAdd _ _)
    rintro _ ⟨ψ, rfl⟩
    have hmem : schema (.var p) ∈ logicAdd logicK (schema (.var p)) :=
      subset_normalLogicClosure _ (Set.mem_insert _ _)
    have hsub := (isNormalLogic_logicAdd logicK (schema (.var p))).subst_closed hmem (fun _ ↦ ψ)
    rwa [hsubst, Formula.subst_var_apply] at hsub
  · refine normalLogicClosure_minimal ?_ (isNormalLogic_normalLogicClosure _)
    exact Set.insert_subset (subset_normalLogicClosure _ ⟨.var p, rfl⟩)
      (logicK_subset (isNormalLogic_normalLogicClosure _))

/-- For any propositional variable `p : P`, $\mathbf{T} = \mathbf{K} \oplus (\Box p \to p)$. -/
theorem logicUniT_eq_logicAdd_var (p : P) :
    (logicUniT : Set (Formula Unit P)) = logicAdd logicK (Formula.axiomT () (.var p)) :=
  logicUniSchema_eq_logicAdd_var (Formula.axiomT ()) (fun σ φ ↦ Formula.subst_axiomT σ () φ) p

/-- For any propositional variable `p : P`,
$\mathbf{D} = \mathbf{K} \oplus (\Box p \to \Diamond p)$. -/
theorem logicUniD_eq_logicAdd_var (p : P) :
    (logicUniD : Set (Formula Unit P)) = logicAdd logicK (Formula.axiomD () (.var p)) :=
  logicUniSchema_eq_logicAdd_var (Formula.axiomD ()) (fun σ φ ↦ Formula.subst_axiomD σ () φ) p

/-- For any propositional variable `p : P`,
$\mathbf{K4} = \mathbf{K} \oplus (\Box p \to \Box \Box p)$. -/
theorem logicUniK4_eq_logicAdd_var (p : P) :
    (logicUniK4 : Set (Formula Unit P)) = logicAdd logicK (Formula.axiomFour () (.var p)) :=
  logicUniSchema_eq_logicAdd_var (Formula.axiomFour ())
    (fun σ φ ↦ Formula.subst_axiomFour σ () φ) p

/-- For any propositional variable `p : P`,
$\mathbf{S4} = (\mathbf{K} \oplus \mathrm{T}(p)) \oplus 4(p)$. -/
theorem logicUniS4_eq_logicAdd_var (p : P) :
    (logicUniS4 : Set (Formula Unit P)) =
      logicAdd (logicAdd logicK (Formula.axiomT () (.var p))) (Formula.axiomFour () (.var p)) := by
  apply Set.Subset.antisymm
  · refine normalLogicClosure_minimal ?_ (isNormalLogic_logicAdd _ _)
    rintro _ (⟨ψ, rfl⟩ | ⟨ψ, rfl⟩)
    · have hT : Formula.axiomT () (.var p) ∈
          logicAdd (logicAdd logicK (Formula.axiomT () (.var p)))
            (Formula.axiomFour () (.var p)) :=
        subset_normalLogicClosure _ (Set.mem_insert_of_mem _
          (subset_normalLogicClosure _ (Set.mem_insert _ _)))
      simpa using (isNormalLogic_logicAdd _ _).subst_closed hT (fun _ ↦ ψ)
    · have h4 : Formula.axiomFour () (.var p) ∈
          logicAdd (logicAdd logicK (Formula.axiomT () (.var p)))
            (Formula.axiomFour () (.var p)) :=
        subset_normalLogicClosure _ (Set.mem_insert _ _)
      simpa using (isNormalLogic_logicAdd _ _).subst_closed h4 (fun _ ↦ ψ)
  · refine normalLogicClosure_minimal ?_ isNormalLogic_logicUniS4
    refine Set.insert_subset (subset_normalLogicClosure _ (Or.inr ⟨.var p, rfl⟩)) ?_
    refine normalLogicClosure_minimal ?_ isNormalLogic_logicUniS4
    exact Set.insert_subset (subset_normalLogicClosure _ (Or.inl ⟨.var p, rfl⟩))
      (logicK_subset isNormalLogic_logicUniS4)

/-- $\mathbf{T} \subseteq \mathbf{S4}$. -/
theorem logicUniT_subset_logicUniS4 : (logicUniT : Set (Formula Unit P)) ⊆ logicUniS4 :=
  normalLogicClosure_mono Set.subset_union_left

/-- $\mathbf{K4} \subseteq \mathbf{S4}$. -/
theorem logicUniK4_subset_logicUniS4 : (logicUniK4 : Set (Formula Unit P)) ⊆ logicUniS4 :=
  normalLogicClosure_mono Set.subset_union_right

/-! ### Derived Rules in Normal Multimodal Logics and Comparison of `(sub)` and `(mix)` -/

namespace IsNormalLogic

variable {Λ : Set (Formula I P)}

/-- Conjunction introduction in a normal multimodal logic. -/
theorem mem_and_intro (hΛ : IsNormalLogic Λ) {φ ψ : Formula I P}
    (hφ : φ ∈ Λ) (hψ : ψ ∈ Λ) : φ.and ψ ∈ Λ :=
  hΛ.mp hψ (hΛ.mp hφ (hΛ.taut _ fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_and]; exact fun a b ↦ ⟨a, b⟩))

/-- Left conjunction elimination in a normal multimodal logic. -/
theorem mem_and_left (hΛ : IsNormalLogic Λ) {φ ψ : Formula I P} (h : φ.and ψ ∈ Λ) : φ ∈ Λ :=
  hΛ.mp h (hΛ.taut _ fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_and]; exact And.left)

/-- Right conjunction elimination in a normal multimodal logic. -/
theorem mem_and_right (hΛ : IsNormalLogic Λ) {φ ψ : Formula I P} (h : φ.and ψ ∈ Λ) : ψ ∈ Λ :=
  hΛ.mp h (hΛ.taut _ fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_and]; exact And.right)

/-- Transitivity of implication in a normal multimodal logic. -/
theorem mem_imp_trans (hΛ : IsNormalLogic Λ) {φ ψ χ : Formula I P}
    (h₁ : φ.imp ψ ∈ Λ) (h₂ : ψ.imp χ ∈ Λ) : φ.imp χ ∈ Λ :=
  hΛ.mp h₂ (hΛ.mp h₁ (hΛ.taut _ fun v ↦ by
    simp only [Formula.propEval_imp]; exact fun hab hbc ha ↦ hbc (hab ha)))

/-- Combining implications with a common antecedent into a conjunction. -/
theorem mem_imp_and (hΛ : IsNormalLogic Λ) {φ ψ χ : Formula I P}
    (h₁ : φ.imp ψ ∈ Λ) (h₂ : φ.imp χ ∈ Λ) : φ.imp (ψ.and χ) ∈ Λ :=
  hΛ.mp h₂ (hΛ.mp h₁ (hΛ.taut _ fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_and]
    exact fun hab hac ha ↦ ⟨hab ha, hac ha⟩))

/-- Biconditional introduction in a normal multimodal logic. -/
theorem mem_iff_intro (hΛ : IsNormalLogic Λ) {φ ψ : Formula I P}
    (h₁ : φ.imp ψ ∈ Λ) (h₂ : ψ.imp φ ∈ Λ) : φ.iff ψ ∈ Λ := hΛ.mem_and_intro h₁ h₂

/-- Forward direction of a biconditional in a normal multimodal logic. -/
theorem mem_iff_left (hΛ : IsNormalLogic Λ) {φ ψ : Formula I P} (h : φ.iff ψ ∈ Λ) :
    φ.imp ψ ∈ Λ := hΛ.mem_and_left h

/-- Backward direction of a biconditional in a normal multimodal logic. -/
theorem mem_iff_right (hΛ : IsNormalLogic Λ) {φ ψ : Formula I P} (h : φ.iff ψ ∈ Λ) :
    ψ.imp φ ∈ Λ := hΛ.mem_and_right h

/-- Contraposition rule in a normal multimodal logic. -/
theorem mem_contrapose (hΛ : IsNormalLogic Λ) {φ ψ : Formula I P} (h : φ.imp ψ ∈ Λ) :
    ψ.neg.imp φ.neg ∈ Λ :=
  hΛ.mp h (hΛ.taut _ fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_neg]; exact fun hab hnb ha ↦ hnb (hab ha))

/-- Monotonicity rule for $\Box_i$: from $\varphi \to \psi \in \Lambda$ deduce
$\Box_i \varphi \to \Box_i \psi \in \Lambda$. -/
theorem mem_box_mono (hΛ : IsNormalLogic Λ) (i : I) {φ ψ : Formula I P} (h : φ.imp ψ ∈ Λ) :
    (Formula.box i φ).imp (Formula.box i ψ) ∈ Λ :=
  hΛ.mp (hΛ.nec i h) (hΛ.k_axiom i φ ψ)

/-- Monotonicity rule for $\Diamond_i$: from $\varphi \to \psi \in \Lambda$ deduce
$\Diamond_i \varphi \to \Diamond_i \psi \in \Lambda$. -/
theorem mem_dia_mono (hΛ : IsNormalLogic Λ) (i : I) {φ ψ : Formula I P} (h : φ.imp ψ ∈ Λ) :
    (Formula.dia i φ).imp (Formula.dia i ψ) ∈ Λ :=
  hΛ.mem_contrapose (hΛ.mem_box_mono i (hΛ.mem_contrapose h))

/-- Necessity distributes over conjunction:
$\Box_i(\varphi \land \psi) \leftrightarrow (\Box_i \varphi \land \Box_i \psi) \in \Lambda$. -/
theorem mem_box_and_iff (hΛ : IsNormalLogic Λ) (i : I) (φ ψ : Formula I P) :
    (Formula.box i (φ.and ψ)).iff ((Formula.box i φ).and (Formula.box i ψ)) ∈ Λ := by
  have hfwd : (Formula.box i (φ.and ψ)).imp ((Formula.box i φ).and (Formula.box i ψ)) ∈ Λ :=
    hΛ.mem_imp_and
      (hΛ.mem_box_mono i (hΛ.taut _ fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_and]; exact And.left))
      (hΛ.mem_box_mono i (hΛ.taut _ fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_and]; exact And.right))
  have h1 : (Formula.box i φ).imp (Formula.box i (ψ.imp (φ.and ψ))) ∈ Λ :=
    hΛ.mem_box_mono i (hΛ.taut _ fun v ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_and]; exact fun a b ↦ ⟨a, b⟩)
  have h2 : (Formula.box i φ).imp ((Formula.box i ψ).imp (Formula.box i (φ.and ψ))) ∈ Λ :=
    hΛ.mem_imp_trans h1 (hΛ.k_axiom i ψ (φ.and ψ))
  have hcur : (((Formula.box i φ).imp ((Formula.box i ψ).imp (Formula.box i (φ.and ψ)))).imp
      (((Formula.box i φ).and (Formula.box i ψ)).imp
        (Formula.box i (φ.and ψ)))).IsPropositionalTautology := fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_and]; exact fun h ⟨a, b⟩ ↦ h a b
  exact hΛ.mem_iff_intro hfwd (hΛ.mp h2 (hΛ.taut _ hcur))

/-- Axiom $\mathrm{T}_i$ implies axiom $\mathrm{D}_i$ in any normal multimodal logic. -/
theorem mem_axiomD_of_axiomT (hΛ : IsNormalLogic Λ) (i : I) {φ : Formula I P}
    (hTφ : Formula.axiomT i φ ∈ Λ) (hTnφ : Formula.axiomT i φ.neg ∈ Λ) :
    Formula.axiomD i φ ∈ Λ := by
  have hdn : (φ.imp φ.neg.neg).IsPropositionalTautology := fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_neg]; exact fun h hn ↦ hn h
  exact hΛ.mem_imp_trans hTφ (hΛ.mem_imp_trans (hΛ.taut _ hdn) (hΛ.mem_contrapose hTnφ))

/-- Contraposing $\Box_i \neg \varphi \to \Box_j \neg \varphi$ yields
$\Diamond_j \varphi \to \Diamond_i \varphi$. -/
theorem mem_dia_of_box_imp (hΛ : IsNormalLogic Λ) {i j : I} {φ : Formula I P}
    (h : (Formula.box i φ.neg).imp (Formula.box j φ.neg) ∈ Λ) :
    (Formula.dia j φ).imp (Formula.dia i φ) ∈ Λ := hΛ.mem_contrapose h

private lemma mem_imp_and_left (hΛ : IsNormalLogic Λ) {φ ψ χ : Formula I P}
    (h : φ.imp (ψ.and χ) ∈ Λ) : φ.imp ψ ∈ Λ :=
  hΛ.mem_imp_trans h (hΛ.taut _ fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_and]; exact And.left)

private lemma mem_imp_and_right (hΛ : IsNormalLogic Λ) {φ ψ χ : Formula I P}
    (h : φ.imp (ψ.and χ) ∈ Λ) : φ.imp χ ∈ Λ :=
  hΛ.mem_imp_trans h (hΛ.taut _ fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_and]; exact And.right)

private lemma mem_dia_dia_imp_dia_of_box_box (hΛ : IsNormalLogic Λ) {i₀ i₁ i₂ : I}
    {ψ : Formula I P} (h : (Formula.box i₀ ψ.neg).imp (Formula.box i₁ (Formula.box i₂ ψ.neg)) ∈ Λ) :
    (Formula.dia i₁ (Formula.dia i₂ ψ)).imp (Formula.dia i₀ ψ) ∈ Λ := by
  have hdn : ((Formula.box i₂ ψ.neg).imp (Formula.dia i₂ ψ).neg).IsPropositionalTautology :=
    fun v ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_dia,
        Formula.propEval_box]
      exact fun hx hn ↦ hn hx
  exact hΛ.mem_contrapose (hΛ.mem_imp_trans h (hΛ.mem_box_mono i₁ (hΛ.taut _ hdn)))

/-- From $\mathrm{mix}_{i_0, i_1, i_2}(\neg \psi)$ derive
$\Diamond_{i_1} \Diamond_{i_2} \psi \to \Diamond_{i_0} \psi$. -/
theorem mem_dia_dia_imp_dia_of_axiomMix_left (hΛ : IsNormalLogic Λ) {i₀ i₁ i₂ : I}
    {ψ : Formula I P} (hmix : Formula.axiomMix i₀ i₁ i₂ ψ.neg ∈ Λ) :
    (Formula.dia i₁ (Formula.dia i₂ ψ)).imp (Formula.dia i₀ ψ) ∈ Λ :=
  hΛ.mem_dia_dia_imp_dia_of_box_box (hΛ.mem_imp_and_left hmix)

/-- From $\mathrm{mix}_{i_0, i_1, i_2}(\neg \psi)$ derive
$\Diamond_{i_2} \Diamond_{i_1} \psi \to \Diamond_{i_0} \psi$. -/
theorem mem_dia_dia_imp_dia_of_axiomMix_right (hΛ : IsNormalLogic Λ) {i₀ i₁ i₂ : I}
    {ψ : Formula I P} (hmix : Formula.axiomMix i₀ i₁ i₂ ψ.neg ∈ Λ) :
    (Formula.dia i₂ (Formula.dia i₁ ψ)).imp (Formula.dia i₀ ψ) ∈ Λ :=
  hΛ.mem_dia_dia_imp_dia_of_box_box (hΛ.mem_imp_and_right hmix)

/-- In the presence of reflexivity axioms $\mathrm{T}_{i_1}$ and $\mathrm{T}_{i_2}$, the mixing
axiom $\mathrm{mix}_{i_0, i_1, i_2}(\varphi)$ derives the subsumption axiom
$\mathrm{sub}_{i_0, i_1, i_2}(\varphi)$. -/
theorem mem_axiomSub_of_axiomMix_axiomT (hΛ : IsNormalLogic Λ) {i₀ i₁ i₂ : I} {φ : Formula I P}
    (hT₁ : ∀ ψ : Formula I P, Formula.axiomT i₁ ψ ∈ Λ)
    (hT₂ : ∀ ψ : Formula I P, Formula.axiomT i₂ ψ ∈ Λ)
    (hmix : Formula.axiomMix i₀ i₁ i₂ φ ∈ Λ) :
    Formula.axiomSub i₀ i₁ i₂ φ ∈ Λ :=
  hΛ.mem_imp_and
    (hΛ.mem_imp_trans (hΛ.mem_imp_and_right hmix) (hT₂ (Formula.box i₁ φ)))
    (hΛ.mem_imp_trans (hΛ.mem_imp_and_left hmix) (hT₁ (Formula.box i₂ φ)))

/-- In the presence of transitivity $4_{i_0}$ and the subsumption schema $\mathrm{sub}_{i_0, i_1,
i_2}$, the mixing axiom $\mathrm{mix}_{i_0, i_1, i_2}(\varphi)$ is derivable. -/
theorem mem_axiomMix_of_axiomSub_axiomFour (hΛ : IsNormalLogic Λ) {i₀ i₁ i₂ : I} {φ : Formula I P}
    (h4 : Formula.axiomFour i₀ φ ∈ Λ)
    (hsub : ∀ ψ : Formula I P, Formula.axiomSub i₀ i₁ i₂ ψ ∈ Λ) :
    Formula.axiomMix i₀ i₁ i₂ φ ∈ Λ :=
  hΛ.mem_imp_and
    (hΛ.mem_imp_trans (hΛ.mem_imp_trans h4 (hΛ.mem_imp_and_left (hsub (Formula.box i₀ φ))))
      (hΛ.mem_box_mono i₁ (hΛ.mem_imp_and_right (hsub φ))))
    (hΛ.mem_imp_trans (hΛ.mem_imp_trans h4 (hΛ.mem_imp_and_right (hsub (Formula.box i₀ φ))))
      (hΛ.mem_box_mono i₂ (hΛ.mem_imp_and_left (hsub φ))))

end IsNormalLogic

/-- $\mathbf{D} \subseteq \mathbf{T}$. -/
theorem logicUniD_subset_logicUniT : (logicUniD : Set (Formula Unit P)) ⊆ logicUniT := by
  refine normalLogicClosure_minimal ?_ isNormalLogic_logicUniT
  rintro _ ⟨ψ, rfl⟩
  exact isNormalLogic_logicUniT.mem_axiomD_of_axiomT ()
    (subset_normalLogicClosure _ ⟨ψ, rfl⟩) (subset_normalLogicClosure _ ⟨ψ.neg, rfl⟩)

/-- Over the fusion of copies of $\mathbf{T}$, adding $\mathrm{mix}_{i_0, i_1, i_2}(p)$ derives
$\mathrm{sub}_{i_0, i_1, i_2}(p)$. -/
theorem axiomSub_mem_logicFusion_T_add_axiomMix (i₀ i₁ i₂ : I) (p : P) :
    Formula.axiomSub i₀ i₁ i₂ (.var p) ∈
      logicAdd (logicFusion (fun _ : I ↦ (logicUniT : Set (Formula Unit P))))
        (Formula.axiomMix i₀ i₁ i₂ (.var p)) := by
  set L : I → Set (Formula Unit P) := fun _ ↦ logicUniT
  set Λ := logicAdd (logicFusion L) (Formula.axiomMix i₀ i₁ i₂ (.var p))
  have hΛ : IsNormalLogic Λ := isNormalLogic_logicAdd _ _
  have hT : ∀ (j : I) (ψ : Formula I P), Formula.axiomT j ψ ∈ Λ := by
    intro j ψ
    have hunit : Formula.axiomT () (.var p) ∈ L j := subset_normalLogicClosure _ ⟨.var p, rfl⟩
    have hfus : Formula.axiomT j (.var p) ∈ logicFusion L := by
      simpa using mapModality_mem_logicFusion L hunit
    have hmem : Formula.axiomT j (.var p) ∈ Λ :=
      subset_normalLogicClosure _ (Set.mem_insert_of_mem _ hfus)
    simpa using hΛ.subst_closed hmem (fun _ ↦ ψ)
  exact hΛ.mem_axiomSub_of_axiomMix_axiomT (hT i₁) (hT i₂)
    (subset_normalLogicClosure _ (Set.mem_insert _ _))

/-- Over the fusion of copies of $\mathbf{K4}$, adding $\mathrm{sub}_{i_0, i_1, i_2}(p)$ derives
$\mathrm{mix}_{i_0, i_1, i_2}(p)$. -/
theorem axiomMix_mem_logicFusion_K4_add_axiomSub (i₀ i₁ i₂ : I) (p : P) :
    Formula.axiomMix i₀ i₁ i₂ (.var p) ∈
      logicAdd (logicFusion (fun _ : I ↦ (logicUniK4 : Set (Formula Unit P))))
        (Formula.axiomSub i₀ i₁ i₂ (.var p)) := by
  set L : I → Set (Formula Unit P) := fun _ ↦ logicUniK4
  set Λ := logicAdd (logicFusion L) (Formula.axiomSub i₀ i₁ i₂ (.var p))
  have hΛ : IsNormalLogic Λ := isNormalLogic_logicAdd _ _
  have h4 : Formula.axiomFour i₀ (.var p) ∈ Λ := by
    have hunit : Formula.axiomFour () (.var p) ∈ L i₀ :=
      subset_normalLogicClosure _ ⟨.var p, rfl⟩
    have hfus : Formula.axiomFour i₀ (.var p) ∈ logicFusion L := by
      simpa using mapModality_mem_logicFusion L hunit
    exact subset_normalLogicClosure _ (Set.mem_insert_of_mem _ hfus)
  have hsub : ∀ ψ : Formula I P, Formula.axiomSub i₀ i₁ i₂ ψ ∈ Λ := fun ψ ↦ by
    have hmem : Formula.axiomSub i₀ i₁ i₂ (.var p) ∈ Λ :=
      subset_normalLogicClosure _ (Set.mem_insert _ _)
    simpa using hΛ.subst_closed hmem (fun _ ↦ ψ)
  exact hΛ.mem_axiomMix_of_axiomSub_axiomFour h4 hsub

/-- Over the fusion of copies of $\mathbf{S4}$, adjoining $\mathrm{sub}_{i_0, i_1, i_2}(p)$
produces the same normal multimodal logic as adjoining $\mathrm{mix}_{i_0, i_1, i_2}(p)$. -/
theorem logicFusion_S4_add_axiomSub_eq_add_axiomMix (i₀ i₁ i₂ : I) (p : P) :
    logicAdd (logicFusion (fun _ : I ↦ (logicUniS4 : Set (Formula Unit P))))
      (Formula.axiomSub i₀ i₁ i₂ (.var p)) =
    logicAdd (logicFusion (fun _ : I ↦ (logicUniS4 : Set (Formula Unit P))))
      (Formula.axiomMix i₀ i₁ i₂ (.var p)) := by
  set F := logicFusion (fun _ : I ↦ (logicUniS4 : Set (Formula Unit P)))
  apply Set.Subset.antisymm
  · refine normalLogicClosure_minimal ?_ (isNormalLogic_logicAdd F _)
    refine Set.insert_subset ?_ (fun φ hφ ↦
      subset_normalLogicClosure _ (Set.mem_insert_of_mem _ hφ))
    have hmono :
        logicAdd (logicFusion (fun _ : I ↦ (logicUniT : Set (Formula Unit P))))
          (Formula.axiomMix i₀ i₁ i₂ (.var p)) ⊆
        logicAdd F (Formula.axiomMix i₀ i₁ i₂ (.var p)) :=
      normalLogicClosure_mono (Set.insert_subset_insert
        (normalLogicClosure_mono (Set.iUnion_mono fun _ ↦
          Set.image_mono logicUniT_subset_logicUniS4)))
    exact hmono (axiomSub_mem_logicFusion_T_add_axiomMix i₀ i₁ i₂ p)
  · refine normalLogicClosure_minimal ?_ (isNormalLogic_logicAdd F _)
    refine Set.insert_subset ?_ (fun φ hφ ↦
      subset_normalLogicClosure _ (Set.mem_insert_of_mem _ hφ))
    have hmono :
        logicAdd (logicFusion (fun _ : I ↦ (logicUniK4 : Set (Formula Unit P))))
          (Formula.axiomSub i₀ i₁ i₂ (.var p)) ⊆
        logicAdd F (Formula.axiomSub i₀ i₁ i₂ (.var p)) :=
      normalLogicClosure_mono (Set.insert_subset_insert
        (normalLogicClosure_mono (Set.iUnion_mono fun _ ↦
          Set.image_mono logicUniK4_subset_logicUniS4)))
    exact hmono (axiomMix_mem_logicFusion_K4_add_axiomSub i₀ i₁ i₂ p)

end NormalLogics

end MultiModal
