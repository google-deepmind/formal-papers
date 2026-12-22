module

public import PaperLib.Computability.Circuit.Formula
public import Mathlib.Data.Finset.Basic

/-!
# Bounded-Depth $\Sigma_1 / \Pi_1$ De Morgan Formulas and Tseitin $3$-$\mathrm{CNF}$ Compilation

This module formalizes variable support, list disjunctions and conjunctions, propositional
tautologies, $\Sigma_1 / \Pi_1$ bounded-depth De Morgan formula classes, and linear-size
$3$-$\mathrm{CNF}$ Tseitin formula compilation for `BooleanCircuit.Circuit`:

- **Formula variable support, list connectives, and tautologies**: `BooleanCircuit.Formula.vars`,
  `BooleanCircuit.Formula.disjList` (injective on `List (Formula α)`),
  `BooleanCircuit.Formula.conjList`, `BooleanCircuit.Formula.substBool`, and
  `BooleanCircuit.Formula.IsTautology`.
- **Bounded-depth $\Sigma_1 / \Pi_1$ De Morgan classes**: `BooleanCircuit.Formula.IsLiteral`,
  `BooleanCircuit.Formula.IsWidth3Clause`, `BooleanCircuit.Formula.IsWidth3Term`,
  `BooleanCircuit.Formula.IsPiDepthOne`, and `BooleanCircuit.Formula.IsSigmaDepthOne`, together
  with variable-renaming closure under `Formula.mapInput`.
- **Tseitin $3$-$\mathrm{CNF}$ circuit compilation**: `BooleanCircuit.tseitinEnv` and
  `BooleanCircuit.Circuit.tseitinFormula`, proving $\Pi$-depth-$1$ membership, variable-index
  bounds `< m + C.size`, linear gate-size bound `≤ 14 * C.size + 2`, deterministic gate-value
  uniqueness on satisfying assignments, and exact equisatisfiability.

## Main declarations

- `BooleanCircuit.Formula.vars`, `BooleanCircuit.Formula.disjList`,
  `BooleanCircuit.Formula.disjList_injective`, `BooleanCircuit.Formula.conjList`,
  `BooleanCircuit.Formula.substBool`, `BooleanCircuit.Formula.IsTautology`: variable support,
  injective formal disjunction lists, conjunction lists, partial Boolean substitution, and
  propositional tautologies.
- `BooleanCircuit.Formula.IsLiteral`, `BooleanCircuit.Formula.IsWidth3Clause`,
  `BooleanCircuit.Formula.IsWidth3Term`, `BooleanCircuit.Formula.IsPiDepthOne`,
  `BooleanCircuit.Formula.IsSigmaDepthOne`: bounded-depth $\Sigma_1 / \Pi_1$ De Morgan classes.
- `BooleanCircuit.tseitinEnv`, `BooleanCircuit.Circuit.tseitinFormula`,
  `BooleanCircuit.Circuit.isPiDepthOne_tseitinFormula`,
  `BooleanCircuit.Circuit.vars_tseitinFormula_lt`,
  `BooleanCircuit.Circuit.gateSize_tseitinFormula_le`,
  `BooleanCircuit.Circuit.gateVal_eq_of_eval_tseitinFormula`,
  `BooleanCircuit.Circuit.eval_tseitinFormula_tseitinEnv`,
  `BooleanCircuit.Circuit.exists_eval_tseitinFormula_iff`: Tseitin $3$-$\mathrm{CNF}$ translation
  and equisatisfiability.

## References

* Jan Krajíček, *A limitation on the KPT interpolation*, arXiv:2004.02448 (2020) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanCircuit

namespace Formula

section SupportAndLists

variable {α β : Type*}

/-- Finite set of input variables occurring at `.var` leaves of `φ : Formula α`. -/
def vars [DecidableEq α] : Formula α → Finset α
  | .bot | .top => ∅
  | .var x => {x}
  | .compl φ₁ => φ₁.vars
  | .inf φ₁ φ₂ | .sup φ₁ φ₂ => φ₁.vars ∪ φ₂.vars

lemma vars_def [DecidableEq α] (φ : Formula α) :
    φ.vars = match φ with
      | .bot | .top => ∅ | .var x => {x} | .compl φ₁ => φ₁.vars
      | .inf φ₁ φ₂ | .sup φ₁ φ₂ => φ₁.vars ∪ φ₂.vars := by cases φ <;> rfl

@[simp, grind =] lemma vars_bot [DecidableEq α] : (Formula.bot : Formula α).vars = ∅ := rfl

@[simp, grind =] lemma vars_top [DecidableEq α] : (Formula.top : Formula α).vars = ∅ := rfl

@[simp, grind =] lemma vars_var [DecidableEq α] (x : α) : (Formula.var x).vars = {x} := rfl

@[simp, grind =] lemma vars_compl [DecidableEq α] (φ : Formula α) : φ.compl.vars = φ.vars := rfl

@[simp, grind =] lemma vars_inf [DecidableEq α] (φ₁ φ₂ : Formula α) :
    (φ₁.inf φ₂).vars = φ₁.vars ∪ φ₂.vars := rfl

@[simp, grind =] lemma vars_sup [DecidableEq α] (φ₁ φ₂ : Formula α) :
    (φ₁.sup φ₂).vars = φ₁.vars ∪ φ₂.vars := rfl

@[simp, grind =] lemma vars_mapInput [DecidableEq α] [DecidableEq β] (f : α → β) (φ : Formula α) :
    (φ.mapInput f).vars = φ.vars.image f := by
  induction φ <;> simp [*, Finset.image_union]

/-- Evaluating `φ` depends only on the values assigned to `φ.vars`. -/
theorem eval_congr_vars {B : Type*} [BooleanAlgebra B] [DecidableEq α] (φ : Formula α)
    {v₁ v₂ : α → B} (h : ∀ x ∈ φ.vars, v₁ x = v₂ x) : φ.eval v₁ = φ.eval v₂ := by
  induction φ with
  | bot | top => rfl
  | var x => exact h x (Finset.mem_singleton_self x)
  | compl φ₁ ih => simp only [eval_compl, ih h]
  | inf φ₁ φ₂ ih₁ ih₂ =>
    exact congrArg₂ (· ⊓ ·) (ih₁ fun x hx ↦ h x (Finset.mem_union_left _ hx))
      (ih₂ fun x hx ↦ h x (Finset.mem_union_right _ hx))
  | sup φ₁ φ₂ ih₁ ih₂ =>
    exact congrArg₂ (· ⊔ ·) (ih₁ fun x hx ↦ h x (Finset.mem_union_left _ hx))
      (ih₂ fun x hx ↦ h x (Finset.mem_union_right _ hx))

/-- Right-associated formal disjunction `L.foldr Formula.sup Formula.bot` of a list of formulas. -/
def disjList (L : List (Formula α)) : Formula α := L.foldr Formula.sup Formula.bot

lemma disjList_def (L : List (Formula α)) : disjList L = L.foldr Formula.sup Formula.bot := rfl

@[simp, grind =] lemma disjList_nil : disjList ([] : List (Formula α)) = .bot := rfl

@[simp, grind =] lemma disjList_cons (φ : Formula α) (L : List (Formula α)) :
    disjList (φ :: L) = φ.sup (disjList L) := rfl

/-- `Formula.disjList` is injective on all lists of formulas. -/
theorem disjList_injective : Function.Injective (@disjList α) := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ h
    cases L₂ with
    | nil => rfl
    | cons ψ L₂ => cases h
  | cons φ L₁ ih =>
    intro L₂ h
    cases L₂ with
    | nil => cases h
    | cons ψ L₂ =>
      injection h with hφ hL
      rw [hφ, ih hL]

@[simp, grind =] lemma eval_disjList_bool (L : List (Formula α)) (v : α → Bool) :
    (disjList L).eval v = true ↔ ∃ φ ∈ L, φ.eval v = true := by
  induction L with
  | nil => simp
  | cons φ L ih => simp [ih]

@[simp, grind =] lemma mapInput_disjList (f : α → β) (L : List (Formula α)) :
    (disjList L).mapInput f = disjList (L.map (mapInput f)) := by
  induction L <;> simp [*]

/-- Variable membership characterization for `Formula.disjList`. -/
lemma mem_vars_disjList [DecidableEq α] {L : List (Formula α)} {x : α} :
    x ∈ (disjList L).vars ↔ ∃ φ ∈ L, x ∈ φ.vars := by
  induction L <;> simp [*]

/-- Right-associated formal conjunction `L.foldr Formula.inf Formula.top` of a list of formulas. -/
def conjList (L : List (Formula α)) : Formula α := L.foldr Formula.inf Formula.top

lemma conjList_def (L : List (Formula α)) : conjList L = L.foldr Formula.inf Formula.top := rfl

@[simp, grind =] lemma conjList_nil : conjList ([] : List (Formula α)) = .top := rfl

@[simp, grind =] lemma conjList_cons (φ : Formula α) (L : List (Formula α)) :
    conjList (φ :: L) = φ.inf (conjList L) := rfl

@[simp, grind =] lemma eval_conjList_bool (L : List (Formula α)) (v : α → Bool) :
    (conjList L).eval v = true ↔ ∀ φ ∈ L, φ.eval v = true := by
  induction L with
  | nil => simp
  | cons φ L ih => simp [ih]

/-- Variable membership characterization for `Formula.conjList`. -/
lemma mem_vars_conjList [DecidableEq α] {L : List (Formula α)} {x : α} :
    x ∈ (conjList L).vars ↔ ∃ φ ∈ L, x ∈ φ.vars := by
  induction L <;> simp [*]

/-- Partial Boolean substitution replacing `.var x` by `.top`/`.bot` whenever `p x = some b`. -/
def substBool (p : α → Option Bool) : Formula α → Formula α
  | .bot => .bot
  | .top => .top
  | .var x => match p x with | none => .var x | some true => .top | some false => .bot
  | .compl φ₁ => (φ₁.substBool p).compl
  | .inf φ₁ φ₂ => (φ₁.substBool p).inf (φ₂.substBool p)
  | .sup φ₁ φ₂ => (φ₁.substBool p).sup (φ₂.substBool p)

lemma substBool_def (p : α → Option Bool) (φ : Formula α) :
    φ.substBool p = match φ with
      | .bot => .bot | .top => .top
      | .var x => match p x with | none => .var x | some true => .top | some false => .bot
      | .compl φ₁ => (φ₁.substBool p).compl
      | .inf φ₁ φ₂ => (φ₁.substBool p).inf (φ₂.substBool p)
      | .sup φ₁ φ₂ => (φ₁.substBool p).sup (φ₂.substBool p) := by cases φ <;> rfl

@[simp, grind =] lemma eval_substBool (p : α → Option Bool) (φ : Formula α) (v : α → Bool) :
    (φ.substBool p).eval v = φ.eval (fun x ↦ (p x).getD (v x)) := by
  induction φ with
  | bot | top => rfl
  | var x =>
    dsimp only [substBool]; rcases hp : p x with _ | b <;> [simp [hp]; (cases b <;> simp [hp])]
  | compl _ ih => simp [substBool, ih]
  | inf _ _ ih₁ ih₂ => simp [substBool, ih₁, ih₂]
  | sup _ _ ih₁ ih₂ => simp [substBool, ih₁, ih₂]

@[simp, grind =] lemma gateSize_substBool (p : α → Option Bool) (φ : Formula α) :
    (φ.substBool p).gateSize = φ.gateSize := by
  induction φ with
  | bot | top => rfl
  | var x => dsimp only [substBool]; rcases p x with _ | b <;> [rfl; (cases b <;> rfl)]
  | compl _ ih => simp [substBool, ih]
  | inf _ _ ih₁ ih₂ => simp [substBool, ih₁, ih₂]
  | sup _ _ ih₁ ih₂ => simp [substBool, ih₁, ih₂]

/-- Variable membership characterization after `Formula.substBool`. -/
lemma mem_vars_substBool [DecidableEq α] {p : α → Option Bool} {φ : Formula α} {x : α} :
    x ∈ (φ.substBool p).vars ↔ x ∈ φ.vars ∧ p x = none := by
  induction φ with
  | bot | top => simp [substBool]
  | var y =>
    dsimp only [substBool]
    rcases hp : p y with _ | b
    · simp only [vars_var, Finset.mem_singleton]
      exact ⟨fun h ↦ ⟨h, h ▸ hp⟩, fun h ↦ h.1⟩
    · cases b <;>
        (simp only [vars_top, vars_bot, Finset.notMem_empty, vars_var, Finset.mem_singleton,
          false_iff, not_and]; rintro rfl; simp [hp])
  | compl _ ih => exact ih
  | inf _ _ ih₁ ih₂ => simp only [substBool, vars_inf, Finset.mem_union, ih₁, ih₂]; tauto
  | sup _ _ ih₁ ih₂ => simp only [substBool, vars_sup, Finset.mem_union, ih₁, ih₂]; tauto

/-- A De Morgan formula `φ` is a propositional tautology (`φ ∈ TAUT`) if it evaluates to `true`
under every Boolean truth assignment `v : α → Bool`. -/
def IsTautology (φ : Formula α) : Prop := ∀ v : α → Bool, φ.eval v = true

lemma isTautology_def (φ : Formula α) : φ.IsTautology = ∀ v : α → Bool, φ.eval v = true := rfl

@[grind =] lemma isTautology_iff {φ : Formula α} :
    φ.IsTautology ↔ ∀ v : α → Bool, φ.eval v = true := Iff.rfl

@[simp] lemma isTautology_top : (Formula.top : Formula α).IsTautology := fun _ ↦ rfl

/-- `Formula.bot` is never a tautology. -/
lemma not_isTautology_bot : ¬ (Formula.bot : Formula α).IsTautology :=
  fun h ↦ Bool.false_ne_true (h fun _ ↦ false)

end SupportAndLists

section BoundedDepth

variable {α β : Type*}

/-- Literal formulas: Boolean constants, variables, or their direct negations. -/
inductive IsLiteral : Formula α → Prop
  /-- Bottom constant `0`. -/
  | bot : IsLiteral .bot
  /-- Top constant `1`. -/
  | top : IsLiteral .top
  /-- Negated bottom constant `¬0`. -/
  | compl_bot : IsLiteral (.compl .bot)
  /-- Negated top constant `¬1`. -/
  | compl_top : IsLiteral (.compl .top)
  /-- Positive variable literal `x`. -/
  | var (x : α) : IsLiteral (.var x)
  /-- Negative variable literal `¬x`. -/
  | compl_var (x : α) : IsLiteral (.compl (.var x))

/-- Width-`≤ 3` disjunctive clauses built from literals. -/
inductive IsWidth3Clause : Formula α → Prop
  /-- Single literal clause. -/
  | lit {φ : Formula α} : IsLiteral φ → IsWidth3Clause φ
  /-- Binary clause `ℓ₁ ∨ ℓ₂`. -/
  | sup₂ {φ₁ φ₂ : Formula α} : IsLiteral φ₁ → IsLiteral φ₂ → IsWidth3Clause (φ₁.sup φ₂)
  /-- Ternary clause `ℓ₁ ∨ (ℓ₂ ∨ ℓ₃)`. -/
  | sup₃ {φ₁ φ₂ φ₃ : Formula α} :
      IsLiteral φ₁ → IsLiteral φ₂ → IsLiteral φ₃ → IsWidth3Clause (φ₁.sup (φ₂.sup φ₃))

/-- Width-`≤ 3` conjunctive terms built from literals. -/
inductive IsWidth3Term : Formula α → Prop
  /-- Single literal term. -/
  | lit {φ : Formula α} : IsLiteral φ → IsWidth3Term φ
  /-- Binary term `ℓ₁ ∧ ℓ₂`. -/
  | inf₂ {φ₁ φ₂ : Formula α} : IsLiteral φ₁ → IsLiteral φ₂ → IsWidth3Term (φ₁.inf φ₂)
  /-- Ternary term `ℓ₁ ∧ (ℓ₂ ∧ ℓ₃)`. -/
  | inf₃ {φ₁ φ₂ φ₃ : Formula α} :
      IsLiteral φ₁ → IsLiteral φ₂ → IsLiteral φ₃ → IsWidth3Term (φ₁.inf (φ₂.inf φ₃))

/-- $\Pi$-depth-$1$ ($\Pi_1^{\le 3}$ / $3$-$\mathrm{CNF}$) De Morgan formulas: conjunctions of
constants and width-`≤ 3` clauses. -/
inductive IsPiDepthOne : Formula α → Prop
  /-- Bottom constant `0`. -/
  | bot : IsPiDepthOne .bot
  /-- Top constant `1`. -/
  | top : IsPiDepthOne .top
  /-- Any width-`≤ 3` clause has $\Pi$-depth `1`. -/
  | clause {φ : Formula α} : IsWidth3Clause φ → IsPiDepthOne φ
  /-- Binary conjunction preserves $\Pi$-depth `1`. -/
  | inf {φ₁ φ₂ : Formula α} : IsPiDepthOne φ₁ → IsPiDepthOne φ₂ → IsPiDepthOne (φ₁.inf φ₂)

/-- $\Sigma$-depth-$1$ ($\Sigma_1^{\le 3}$) De Morgan formulas: disjunctions of constants,
width-`≤ 3` terms, and negations of $\Pi$-depth-$1$ formulas. -/
inductive IsSigmaDepthOne : Formula α → Prop
  /-- Bottom constant `0`. -/
  | bot : IsSigmaDepthOne .bot
  /-- Top constant `1`. -/
  | top : IsSigmaDepthOne .top
  /-- Any width-`≤ 3` term has $\Sigma$-depth `1`. -/
  | term {φ : Formula α} : IsWidth3Term φ → IsSigmaDepthOne φ
  /-- Negation of a $\Pi$-depth-$1$ formula has $\Sigma$-depth `1`. -/
  | compl_pi {ψ : Formula α} : IsPiDepthOne ψ → IsSigmaDepthOne ψ.compl
  /-- Binary disjunction preserves $\Sigma$-depth `1`. -/
  | sup {φ₁ φ₂ : Formula α} : IsSigmaDepthOne φ₁ → IsSigmaDepthOne φ₂ → IsSigmaDepthOne (φ₁.sup φ₂)

/-- `IsLiteral` is preserved under `Formula.mapInput`. -/
theorem IsLiteral.mapInput (f : α → β) {φ : Formula α} (h : φ.IsLiteral) :
    (φ.mapInput f).IsLiteral := by
  cases h with
  | bot => exact .bot | top => exact .top | compl_bot => exact .compl_bot
  | compl_top => exact .compl_top | var x => exact .var (f x)
  | compl_var x => exact .compl_var (f x)

/-- `IsWidth3Clause` is preserved under `Formula.mapInput`. -/
theorem IsWidth3Clause.mapInput (f : α → β) {φ : Formula α} (h : φ.IsWidth3Clause) :
    (φ.mapInput f).IsWidth3Clause := by
  cases h with
  | lit h₁ => exact .lit (h₁.mapInput f)
  | sup₂ h₁ h₂ => exact .sup₂ (h₁.mapInput f) (h₂.mapInput f)
  | sup₃ h₁ h₂ h₃ => exact .sup₃ (h₁.mapInput f) (h₂.mapInput f) (h₃.mapInput f)

/-- `IsWidth3Term` is preserved under `Formula.mapInput`. -/
theorem IsWidth3Term.mapInput (f : α → β) {φ : Formula α} (h : φ.IsWidth3Term) :
    (φ.mapInput f).IsWidth3Term := by
  cases h with
  | lit h₁ => exact .lit (h₁.mapInput f)
  | inf₂ h₁ h₂ => exact .inf₂ (h₁.mapInput f) (h₂.mapInput f)
  | inf₃ h₁ h₂ h₃ => exact .inf₃ (h₁.mapInput f) (h₂.mapInput f) (h₃.mapInput f)

/-- `IsPiDepthOne` is preserved under `Formula.mapInput`. -/
theorem IsPiDepthOne.mapInput (f : α → β) {φ : Formula α} (h : φ.IsPiDepthOne) :
    (φ.mapInput f).IsPiDepthOne := by
  induction h with
  | bot => exact .bot | top => exact .top
  | clause hc => exact .clause (hc.mapInput f)
  | inf _ _ ih₁ ih₂ => exact .inf ih₁ ih₂

/-- `IsSigmaDepthOne` is preserved under `Formula.mapInput`. -/
theorem IsSigmaDepthOne.mapInput (f : α → β) {φ : Formula α} (h : φ.IsSigmaDepthOne) :
    (φ.mapInput f).IsSigmaDepthOne := by
  induction h with
  | bot => exact .bot | top => exact .top
  | term ht => exact .term (ht.mapInput f)
  | compl_pi hp => exact .compl_pi (hp.mapInput f)
  | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂

/-- Conjunction lists of $\Pi$-depth-$1$ formulas remain $\Pi$-depth-$1$. -/
lemma isPiDepthOne_conjList {L : List (Formula α)} (hL : ∀ φ ∈ L, φ.IsPiDepthOne) :
    (conjList L).IsPiDepthOne := by
  induction L with
  | nil => exact .top
  | cons φ L ih =>
    exact .inf (hL φ (List.mem_cons_self ..)) (ih fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem _ hψ))

/-- Disjunction lists of $\Sigma$-depth-$1$ formulas remain $\Sigma$-depth-$1$. -/
lemma isSigmaDepthOne_disjList {L : List (Formula α)} (hL : ∀ φ ∈ L, φ.IsSigmaDepthOne) :
    (disjList L).IsSigmaDepthOne := by
  induction L with
  | nil => exact .bot
  | cons φ L ih =>
    exact .sup (hL φ (List.mem_cons_self ..)) (ih fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem _ hψ))

end BoundedDepth

end Formula

/-! ### Tseitin $3$-$\mathrm{CNF}$ Compilation of `Circuit (Fin m)` -/

/-- Truth assignment on `ℕ` placing `x : Fin m → Bool` on `[0, m)` and `y : Fin s → Bool` on
`[m, m + s)`, defaulting to `false` elsewhere. -/
def tseitinEnv {m s : ℕ} (x : Fin m → Bool) (y : Fin s → Bool) (v : ℕ) : Bool :=
  if h₁ : v < m then x ⟨v, h₁⟩ else if h₂ : v - m < s then y ⟨v - m, h₂⟩ else false

lemma tseitinEnv_def {m s : ℕ} (x : Fin m → Bool) (y : Fin s → Bool) (v : ℕ) :
    tseitinEnv x y v =
      if h₁ : v < m then x ⟨v, h₁⟩ else if h₂ : v - m < s then y ⟨v - m, h₂⟩ else false := rfl

@[simp, grind =] lemma tseitinEnv_left {m s : ℕ} (x : Fin m → Bool) (y : Fin s → Bool)
    (i : Fin m) : tseitinEnv x y i.val = x i := by simp [tseitinEnv, i.isLt]

@[simp, grind =] lemma tseitinEnv_right {m s : ℕ} (x : Fin m → Bool) (y : Fin s → Bool)
    (k : Fin s) : tseitinEnv x y (m + k.val) = y k := by
  simp [tseitinEnv, show ¬ (m + k.val < m) by omega, k.isLt]

namespace Circuit

section Tseitin

/-- Positive literal formula associated to a stage-`k` wire over `Fin m`. -/
def wirePosLit (m : ℕ) {k : ℕ} : Wire (Fin m) k → Formula ℕ
  | .const false => .bot | .const true => .top
  | .input i => .var i.val | .gate j => .var (m + j.val)

/-- Negated literal formula associated to a stage-`k` wire over `Fin m`. -/
def wireNegLit (m : ℕ) {k : ℕ} : Wire (Fin m) k → Formula ℕ
  | .const false => .top | .const true => .bot
  | .input i => .compl (.var i.val) | .gate j => .compl (.var (m + j.val))

private lemma isLiteral_wirePosLit (m : ℕ) {k : ℕ} (w : Wire (Fin m) k) :
    (wirePosLit m w).IsLiteral := by
  cases w with
  | const b => cases b <;> [exact .bot; exact .top]
  | input i => exact .var i.val | gate j => exact .var (m + j.val)

private lemma isLiteral_wireNegLit (m : ℕ) {k : ℕ} (w : Wire (Fin m) k) :
    (wireNegLit m w).IsLiteral := by
  cases w with
  | const b => cases b <;> [exact .top; exact .bot]
  | input i => exact .compl_var i.val | gate j => exact .compl_var (m + j.val)

private lemma eval_wirePosLit (m : ℕ) {k : ℕ} (w : Wire (Fin m) k) (σ : ℕ → Bool) :
    (wirePosLit m w).eval σ =
      w.evalVal (fun i : Fin m ↦ σ i.val) (fun j : Fin k ↦ σ (m + j.val)) := by
  cases w with | const b => cases b <;> rfl | input _ => rfl | gate _ => rfl

private lemma eval_wireNegLit (m : ℕ) {k : ℕ} (w : Wire (Fin m) k) (σ : ℕ → Bool) :
    (wireNegLit m w).eval σ = !((wirePosLit m w).eval σ) := by
  cases w with | const b => cases b <;> rfl | input _ => rfl | gate _ => rfl

private lemma vars_wirePosLit_lt {m s k : ℕ} (hk : k ≤ s) (w : Wire (Fin m) k)
    {v : ℕ} (hv : v ∈ (wirePosLit m w).vars) : v < m + s := by
  cases w with
  | const b => cases b <;> simp [wirePosLit] at hv
  | input i => simp only [wirePosLit, Formula.vars_var, Finset.mem_singleton] at hv; omega
  | gate j => simp only [wirePosLit, Formula.vars_var, Finset.mem_singleton] at hv; omega

private lemma vars_wireNegLit_lt {m s k : ℕ} (hk : k ≤ s) (w : Wire (Fin m) k)
    {v : ℕ} (hv : v ∈ (wireNegLit m w).vars) : v < m + s := by
  cases w with
  | const b => cases b <;> simp [wireNegLit] at hv
  | input i =>
    simp only [wireNegLit, Formula.vars_compl, Formula.vars_var, Finset.mem_singleton] at hv; omega
  | gate j =>
    simp only [wireNegLit, Formula.vars_compl, Formula.vars_var, Finset.mem_singleton] at hv; omega

private lemma gateSize_wirePosLit (m : ℕ) {k : ℕ} (w : Wire (Fin m) k) :
    (wirePosLit m w).gateSize = 0 := by
  cases w with | const b => cases b <;> rfl | input _ => rfl | gate _ => rfl

private lemma gateSize_wireNegLit_le (m : ℕ) {k : ℕ} (w : Wire (Fin m) k) :
    (wireNegLit m w).gateSize ≤ 1 := by
  cases w with | const b => cases b <;> simp [wireNegLit] | input _ => rfl | gate _ => rfl

/-- Width-$3$ CNF block enforcing equivalence between gate variable `gIdx` and gate `g`. -/
def tseitinGateBlock (m : ℕ) {k : ℕ} (gIdx : ℕ) : Gate (Fin m) k → Formula ℕ
  | .compl w =>
    let gp : Formula ℕ := .var gIdx
    let gn : Formula ℕ := .compl (.var gIdx)
    (gp.sup (wirePosLit m w)).inf (gn.sup (wireNegLit m w))
  | .inf w₁ w₂ =>
    let gp : Formula ℕ := .var gIdx
    let gn : Formula ℕ := .compl (.var gIdx)
    (gn.sup (wirePosLit m w₁)).inf
      ((gn.sup (wirePosLit m w₂)).inf (gp.sup ((wireNegLit m w₁).sup (wireNegLit m w₂))))
  | .sup w₁ w₂ =>
    let gp : Formula ℕ := .var gIdx
    let gn : Formula ℕ := .compl (.var gIdx)
    (gp.sup (wireNegLit m w₁)).inf
      ((gp.sup (wireNegLit m w₂)).inf (gn.sup ((wirePosLit m w₁).sup (wirePosLit m w₂))))

private lemma isPiDepthOne_tseitinGateBlock (m : ℕ) {k : ℕ} (gIdx : ℕ) (g : Gate (Fin m) k) :
    (tseitinGateBlock m gIdx g).IsPiDepthOne := by
  cases g with
  | compl w =>
    exact .inf (.clause (.sup₂ (.var gIdx) (isLiteral_wirePosLit m w)))
      (.clause (.sup₂ (.compl_var gIdx) (isLiteral_wireNegLit m w)))
  | inf w₁ w₂ =>
    exact .inf (.clause (.sup₂ (.compl_var gIdx) (isLiteral_wirePosLit m w₁)))
      (.inf (.clause (.sup₂ (.compl_var gIdx) (isLiteral_wirePosLit m w₂)))
        (.clause (.sup₃ (.var gIdx) (isLiteral_wireNegLit m w₁) (isLiteral_wireNegLit m w₂))))
  | sup w₁ w₂ =>
    exact .inf (.clause (.sup₂ (.var gIdx) (isLiteral_wireNegLit m w₁)))
      (.inf (.clause (.sup₂ (.var gIdx) (isLiteral_wireNegLit m w₂)))
        (.clause (.sup₃ (.compl_var gIdx) (isLiteral_wirePosLit m w₁) (isLiteral_wirePosLit m w₂))))

private lemma vars_tseitinGateBlock_lt {m s k : ℕ} (hk : k < s) (g : Gate (Fin m) k)
    {v : ℕ} (hv : v ∈ (tseitinGateBlock m (m + k) g).vars) : v < m + s := by
  have hle : k ≤ s := Nat.le_of_lt hk
  cases g with
  | compl w =>
    simp only [tseitinGateBlock, Formula.vars_inf, Formula.vars_sup, Formula.vars_compl,
      Formula.vars_var, Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with (rfl | hw) | (rfl | hw)
    · omega
    · exact vars_wirePosLit_lt hle w hw
    · omega
    · exact vars_wireNegLit_lt hle w hw
  | inf w₁ w₂ =>
    simp only [tseitinGateBlock, Formula.vars_inf, Formula.vars_sup, Formula.vars_compl,
      Formula.vars_var, Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with (rfl | hw) | ((rfl | hw) | (rfl | hw | hw))
    · omega
    · exact vars_wirePosLit_lt hle w₁ hw
    · omega
    · exact vars_wirePosLit_lt hle w₂ hw
    · omega
    · exact vars_wireNegLit_lt hle w₁ hw
    · exact vars_wireNegLit_lt hle w₂ hw
  | sup w₁ w₂ =>
    simp only [tseitinGateBlock, Formula.vars_inf, Formula.vars_sup, Formula.vars_compl,
      Formula.vars_var, Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with (rfl | hw) | ((rfl | hw) | (rfl | hw | hw))
    · omega
    · exact vars_wireNegLit_lt hle w₁ hw
    · omega
    · exact vars_wireNegLit_lt hle w₂ hw
    · omega
    · exact vars_wirePosLit_lt hle w₁ hw
    · exact vars_wirePosLit_lt hle w₂ hw

private lemma gateSize_tseitinGateBlock_le (m : ℕ) {k : ℕ} (gIdx : ℕ) (g : Gate (Fin m) k) :
    (tseitinGateBlock m gIdx g).gateSize ≤ 13 := by
  cases g with
  | compl w =>
    simp only [tseitinGateBlock, Formula.gateSize_inf, Formula.gateSize_sup, Formula.gateSize_compl,
      Formula.gateSize_var, gateSize_wirePosLit]
    have := gateSize_wireNegLit_le m w; omega
  | inf w₁ w₂ =>
    simp only [tseitinGateBlock, Formula.gateSize_inf, Formula.gateSize_sup, Formula.gateSize_compl,
      Formula.gateSize_var, gateSize_wirePosLit]
    have h₁ := gateSize_wireNegLit_le m w₁; have h₂ := gateSize_wireNegLit_le m w₂; omega
  | sup w₁ w₂ =>
    simp only [tseitinGateBlock, Formula.gateSize_inf, Formula.gateSize_sup, Formula.gateSize_compl,
      Formula.gateSize_var, gateSize_wirePosLit]
    have h₁ := gateSize_wireNegLit_le m w₁; have h₂ := gateSize_wireNegLit_le m w₂; omega

private lemma eval_tseitinGateBlock_iff (m : ℕ) {k : ℕ} (gIdx : ℕ) (g : Gate (Fin m) k)
    (σ : ℕ → Bool) :
    (tseitinGateBlock m gIdx g).eval σ = true ↔
      σ gIdx = g.evalVal (fun i : Fin m ↦ σ i.val) (fun j : Fin k ↦ σ (m + j.val)) := by
  cases g with
  | compl w =>
    simp only [tseitinGateBlock, Formula.eval_inf, Formula.eval_sup, Formula.eval_compl,
      Formula.eval_var, eval_wireNegLit, eval_wirePosLit, Gate.evalVal_compl, Bool.inf_eq_band,
      Bool.sup_eq_bor, Bool.compl_eq_bnot]
    generalize σ gIdx = b
    generalize w.evalVal (fun i : Fin m ↦ σ i.val) (fun j : Fin k ↦ σ (m + j.val)) = u
    cases b <;> cases u <;> decide
  | inf w₁ w₂ =>
    simp only [tseitinGateBlock, Formula.eval_inf, Formula.eval_sup, Formula.eval_compl,
      Formula.eval_var, eval_wireNegLit, eval_wirePosLit, Gate.evalVal_inf, Bool.inf_eq_band,
      Bool.sup_eq_bor, Bool.compl_eq_bnot]
    generalize σ gIdx = b
    generalize w₁.evalVal (fun i : Fin m ↦ σ i.val) (fun j : Fin k ↦ σ (m + j.val)) = u₁
    generalize w₂.evalVal (fun i : Fin m ↦ σ i.val) (fun j : Fin k ↦ σ (m + j.val)) = u₂
    cases b <;> cases u₁ <;> cases u₂ <;> decide
  | sup w₁ w₂ =>
    simp only [tseitinGateBlock, Formula.eval_inf, Formula.eval_sup, Formula.eval_compl,
      Formula.eval_var, eval_wireNegLit, eval_wirePosLit, Gate.evalVal_sup, Bool.inf_eq_band,
      Bool.sup_eq_bor, Bool.compl_eq_bnot]
    generalize σ gIdx = b
    generalize w₁.evalVal (fun i : Fin m ↦ σ i.val) (fun j : Fin k ↦ σ (m + j.val)) = u₁
    generalize w₂.evalVal (fun i : Fin m ↦ σ i.val) (fun j : Fin k ↦ σ (m + j.val)) = u₂
    cases b <;> cases u₁ <;> cases u₂ <;> decide

/-- Canonical $3$-$\mathrm{CNF}$ ($\Pi$-depth-$1$) Tseitin formula translating `C : Circuit (Fin m)`
over primary variables `0, ..., m - 1` and gate variables `m, ..., m + C.size - 1`. -/
def tseitinFormula {m : ℕ} (C : Circuit (Fin m)) : Formula ℕ :=
  Formula.conjList
    (((List.finRange C.size).map fun k ↦ tseitinGateBlock m (m + k.val) (C.gates k)) ++
      [wirePosLit m C.output])

lemma tseitinFormula_def {m : ℕ} (C : Circuit (Fin m)) :
    C.tseitinFormula =
      Formula.conjList
        (((List.finRange C.size).map fun k ↦ tseitinGateBlock m (m + k.val) (C.gates k)) ++
          [wirePosLit m C.output]) := rfl

/-- `C.tseitinFormula` always belongs to `Formula.IsPiDepthOne`. -/
theorem isPiDepthOne_tseitinFormula {m : ℕ} (C : Circuit (Fin m)) :
    C.tseitinFormula.IsPiDepthOne := by
  refine Formula.isPiDepthOne_conjList fun φ hφ ↦ ?_
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton] at hφ
  rcases hφ with ⟨k, rfl⟩ | rfl
  · exact isPiDepthOne_tseitinGateBlock m (m + k.val) (C.gates k)
  · exact .clause (.lit (isLiteral_wirePosLit m C.output))

/-- Every variable occurring in `C.tseitinFormula` is strictly less than `m + C.size`. -/
theorem vars_tseitinFormula_lt {m : ℕ} (C : Circuit (Fin m)) {v : ℕ}
    (hv : v ∈ C.tseitinFormula.vars) : v < m + C.size := by
  rw [tseitinFormula_def, Formula.mem_vars_conjList] at hv
  rcases hv with ⟨φ, hφ, hvφ⟩
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton] at hφ
  rcases hφ with ⟨k, rfl⟩ | rfl
  · exact vars_tseitinGateBlock_lt k.isLt (C.gates k) hvφ
  · exact vars_wirePosLit_lt le_rfl C.output hvφ

private lemma gateSize_conjList_append_le {α : Type*} (L : List (Formula α)) (ψ : Formula α)
    {c : ℕ} (hc : ∀ φ ∈ L, φ.gateSize ≤ c) :
    (Formula.conjList (L ++ [ψ])).gateSize ≤ (c + 1) * L.length + ψ.gateSize + 1 := by
  induction L with
  | nil => simp [Formula.conjList]
  | cons φ L ih =>
    simp only [List.cons_append, Formula.conjList_cons, Formula.gateSize_inf, List.length_cons]
    have h₁ := hc φ (List.mem_cons_self ..)
    have h₂ := ih (fun χ hχ ↦ hc χ (List.mem_cons_of_mem _ hχ))
    rw [Nat.mul_succ]; omega

/-- Linear internal gate-count bound for `C.tseitinFormula`: `gateSize ≤ 14 * C.size + 2`. -/
theorem gateSize_tseitinFormula_le {m : ℕ} (C : Circuit (Fin m)) :
    C.tseitinFormula.gateSize ≤ 14 * C.size + 2 := by
  rw [tseitinFormula_def]
  have hle := gateSize_conjList_append_le
    ((List.finRange C.size).map fun k ↦ tseitinGateBlock m (m + k.val) (C.gates k))
    (wirePosLit m C.output)
    (fun φ hφ ↦ by
      rcases List.mem_map.mp hφ with ⟨k, _, rfl⟩
      exact gateSize_tseitinGateBlock_le m (m + k.val) (C.gates k))
  simp only [List.length_map, List.length_finRange, gateSize_wirePosLit] at hle
  omega

/-- Any assignment `σ : ℕ → Bool` satisfying `C.tseitinFormula` uniquely forces `σ (m + k.val)` to
equal `C.gateVal (fun i ↦ σ i.val) k` at every gate `k : Fin C.size`. -/
theorem gateVal_eq_of_eval_tseitinFormula {m : ℕ} (C : Circuit (Fin m)) {σ : ℕ → Bool}
    (h : C.tseitinFormula.eval σ = true) (k : Fin C.size) :
    σ (m + k.val) = C.gateVal (fun i : Fin m ↦ σ i.val) k := by
  rw [tseitinFormula_def, Formula.eval_conjList_bool] at h
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind n ih =>
    subst hn
    have hblk := h (tseitinGateBlock m (m + k.val) (C.gates k))
      (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))
    rw [eval_tseitinGateBlock_iff] at hblk
    rw [hblk, C.gateVal_eq]
    congr 1; ext j
    exact ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl

/-- Evaluating `C.tseitinFormula` at the canonical gate-value extension
`tseitinEnv x (C.gateVal x)` equals `C.eval x`. -/
@[simp, grind =] theorem eval_tseitinFormula_tseitinEnv {m : ℕ} (C : Circuit (Fin m))
    (x : Fin m → Bool) :
    C.tseitinFormula.eval (tseitinEnv x (C.gateVal x)) = C.eval x := by
  set σ := tseitinEnv x (C.gateVal x)
  have hx : (fun i : Fin m ↦ σ i.val) = x := funext fun i ↦ tseitinEnv_left x (C.gateVal x) i
  have hgates : ∀ k : Fin C.size,
      (tseitinGateBlock m (m + k.val) (C.gates k)).eval σ = true := fun k ↦ by
    rw [eval_tseitinGateBlock_iff, hx]
    have hg : σ (m + k.val) = C.gateVal x k := tseitinEnv_right x (C.gateVal x) k
    rw [hg, C.gateVal_eq]
    congr 1; ext j
    exact (tseitinEnv_right x (C.gateVal x) ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).symm
  have hout : (wirePosLit m C.output).eval σ = C.eval x := by
    rw [eval_wirePosLit, hx, C.eval_def, C.wireVal_def]
    congr 1; ext j
    exact tseitinEnv_right x (C.gateVal x) j
  cases hev : C.eval x with
  | true =>
    rw [tseitinFormula_def]
    refine (Formula.eval_conjList_bool _ σ).mpr fun φ hφ ↦ ?_
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hφ
    rcases hφ with ⟨k, rfl⟩ | rfl
    · exact hgates k
    · rw [hout, hev]
  | false =>
    rw [Bool.eq_false_iff]
    intro hsat
    rw [tseitinFormula_def, Formula.eval_conjList_bool] at hsat
    have ho := hsat (wirePosLit m C.output) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    rw [hout, hev] at ho
    exact Bool.false_ne_true ho

/-- Exact Tseitin equisatisfiability: `C.eval x = true` if and only if some gate assignment
`y : Fin C.size → Bool` satisfies `C.tseitinFormula` at `tseitinEnv x y`. -/
theorem exists_eval_tseitinFormula_iff {m : ℕ} (C : Circuit (Fin m)) (x : Fin m → Bool) :
    (∃ y : Fin C.size → Bool, C.tseitinFormula.eval (tseitinEnv x y) = true) ↔
      C.eval x = true := by
  constructor
  · rintro ⟨y, hy⟩
    set σ := tseitinEnv x y
    have hx : (fun i : Fin m ↦ σ i.val) = x := funext fun i ↦ tseitinEnv_left x y i
    have hg : ∀ k : Fin C.size, σ (m + k.val) = C.gateVal x k := fun k ↦ by
      simpa [hx] using C.gateVal_eq_of_eval_tseitinFormula hy k
    rw [tseitinFormula_def, Formula.eval_conjList_bool] at hy
    have ho := hy (wirePosLit m C.output) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
    rw [eval_wirePosLit, hx] at ho
    rw [C.eval_def, C.wireVal_def, ← ho]
    congr 1; ext j
    exact (hg j).symm
  · intro hx
    exact ⟨C.gateVal x, by rw [eval_tseitinFormula_tseitinEnv, hx]⟩

/-- Non-vacuity witness for `Circuit.tseitinFormula`: the parity circuit `xorCircuit` compiles to a
$\Pi$-depth-$1$ formula satisfiable on `(true, false)` and unsatisfiable on `(true, true)`. -/
theorem exists_tseitinFormula_sat_and_unsat :
    ∃ C : Circuit (Fin 2),
      (∃ y : Fin C.size → Bool,
        C.tseitinFormula.eval (tseitinEnv (fun i : Fin 2 ↦ i.val == 0) y) = true) ∧
      ¬ (∃ y : Fin C.size → Bool,
        C.tseitinFormula.eval (tseitinEnv (fun _ : Fin 2 ↦ true) y) = true) := by
  refine ⟨xorCircuit, ?_, ?_⟩
  · rw [exists_eval_tseitinFormula_iff, computes_xorCircuit]
    decide
  · rw [exists_eval_tseitinFormula_iff, computes_xorCircuit]
    decide

end Tseitin

end Circuit

end BooleanCircuit
