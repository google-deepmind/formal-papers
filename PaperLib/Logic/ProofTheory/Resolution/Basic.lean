module

public import PaperLib.Combinatorics.BooleanFunction.Literal
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Propositional Resolution: Syntax, Completeness, and Boundary Width

Core propositional Resolution over a universe-polymorphic variable type `α : Type u`:
literals, clauses, CNF formulas, the Resolution inference rule, derivations and refutations,
refutational soundness and completeness on finite variable types, extremal width/size, and the
Ben-Sasson–Wigderson boundary-expansion width lower bound under standard Lean axioms.

## Main declarations

* `PropositionalResolution.Literal`, `PropositionalResolution.Literal.neg`,
  `PropositionalResolution.Literal.eval`, `PropositionalResolution.Literal.equivProd`,
  `PropositionalResolution.Literal.card_literal`, `PropositionalResolution.equivBooleanLiteral`:
  literals, negation, Boolean evaluation, and equivalences with `α × Bool` and
  `BooleanFunction.Literal d`.
* `PropositionalResolution.Clause`, `PropositionalResolution.CNFFormula`,
  `PropositionalResolution.evalClause`, `PropositionalResolution.clauseVars`,
  `PropositionalResolution.IsTautology`, `PropositionalResolution.Satisfies`,
  `PropositionalResolution.IsSatisfiable`, `PropositionalResolution.EntailsClause`,
  `PropositionalResolution.maxClauseWidth`: clauses, CNF formulas, and semantics.
* `PropositionalResolution.resolvent`, `PropositionalResolution.IsResolvent`,
  `PropositionalResolution.Derivation`, `PropositionalResolution.Derivation.size`,
  `PropositionalResolution.Derivation.width`, `PropositionalResolution.Refutation`,
  `PropositionalResolution.not_isSatisfiable_of_refutation`,
  `PropositionalResolution.nonempty_refutation_iff_not_isSatisfiable`,
  `PropositionalResolution.minRefutationWidth`, `PropositionalResolution.minRefutationSize`:
  Resolution derivations, refutations, soundness, completeness, and extremal width/size.
* `PropositionalResolution.restrictCNF`, `PropositionalResolution.clauseBoundary`,
  `PropositionalResolution.boundary_subset_clauseVars_of_minimal_entails`,
  `PropositionalResolution.boundary_width_lower_bound`,
  `PropositionalResolution.boundary_minRefutationWidth_lower_bound`:
  variable restrictions and the boundary-expansion width lower bound.

## References

* Wen Fang, Xianxian Li, Jun Liu, Jie Luo, Yongxin Tong, et al., *Self-Referential $K$-SAT and
  the Finite Analogue of Gödel's Incompleteness Theorem*, arXiv:2607.01671 (2026) (source
  licensed under CC BY 4.0).
-/

public section

universe u

namespace PropositionalResolution

/-! ### Syntax and Semantics -/

section Syntax

/-- A propositional literal over variable type `α`, pairing `var : α` with `polarity : Bool`. -/
@[ext]
structure Literal (α : Type u) where
  /-- The underlying propositional variable. -/
  var : α
  /-- The polarity (`true` for positive, `false` for negated). -/
  polarity : Bool
  deriving DecidableEq, Repr

namespace Literal

variable {α : Type u}

/-- Negates the polarity of a literal while keeping its variable fixed. -/
def neg (l : Literal α) : Literal α := ⟨l.var, !l.polarity⟩

/-- Definitional unfolding of `PropositionalResolution.Literal.neg`. -/
theorem neg_def : (neg : Literal α → Literal α) = fun l ↦ ⟨l.var, !l.polarity⟩ := by rfl

@[simp] theorem neg_var (l : Literal α) : l.neg.var = l.var := by rfl

@[simp] theorem neg_polarity (l : Literal α) : l.neg.polarity = !l.polarity := by rfl

@[simp] theorem neg_neg (l : Literal α) : l.neg.neg = l := by cases l; simp [neg]

/-- Evaluates a literal `l` under a Boolean assignment `σ : α → Bool`. -/
def eval (l : Literal α) (σ : α → Bool) : Bool := σ l.var == l.polarity

/-- Unapplied definitional unfolding of `PropositionalResolution.Literal.eval`. -/
theorem eval_def :
    (eval : Literal α → (α → Bool) → Bool) = fun l σ ↦ (σ l.var == l.polarity) := by rfl

/-- Applied definitional unfolding of `PropositionalResolution.Literal.eval`. -/
theorem eval_apply (l : Literal α) (σ : α → Bool) : l.eval σ = (σ l.var == l.polarity) := by rfl

@[simp] theorem eval_eq_true_iff (l : Literal α) (σ : α → Bool) :
    l.eval σ = true ↔ σ l.var = l.polarity := by simp [eval]

@[simp] theorem eval_eq_false_iff (l : Literal α) (σ : α → Bool) :
    l.eval σ = false ↔ σ l.var ≠ l.polarity := by simp [eval]

@[simp] theorem eval_mk_true (v : α) (σ : α → Bool) : (Literal.mk v true).eval σ = σ v := by
  simp [eval]

@[simp] theorem eval_mk_false (v : α) (σ : α → Bool) : (Literal.mk v false).eval σ = !σ v := by
  simp [eval]

@[simp] theorem eval_neg (l : Literal α) (σ : α → Bool) : l.neg.eval σ = !l.eval σ := by
  rcases l with ⟨v, _ | _⟩ <;> simp [eval, neg]

/-- Canonical equivalence between `Literal α` and `α × Bool`. -/
def equivProd : Literal α ≃ α × Bool where
  toFun l := (l.var, l.polarity)
  invFun p := ⟨p.1, p.2⟩
  left_inv l := by cases l; rfl
  right_inv p := by cases p; rfl

/-- Definitional unfolding of `PropositionalResolution.Literal.equivProd`. -/
theorem equivProd_def :
    (equivProd : Literal α ≃ α × Bool) =
      ⟨fun l ↦ (l.var, l.polarity), fun p ↦ ⟨p.1, p.2⟩,
        fun l ↦ by cases l; rfl, fun p ↦ by cases p; rfl⟩ := by rfl

@[simp] theorem equivProd_apply (l : Literal α) : equivProd l = (l.var, l.polarity) := by rfl

@[simp] theorem equivProd_symm_apply (p : α × Bool) :
    (equivProd : Literal α ≃ α × Bool).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Finite type instance on `Literal α` induced by `equivProd`. -/
instance instFintype [Fintype α] : Fintype (Literal α) :=
  Fintype.ofEquiv (α × Bool) equivProd.symm

/-- There are `2 * Fintype.card α` literals over a finite variable type `α`. -/
theorem card_literal [Fintype α] : Fintype.card (Literal α) = 2 * Fintype.card α := by
  rw [Fintype.card_congr (equivProd : Literal α ≃ α × Bool), Fintype.card_prod, Fintype.card_bool,
    mul_comm]

end Literal

/-- Canonical equivalence between `Literal (Fin d)` and `BooleanFunction.Literal d`. -/
def equivBooleanLiteral (d : ℕ) : Literal (Fin d) ≃ BooleanFunction.Literal d where
  toFun l := ⟨l.var, l.polarity⟩
  invFun l := ⟨l.var, l.polarity⟩
  left_inv l := by cases l; rfl
  right_inv l := by cases l; rfl

/-- Definitional unfolding of `PropositionalResolution.equivBooleanLiteral`. -/
theorem equivBooleanLiteral_def (d : ℕ) :
    equivBooleanLiteral d =
      ⟨fun l ↦ ⟨l.var, l.polarity⟩, fun l ↦ ⟨l.var, l.polarity⟩,
        fun l ↦ by cases l; rfl, fun l ↦ by cases l; rfl⟩ := by rfl

@[simp] theorem equivBooleanLiteral_apply (d : ℕ) (l : Literal (Fin d)) :
    equivBooleanLiteral d l = ⟨l.var, l.polarity⟩ := by rfl

@[simp] theorem equivBooleanLiteral_symm_apply (d : ℕ) (l : BooleanFunction.Literal d) :
    (equivBooleanLiteral d).symm l = ⟨l.var, l.polarity⟩ := by rfl

/-- Evaluation agrees with `BooleanFunction.Literal.eval` under `equivBooleanLiteral`. -/
theorem eval_equivBooleanLiteral (d : ℕ) (l : Literal (Fin d)) (σ : Fin d → Bool) :
    (equivBooleanLiteral d l).eval σ = l.eval σ := by cases l; rfl

/-- A propositional clause is a finite set (disjunction) of literals. -/
abbrev Clause (α : Type u) := Finset (Literal α)

/-- A CNF formula is a finite set (conjunction) of clauses. -/
abbrev CNFFormula (α : Type u) := Finset (Clause α)

variable {α : Type u}

/-- Evaluates a clause `C` (disjunction of its literals) under an assignment `σ`. -/
def evalClause (C : Clause α) (σ : α → Bool) : Bool :=
  by classical exact decide (∃ l ∈ C, l.eval σ = true)

/-- Definitional unfolding of `PropositionalResolution.evalClause`. -/
theorem evalClause_def :
    (evalClause : Clause α → (α → Bool) → Bool) =
      fun C σ ↦ by classical exact decide (∃ l ∈ C, l.eval σ = true) := by rfl

@[simp] theorem evalClause_eq_true_iff (C : Clause α) (σ : α → Bool) :
    evalClause C σ = true ↔ ∃ l ∈ C, l.eval σ = true := by classical simp [evalClause]

@[simp] theorem evalClause_eq_false_iff (C : Clause α) (σ : α → Bool) :
    evalClause C σ = false ↔ ∀ l ∈ C, l.eval σ = false := by classical simp [evalClause]

@[simp] theorem evalClause_empty (σ : α → Bool) : evalClause (∅ : Clause α) σ = false := by simp

/-- The finite set of variables occurring in a clause `C`. -/
def clauseVars [DecidableEq α] (C : Clause α) : Finset α := C.image Literal.var

/-- Definitional unfolding of `PropositionalResolution.clauseVars`. -/
theorem clauseVars_def [DecidableEq α] :
    (clauseVars : Clause α → Finset α) = fun C ↦ C.image Literal.var := by rfl

@[simp] theorem mem_clauseVars [DecidableEq α] {C : Clause α} {v : α} :
    v ∈ clauseVars C ↔ ∃ l ∈ C, l.var = v := by simp [clauseVars]

@[simp] theorem clauseVars_empty [DecidableEq α] : clauseVars (∅ : Clause α) = ∅ := by
  simp [clauseVars]

/-- A clause is a tautology if it contains both polarities of some variable. -/
def IsTautology (C : Clause α) : Prop :=
  ∃ v : α, (⟨v, true⟩ : Literal α) ∈ C ∧ (⟨v, false⟩ : Literal α) ∈ C

/-- Definitional unfolding of `PropositionalResolution.IsTautology`. -/
theorem isTautology_def :
    (IsTautology : Clause α → Prop) =
      fun C ↦ ∃ v : α, (⟨v, true⟩ : Literal α) ∈ C ∧ (⟨v, false⟩ : Literal α) ∈ C := by rfl

@[simp] theorem isTautology_iff (C : Clause α) :
    IsTautology C ↔ ∃ v : α, (⟨v, true⟩ : Literal α) ∈ C ∧ (⟨v, false⟩ : Literal α) ∈ C := by
  rfl

theorem not_isTautology_empty : ¬ IsTautology (∅ : Clause α) := by simp [IsTautology]

/-- A non-tautological clause contains at most one literal per variable. -/
theorem card_eq_card_clauseVars_of_not_isTautology [DecidableEq α] {C : Clause α}
    (hT : ¬ IsTautology C) : C.card = (clauseVars C).card := by
  symm; rw [clauseVars, Finset.card_image_iff]
  rintro ⟨v₁, b₁⟩ hl₁ ⟨v₂, b₂⟩ hl₂ hvar; dsimp at hvar; subst hvar
  cases b₁ <;> cases b₂
  · rfl
  · exact absurd ⟨v₁, hl₂, hl₁⟩ hT
  · exact absurd ⟨v₁, hl₁, hl₂⟩ hT
  · rfl

/-- An assignment `σ` satisfies a CNF formula `F` if it satisfies every clause in `F`. -/
def Satisfies (F : CNFFormula α) (σ : α → Bool) : Prop := ∀ C ∈ F, evalClause C σ = true

/-- Definitional unfolding of `PropositionalResolution.Satisfies`. -/
theorem satisfies_def :
    (Satisfies : CNFFormula α → (α → Bool) → Prop) =
      fun F σ ↦ ∀ C ∈ F, evalClause C σ = true := by rfl

@[simp] theorem satisfies_iff (F : CNFFormula α) (σ : α → Bool) :
    Satisfies F σ ↔ ∀ C ∈ F, evalClause C σ = true := by rfl

/-- A CNF formula is satisfiable if some Boolean assignment satisfies all its clauses. -/
def IsSatisfiable (F : CNFFormula α) : Prop := ∃ σ : α → Bool, Satisfies F σ

/-- Definitional unfolding of `PropositionalResolution.IsSatisfiable`. -/
theorem isSatisfiable_def :
    (IsSatisfiable : CNFFormula α → Prop) = fun F ↦ ∃ σ : α → Bool, Satisfies F σ := by rfl

@[simp] theorem isSatisfiable_iff (F : CNFFormula α) :
    IsSatisfiable F ↔ ∃ σ : α → Bool, Satisfies F σ := by rfl

/-- A CNF formula `F` semantically entails a clause `C`. -/
def EntailsClause (F : CNFFormula α) (C : Clause α) : Prop :=
  ∀ σ : α → Bool, Satisfies F σ → evalClause C σ = true

/-- Definitional unfolding of `PropositionalResolution.EntailsClause`. -/
theorem entailsClause_def :
    (EntailsClause : CNFFormula α → Clause α → Prop) =
      fun F C ↦ ∀ σ : α → Bool, Satisfies F σ → evalClause C σ = true := by rfl

@[simp] theorem entailsClause_iff (F : CNFFormula α) (C : Clause α) :
    EntailsClause F C ↔ ∀ σ : α → Bool, Satisfies F σ → evalClause C σ = true := by rfl

theorem entailsClause_empty_iff (F : CNFFormula α) :
    EntailsClause F (∅ : Clause α) ↔ ¬ IsSatisfiable F := by simp [EntailsClause, IsSatisfiable]

/-- The maximum clause width among clauses of a CNF formula `F`. -/
def maxClauseWidth (F : CNFFormula α) : ℕ := F.sup Finset.card

/-- Definitional unfolding of `PropositionalResolution.maxClauseWidth`. -/
theorem maxClauseWidth_def :
    (maxClauseWidth : CNFFormula α → ℕ) = fun F ↦ F.sup Finset.card := by rfl

theorem card_le_maxClauseWidth {F : CNFFormula α} {C : Clause α} (hC : C ∈ F) :
    C.card ≤ maxClauseWidth F := Finset.le_sup (f := Finset.card) hC

theorem maxClauseWidth_le_iff {F : CNFFormula α} {k : ℕ} :
    maxClauseWidth F ≤ k ↔ ∀ C ∈ F, C.card ≤ k := Finset.sup_le_iff

end Syntax

/-! ### Resolution Rule, Derivations, and Refutations -/

section Resolution

variable {α : Type u}

/-- The resolvent of clauses `C₁` and `C₂` on pivot variable `v`. -/
def resolvent [DecidableEq α] (C₁ C₂ : Clause α) (v : α) : Clause α :=
  (C₁.erase ⟨v, true⟩) ∪ (C₂.erase ⟨v, false⟩)

/-- Unapplied definitional unfolding of `PropositionalResolution.resolvent`. -/
theorem resolvent_def [DecidableEq α] :
    (resolvent : Clause α → Clause α → α → Clause α) =
      fun C₁ C₂ v ↦ (C₁.erase ⟨v, true⟩) ∪ (C₂.erase ⟨v, false⟩) := by rfl

/-- Applied definitional unfolding of `PropositionalResolution.resolvent`. -/
theorem resolvent_apply [DecidableEq α] (C₁ C₂ : Clause α) (v : α) :
    resolvent C₁ C₂ v = (C₁.erase ⟨v, true⟩) ∪ (C₂.erase ⟨v, false⟩) := by rfl

/-- `IsResolvent C₁ C₂ v R` holds when `⟨v, true⟩ ∈ C₁`, `⟨v, false⟩ ∈ C₂`, and
`R = resolvent C₁ C₂ v`. -/
def IsResolvent [DecidableEq α] (C₁ C₂ : Clause α) (v : α) (R : Clause α) : Prop :=
  (⟨v, true⟩ : Literal α) ∈ C₁ ∧ (⟨v, false⟩ : Literal α) ∈ C₂ ∧ R = resolvent C₁ C₂ v

/-- Definitional unfolding of `PropositionalResolution.IsResolvent`. -/
theorem isResolvent_def [DecidableEq α] :
    (IsResolvent : Clause α → Clause α → α → Clause α → Prop) =
      fun C₁ C₂ v R ↦
        (⟨v, true⟩ : Literal α) ∈ C₁ ∧ (⟨v, false⟩ : Literal α) ∈ C₂ ∧
          R = resolvent C₁ C₂ v := by rfl

@[simp] theorem isResolvent_iff [DecidableEq α] (C₁ C₂ : Clause α) (v : α) (R : Clause α) :
    IsResolvent C₁ C₂ v R ↔
      (⟨v, true⟩ : Literal α) ∈ C₁ ∧ (⟨v, false⟩ : Literal α) ∈ C₂ ∧ R = resolvent C₁ C₂ v := by
  rfl

/-- Soundness of a single resolution inference step under an assignment `σ`. -/
theorem evalClause_of_isResolvent [DecidableEq α] {C₁ C₂ R : Clause α} {v : α} {σ : α → Bool}
    (h₁ : evalClause C₁ σ = true) (h₂ : evalClause C₂ σ = true) (hR : IsResolvent C₁ C₂ v R) :
    evalClause R σ = true := by
  rcases hR with ⟨_, _, rfl⟩; rw [evalClause_eq_true_iff] at h₁ h₂ ⊢
  cases hv : σ v
  · rcases h₁ with ⟨l, hl, hval⟩
    exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr
      ⟨fun h ↦ by subst h; simp [hv] at hval, hl⟩), hval⟩
  · rcases h₂ with ⟨l, hl, hval⟩
    exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr
      ⟨fun h ↦ by subst h; simp [hv] at hval, hl⟩), hval⟩

/-- Resolution preserves semantic entailment from a CNF formula `G`. -/
theorem entailsClause_of_isResolvent [DecidableEq α] {G : CNFFormula α} {C₁ C₂ R : Clause α}
    {v : α} (h₁ : EntailsClause G C₁) (h₂ : EntailsClause G C₂) (hR : IsResolvent C₁ C₂ v R) :
    EntailsClause G R :=
  fun σ hσ ↦ evalClause_of_isResolvent (h₁ σ hσ) (h₂ σ hσ) hR

/-- A propositional Resolution derivation from a CNF formula `F`. -/
structure Derivation [DecidableEq α] (F : CNFFormula α) where
  /-- The ordered list of clauses in the derivation. -/
  steps : List (Clause α)
  /-- Every clause in `steps` is either in `F` or resolved from two strictly earlier steps. -/
  valid : ∀ i : Fin steps.length,
    steps[i] ∈ F ∨
      ∃ (j k : Fin steps.length) (v : α),
        j.val < i.val ∧ k.val < i.val ∧ IsResolvent steps[j] steps[k] v steps[i]

/-- The size (number of steps) of a Resolution derivation. -/
def Derivation.size [DecidableEq α] {F : CNFFormula α} (π : Derivation F) : ℕ := π.steps.length

/-- Unapplied definitional unfolding of `PropositionalResolution.Derivation.size`. -/
theorem Derivation.size_def [DecidableEq α] {F : CNFFormula α} :
    (Derivation.size : Derivation F → ℕ) = fun π ↦ π.steps.length := by rfl

/-- Applied equality `π.size = π.steps.length`. -/
@[simp] theorem Derivation.size_eq_length [DecidableEq α] {F : CNFFormula α}
    (π : Derivation F) : π.size = π.steps.length := by rfl

/-- The width (maximum clause cardinality) of a Resolution derivation. -/
def Derivation.width [DecidableEq α] {F : CNFFormula α} (π : Derivation F) : ℕ :=
  (π.steps.map Finset.card).foldr max 0

/-- Unapplied definitional unfolding of `PropositionalResolution.Derivation.width`. -/
theorem Derivation.width_def [DecidableEq α] {F : CNFFormula α} :
    (Derivation.width : Derivation F → ℕ) =
      fun π ↦ (π.steps.map Finset.card).foldr max 0 := by rfl

/-- Applied equality `π.width = (π.steps.map Finset.card).foldr max 0`. -/
theorem Derivation.width_apply [DecidableEq α] {F : CNFFormula α} (π : Derivation F) :
    π.width = (π.steps.map Finset.card).foldr max 0 := by rfl

/-- The empty derivation has width `0`. -/
@[simp] theorem Derivation.width_eq_zero_of_steps_nil [DecidableEq α] {F : CNFFormula α}
    (π : Derivation F) (h : π.steps = []) : π.width = 0 := by
  rw [Derivation.width, h]; rfl

private theorem le_foldr_max_of_mem : ∀ {l : List ℕ} {a : ℕ}, a ∈ l → a ≤ l.foldr max 0
  | [], _, h => absurd h (by simp)
  | _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max_of_mem h).trans (le_max_right _ _)

private theorem foldr_max_le_iff {l : List ℕ} {w : ℕ} :
    l.foldr max 0 ≤ w ↔ ∀ a ∈ l, a ≤ w := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- Every clause appearing in a derivation has cardinality bounded by `π.width`. -/
@[simp] theorem Derivation.card_le_width_of_mem [DecidableEq α] {F : CNFFormula α}
    (π : Derivation F) {C : Clause α} (hC : C ∈ π.steps) : C.card ≤ π.width :=
  le_foldr_max_of_mem (List.mem_map.mpr ⟨C, hC, rfl⟩)

/-- A derivation has width at most `w` iff every clause in it has cardinality at most `w`. -/
theorem Derivation.width_le_iff [DecidableEq α] {F : CNFFormula α} (π : Derivation F) {w : ℕ} :
    π.width ≤ w ↔ ∀ C ∈ π.steps, C.card ≤ w := by
  rw [Derivation.width, foldr_max_le_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Every clause derived by a Resolution derivation from `F` is semantically entailed by `F`. -/
theorem Derivation.entailsClause_of_mem [DecidableEq α] {F : CNFFormula α} (π : Derivation F)
    {C : Clause α} (hC : C ∈ π.steps) : EntailsClause F C := by
  suffices h : ∀ n (hn : n < π.steps.length), EntailsClause F π.steps[n] by
    rcases List.getElem_of_mem hC with ⟨i, hi, rfl⟩; exact h i hi
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases π.valid ⟨n, hn⟩ with hmem | ⟨j, k, v, hj, hk, hres⟩
    · exact fun σ hσ ↦ hσ _ hmem
    · exact entailsClause_of_isResolvent (ih j.val hj j.isLt) (ih k.val hk k.isLt) hres

/-- A Resolution refutation of a CNF formula `F` is a derivation containing the empty clause. -/
structure Refutation [DecidableEq α] (F : CNFFormula α) extends Derivation F where
  /-- The empty clause `∅` occurs in the derivation. -/
  empty_mem : (∅ : Clause α) ∈ steps

/-- Soundness of Resolution: a refutable CNF formula is unsatisfiable. -/
theorem not_isSatisfiable_of_refutation [DecidableEq α] {F : CNFFormula α} (π : Refutation F) :
    ¬ IsSatisfiable F :=
  (entailsClause_empty_iff F).mp (π.toDerivation.entailsClause_of_mem π.empty_mem)

private def refutationOfMemEmpty [DecidableEq α] {F : CNFFormula α}
    (h : (∅ : Clause α) ∈ F) : Refutation F where
  steps := [∅]; valid _ := Or.inl (by simp [h]); empty_mem := by simp

private def Derivation.snoc [DecidableEq α] {F : CNFFormula α} (π : Derivation F) (C : Clause α)
    (hC : C ∈ F ∨ ∃ (j k : Fin π.steps.length) (v : α),
      IsResolvent π.steps[j] π.steps[k] v C) : Derivation F where
  steps := π.steps ++ [C]
  valid i := by
    by_cases hi : i.val < π.steps.length
    · rw [show (π.steps ++ [C])[i] = π.steps[i.val]'hi from List.getElem_append_left hi]
      rcases π.valid ⟨i.val, hi⟩ with h | ⟨j, k, v, hj, hk, hres⟩
      · exact Or.inl h
      · refine Or.inr ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt (by simp)⟩,
          ⟨k.val, Nat.lt_of_lt_of_le k.isLt (by simp)⟩, v, hj, hk, ?_⟩
        simpa [List.getElem_append_left j.isLt, List.getElem_append_left k.isLt] using hres
    · have hlen : i.val < π.steps.length + 1 := by simpa using i.isLt
      have hi_eq : i.val = π.steps.length := by omega
      rw [show (π.steps ++ [C])[i] = C by change (π.steps ++ [C])[i.val]'i.isLt = C; simp [hi_eq]]
      rcases hC with h | ⟨j, k, v, hres⟩
      · exact Or.inl h
      · refine Or.inr ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt (by simp)⟩,
          ⟨k.val, Nat.lt_of_lt_of_le k.isLt (by simp)⟩, v,
          by dsimp only; omega, by dsimp only; omega, ?_⟩
        simpa [List.getElem_append_left j.isLt, List.getElem_append_left k.isLt] using hres

private theorem width_snoc_le [DecidableEq α] {F : CNFFormula α} {π : Derivation F} {C : Clause α}
    {hC : C ∈ F ∨ ∃ (j k : Fin π.steps.length) (v : α), IsResolvent π.steps[j] π.steps[k] v C}
    {w : ℕ} (hπ : π.width ≤ w) (hCw : C.card ≤ w) : (π.snoc C hC).width ≤ w :=
  (Derivation.width_le_iff _).mpr fun E hE ↦ by
    simp only [Derivation.snoc, List.mem_append, List.mem_singleton] at hE
    rcases hE with hE | rfl
    · exact (π.card_le_width_of_mem hE).trans hπ
    · exact hCw

/-- Restriction of a CNF formula `F` under fixing variable `x` to `b`. -/
def restrictCNF [DecidableEq α] (F : CNFFormula α) (x : α) (b : Bool) : CNFFormula α :=
  (F.filter (fun C ↦ (⟨x, b⟩ : Literal α) ∉ C)).image (fun C ↦ C.erase ⟨x, !b⟩)

/-- Definitional unfolding of `PropositionalResolution.restrictCNF`. -/
theorem restrictCNF_def [DecidableEq α] :
    (restrictCNF : CNFFormula α → α → Bool → CNFFormula α) =
      fun F x b ↦
        (F.filter (fun C ↦ (⟨x, b⟩ : Literal α) ∉ C)).image (fun C ↦ C.erase ⟨x, !b⟩) := by rfl

@[simp] theorem mem_restrictCNF [DecidableEq α] {F : CNFFormula α} {x : α} {b : Bool}
    {D : Clause α} :
    D ∈ restrictCNF F x b ↔ ∃ C ∈ F, (⟨x, b⟩ : Literal α) ∉ C ∧ C.erase ⟨x, !b⟩ = D := by
  simp [restrictCNF, and_assoc]

/-- Satisfaction of `restrictCNF F x b` by `σ` is equivalent to satisfaction of `F` by
`Function.update σ x b`. -/
theorem satisfies_restrictCNF_iff [DecidableEq α] {F : CNFFormula α} {x : α} {b : Bool}
    {σ : α → Bool} : Satisfies (restrictCNF F x b) σ ↔ Satisfies F (Function.update σ x b) := by
  constructor
  · intro h C hC
    by_cases hxb : (⟨x, b⟩ : Literal α) ∈ C
    · exact (evalClause_eq_true_iff _ _).mpr ⟨⟨x, b⟩, hxb, by simp⟩
    · rcases (evalClause_eq_true_iff _ _).mp
          (h _ (mem_restrictCNF.mpr ⟨C, hC, hxb, rfl⟩)) with ⟨⟨v, p⟩, hl, hval⟩
      rw [Finset.mem_erase] at hl; refine (evalClause_eq_true_iff _ _).mpr ⟨⟨v, p⟩, hl.2, ?_⟩
      by_cases hlv : v = x
      · subst hlv; cases b <;> cases p <;> first | exact absurd hl.2 hxb | exact absurd rfl hl.1
      · simpa [Literal.eval, Function.update_of_ne hlv] using hval
  · intro h D hD; rcases mem_restrictCNF.mp hD with ⟨C, hC, hxb, rfl⟩
    rcases (evalClause_eq_true_iff _ _).mp (h C hC) with ⟨⟨v, p⟩, hl, hval⟩
    rw [evalClause_eq_true_iff]
    by_cases hlv : v = x
    · subst hlv; simp only [Literal.eval_eq_true_iff, Function.update_self] at hval
      subst hval; exact absurd hl hxb
    · exact ⟨⟨v, p⟩, Finset.mem_erase.mpr ⟨fun heq ↦ hlv (congrArg Literal.var heq), hl⟩,
        by simpa [Literal.eval, Function.update_of_ne hlv] using hval⟩

/-- Restricting on variable `x` eliminates `x` from all clause variable sets. -/
theorem clauseVars_restrictCNF_subset [DecidableEq α] {F : CNFFormula α} {V : Finset α}
    (hV : ∀ C ∈ F, clauseVars C ⊆ V) (x : α) (b : Bool) :
    ∀ D ∈ restrictCNF F x b, clauseVars D ⊆ V.erase x := by
  intro D hD v hv; rcases mem_restrictCNF.mp hD with ⟨C, hC, hxb, rfl⟩
  rcases mem_clauseVars.mp hv with ⟨⟨v', p⟩, hl, rfl⟩; rw [Finset.mem_erase] at hl
  refine Finset.mem_erase.mpr ⟨?_, hV C hC (mem_clauseVars.mpr ⟨⟨v', p⟩, hl.2, rfl⟩)⟩
  rintro rfl; cases b <;> cases p <;> first | exact hxb hl.2 | exact hl.1 rfl

/-- Restriction preserves tautology-freeness of clauses in `F`. -/
theorem not_isTautology_restrictCNF [DecidableEq α] {F : CNFFormula α}
    (hT : ∀ C ∈ F, ¬ IsTautology C) (x : α) (b : Bool) :
    ∀ D ∈ restrictCNF F x b, ¬ IsTautology D := by
  rintro D hD ⟨v, hv₁, hv₂⟩; rcases mem_restrictCNF.mp hD with ⟨C, hC, _, rfl⟩
  exact hT C hC ⟨v, Finset.mem_of_mem_erase hv₁, Finset.mem_of_mem_erase hv₂⟩

/-- Restriction does not increase `maxClauseWidth`. -/
theorem maxClauseWidth_restrictCNF_le [DecidableEq α] (F : CNFFormula α) (x : α)
    (b : Bool) : maxClauseWidth (restrictCNF F x b) ≤ maxClauseWidth F :=
  maxClauseWidth_le_iff.mpr fun _ hD ↦ by
    rcases mem_restrictCNF.mp hD with ⟨C, hC, _, rfl⟩
    exact Finset.card_erase_le.trans (card_le_maxClauseWidth hC)

private theorem lift_derivation_restrict [DecidableEq α] {F : CNFFormula α} {x : α} {b : Bool}
    (π : Derivation (restrictCNF F x b)) :
    ∃ π' : Derivation F,
      (∀ D ∈ π'.steps, ∃ C ∈ π.steps, D = C ∨ D = insert ⟨x, !b⟩ C) ∧
      ∀ C ∈ π.steps, C ∈ π'.steps ∨ insert ⟨x, !b⟩ C ∈ π'.steps := by
  let l₀ : Literal α := ⟨x, !b⟩
  let P (n : ℕ) (hn : n ≤ π.steps.length) (π' : Derivation F) : Prop :=
    (∀ D ∈ π'.steps, ∃ C ∈ π.steps, D = C ∨ D = insert l₀ C) ∧
      ∀ i (hi : i < n), π.steps[i]'(lt_of_lt_of_le hi hn) ∈ π'.steps ∨
        insert l₀ (π.steps[i]'(lt_of_lt_of_le hi hn)) ∈ π'.steps
  suffices h : ∀ (n : ℕ) (hn : n ≤ π.steps.length), ∃ π', P n hn π' by
    rcases h π.steps.length le_rfl with ⟨π', hdom, hcov⟩
    exact ⟨π', hdom, fun C hC ↦ by rcases List.getElem_of_mem hC with ⟨i, hi, rfl⟩; exact hcov i hi⟩
  intro n; induction n with
  | zero => intro _; exact ⟨⟨[], fun i ↦ Fin.elim0 i⟩, by simp, fun _ hi ↦ absurd hi (by omega)⟩
  | succ n ih =>
    intro hn; rcases ih (Nat.le_of_succ_le hn) with ⟨π', hdom, hcov⟩
    have hn_lt : n < π.steps.length := hn; let C₀ := π.steps[n]'hn_lt
    have addC : ∀ (E : Clause α), (E = C₀ ∨ E = insert l₀ C₀) →
        (E ∈ F ∨ ∃ (j₀ k₀ : Fin π'.steps.length) (v₀ : α),
          IsResolvent π'.steps[j₀] π'.steps[k₀] v₀ E) → ∃ π'', P (n + 1) hn π'' := fun E hE hv ↦
      ⟨π'.snoc E hv, fun D hD ↦ by
        simp only [Derivation.snoc, List.mem_append, List.mem_singleton] at hD
        rcases hD with hD | rfl
        · exact hdom D hD
        · exact ⟨C₀, List.getElem_mem hn_lt, hE⟩,
        fun i hi ↦ by
          by_cases hin : i < n
          · rcases hcov i hin with hm | hm <;> simp [Derivation.snoc, hm]
          · have : i = n := by omega
            subst this; rcases hE with rfl | rfl <;> simp [Derivation.snoc, C₀]⟩
    rcases π.valid ⟨n, hn_lt⟩ with hmem | ⟨j, k, v, hj, hk, ⟨hjv, hkv, hReq⟩⟩
    · rcases mem_restrictCNF.mp hmem with ⟨C, hC, _, hCer⟩
      have hCer' : C.erase l₀ = C₀ := hCer
      refine addC C ?_ (Or.inl hC); rw [← hCer']
      by_cases hm : l₀ ∈ C
      · exact Or.inr (Finset.insert_erase hm).symm
      · exact Or.inl (Finset.erase_eq_of_notMem hm).symm
    · have hReq' : C₀ = resolvent (π.steps[j.val]'j.isLt) (π.steps[k.val]'k.isLt) v := hReq
      have step : ∀ {E₁ E₂ : Clause α}, E₁ ∈ π'.steps → E₂ ∈ π'.steps →
          (E₁ = π.steps[j.val]'j.isLt ∨ E₁ = insert l₀ (π.steps[j.val]'j.isLt)) →
          (E₂ = π.steps[k.val]'k.isLt ∨ E₂ = insert l₀ (π.steps[k.val]'k.isLt)) →
          ∃ π'', P (n + 1) hn π'' := by
        intro E₁ E₂ hE₁m hE₂m hE₁ hE₂
        rcases List.getElem_of_mem hE₁m with ⟨j', hj', hj'_eq⟩
        rcases List.getElem_of_mem hE₂m with ⟨k', hk', hk'_eq⟩
        have h1v : (⟨v, true⟩ : Literal α) ∈ E₁ := by
          rcases hE₁ with rfl | rfl
          · exact hjv
          · exact Finset.mem_insert_of_mem hjv
        have h2v : (⟨v, false⟩ : Literal α) ∈ E₂ := by
          rcases hE₂ with rfl | rfl
          · exact hkv
          · exact Finset.mem_insert_of_mem hkv
        refine addC (resolvent E₁ E₂ v) ?_
          (Or.inr ⟨⟨j', hj'⟩, ⟨k', hk'⟩, v, by simpa [hj'_eq, hk'_eq] using And.intro h1v h2v⟩)
        rw [hReq']; simp only [resolvent]
        rcases hE₁ with rfl | rfl <;> rcases hE₂ with rfl | rfl
        · exact Or.inl rfl
        · by_cases h : l₀ = ⟨v, false⟩
          · exact Or.inl (by rw [h, Finset.erase_insert_eq_erase])
          · exact Or.inr (by rw [Finset.erase_insert_of_ne h, Finset.union_insert])
        · by_cases h : l₀ = ⟨v, true⟩
          · exact Or.inl (by rw [h, Finset.erase_insert_eq_erase])
          · exact Or.inr (by rw [Finset.erase_insert_of_ne h, Finset.insert_union])
        · by_cases h1 : l₀ = ⟨v, true⟩
          · exact Or.inr (by
              rw [h1, Finset.erase_insert_eq_erase, Finset.erase_insert_of_ne (by simp),
                Finset.union_insert])
          · by_cases h2 : l₀ = ⟨v, false⟩
            · exact Or.inr (by
                rw [h2, Finset.erase_insert_eq_erase, Finset.erase_insert_of_ne (by simp),
                  Finset.insert_union])
            · exact Or.inr (by
                rw [Finset.erase_insert_of_ne h1, Finset.erase_insert_of_ne h2,
                  Finset.insert_union, Finset.union_insert, Finset.insert_idem])
      rcases hcov j.val hj with h1 | h1 <;> rcases hcov k.val hk with h2 | h2
      · exact step h1 h2 (Or.inl rfl) (Or.inl rfl)
      · exact step h1 h2 (Or.inl rfl) (Or.inr rfl)
      · exact step h1 h2 (Or.inr rfl) (Or.inl rfl)
      · exact step h1 h2 (Or.inr rfl) (Or.inr rfl)

/-- Combines bounded-width refutations of `restrictCNF F x b` (of width `≤ w - 1`) and
`restrictCNF F x (!b)` (of width `≤ w`) into a refutation of `F` of width at most `w`. -/
theorem combine_restrict_refutations [DecidableEq α] {F : CNFFormula α} {x : α} {b : Bool}
    {w : ℕ} (hk : maxClauseWidth F ≤ w)
    (π₁ : Refutation (restrictCNF F x b)) (hπ₁ : π₁.width + 1 ≤ w)
    (π₀ : Refutation (restrictCNF F x (!b))) (hπ₀ : π₀.width ≤ w) :
    ∃ π : Refutation F, π.width ≤ w := by
  rcases lift_derivation_restrict π₁.toDerivation with ⟨π₁', hdom₁, hcov₁⟩
  have hπ₁'_w : π₁'.width ≤ w := (Derivation.width_le_iff π₁').mpr fun D hD ↦ by
    rcases hdom₁ D hD with ⟨C, hCm, rfl | rfl⟩
    · exact (π₁.card_le_width_of_mem hCm).trans (by omega)
    · have := Finset.card_insert_le (⟨x, !b⟩ : Literal α) C
      have := π₁.card_le_width_of_mem hCm; omega
  rcases hcov₁ ∅ π₁.empty_mem with hzero | hunit
  · exact ⟨⟨π₁', hzero⟩, hπ₁'_w⟩
  · let Q (n : ℕ) (hn : n ≤ π₀.steps.length) (π : Derivation F) : Prop :=
      π.width ≤ w ∧ (∀ m (hm : m < n), π₀.steps[m]'(lt_of_lt_of_le hm hn) ∈ π.steps) ∧
        ({⟨x, !b⟩} : Clause α) ∈ π.steps
    suffices hlift : ∀ (n : ℕ) (hn : n ≤ π₀.steps.length), ∃ π, Q n hn π by
      rcases hlift π₀.steps.length le_rfl with ⟨π, hπw, hmem, _⟩
      rcases List.getElem_of_mem π₀.empty_mem with ⟨j₀, hj₀, hj₀_eq⟩
      exact ⟨⟨π, hj₀_eq ▸ hmem j₀ hj₀⟩, hπw⟩
    intro n; induction n with
    | zero => intro _; exact ⟨π₁', hπ₁'_w, fun _ hm ↦ absurd hm (by omega), by simpa using hunit⟩
    | succ n ih =>
      intro hn; rcases ih (Nat.le_of_succ_le hn) with ⟨π, hπw, hmem, hunit_mem⟩
      have hn_lt : n < π₀.steps.length := hn; let D := π₀.steps[n]'hn_lt
      have hDw : D.card ≤ w := (π₀.card_le_width_of_mem (List.getElem_mem hn_lt)).trans hπ₀
      have finish : ∀ (πa : Derivation F), Q n (Nat.le_of_succ_le hn) πa →
          (D ∈ F ∨ ∃ (j₀ k₀ : Fin πa.steps.length) (v₀ : α),
            IsResolvent πa.steps[j₀] πa.steps[k₀] v₀ D) →
          ∃ π', Q (n + 1) hn π' := fun πa ⟨hwa, hma, hua⟩ hst ↦
        ⟨πa.snoc D hst, width_snoc_le hwa hDw, fun m hm ↦ by
          by_cases hmn : m < n
          · simp [Derivation.snoc, hma m hmn]
          · have : m = n := by omega
            subst this; simp [Derivation.snoc, D],
          by simp [Derivation.snoc, hua]⟩
      rcases π₀.valid ⟨n, hn_lt⟩ with hD_in | ⟨j, k, v, hj, hk, hres⟩
      · rcases mem_restrictCNF.mp hD_in with ⟨C, hC, _, hCer⟩
        rw [Bool.not_not] at hCer; have hCerD : C.erase ⟨x, b⟩ = D := hCer
        by_cases hxb : (⟨x, b⟩ : Literal α) ∈ C
        · let πa := π.snoc C (Or.inl hC)
          have hC_in_a : C ∈ πa.steps := by simp [πa, Derivation.snoc]
          have hunit_in_a : ({⟨x, !b⟩} : Clause α) ∈ πa.steps := by
            simp [πa, Derivation.snoc, hunit_mem]
          rcases List.getElem_of_mem hC_in_a with ⟨iC, hiC, hiC_eq⟩
          rcases List.getElem_of_mem hunit_in_a with ⟨iU, hiU, hiU_eq⟩
          refine finish πa ⟨width_snoc_le hπw ((card_le_maxClauseWidth hC).trans hk),
            fun m hm ↦ by simp [πa, Derivation.snoc, hmem m hm], hunit_in_a⟩ (Or.inr ?_)
          by_cases hb : b = true
          · refine ⟨⟨iC, hiC⟩, ⟨iU, hiU⟩, x, ?_, ?_, ?_⟩
            · change (⟨x, true⟩ : Literal α) ∈ πa.steps[iC]'hiC; simpa [hiC_eq, hb] using hxb
            · change (⟨x, false⟩ : Literal α) ∈ πa.steps[iU]'hiU; simp [hiU_eq, hb]
            · change D = resolvent (πa.steps[iC]'hiC) (πa.steps[iU]'hiU) x
              rw [hiU_eq, hiC_eq, ← hCerD, resolvent, hb]; simp
          · have hbf : b = false := Bool.eq_false_iff.mpr hb
            refine ⟨⟨iU, hiU⟩, ⟨iC, hiC⟩, x, ?_, ?_, ?_⟩
            · change (⟨x, true⟩ : Literal α) ∈ πa.steps[iU]'hiU; simp [hiU_eq, hbf]
            · change (⟨x, false⟩ : Literal α) ∈ πa.steps[iC]'hiC; simpa [hiC_eq, hbf] using hxb
            · change D = resolvent (πa.steps[iU]'hiU) (πa.steps[iC]'hiC) x
              rw [hiU_eq, hiC_eq, ← hCerD, resolvent, hbf]; simp
        · exact finish π ⟨hπw, hmem, hunit_mem⟩
            (Or.inl ((by rw [← hCerD, Finset.erase_eq_of_notMem hxb] : D = C) ▸ hC))
      · rcases List.getElem_of_mem (hmem j.val hj) with ⟨j', hj', hj'_eq⟩
        rcases List.getElem_of_mem (hmem k.val hk) with ⟨k', hk', hk'_eq⟩
        exact finish π ⟨hπw, hmem, hunit_mem⟩
          (Or.inr ⟨⟨j', hj'⟩, ⟨k', hk'⟩, v, by simpa [hj'_eq, hk'_eq] using hres⟩)

private theorem exists_refutation_on_vars [DecidableEq α] :
    ∀ (n : ℕ) (V : Finset α), V.card = n →
      ∀ (F : CNFFormula α), (∀ C ∈ F, clauseVars C ⊆ V) → ¬ IsSatisfiable F →
        Nonempty (Refutation F) := by
  intro n; induction n with
  | zero =>
    intro V hV F hFV hunsat; have hVe := Finset.card_eq_zero.mp hV; subst hVe
    by_cases hmem : (∅ : Clause α) ∈ F
    · exact ⟨refutationOfMemEmpty hmem⟩
    · exfalso; apply hunsat; refine ⟨fun _ ↦ false, fun C hC ↦ ?_⟩
      have : C = ∅ := by
        by_contra hne; rcases Finset.ne_empty_iff_nonempty.mp hne with ⟨l, hl⟩
        exact absurd (hFV C hC (mem_clauseVars.mpr ⟨l, hl, rfl⟩)) (by simp)
      exact absurd (this ▸ hC) hmem
  | succ n ih =>
    intro V hV F hFV hunsat
    rcases Finset.card_pos.mp (by omega : 0 < V.card) with ⟨x, hx⟩
    have hcard_er : (V.erase x).card = n := by rw [Finset.card_erase_of_mem hx, hV]; omega
    have hunsat_b : ∀ b : Bool, ¬ IsSatisfiable (restrictCNF F x b) := fun b ⟨σ, hσ⟩ ↦
      hunsat ⟨Function.update σ x b, satisfies_restrictCNF_iff.mp hσ⟩
    rcases ih (V.erase x) hcard_er (restrictCNF F x true)
        (clauseVars_restrictCNF_subset hFV x true) (hunsat_b true) with ⟨π₁⟩
    rcases ih (V.erase x) hcard_er (restrictCNF F x false)
        (clauseVars_restrictCNF_subset hFV x false) (hunsat_b false) with ⟨π₀⟩
    rcases combine_restrict_refutations (w := max (maxClauseWidth F) (max (π₁.width + 1) π₀.width))
        (le_max_left _ _) π₁ (le_trans (le_max_left _ _) (le_max_right _ _))
        π₀ (le_trans (le_max_right _ _) (le_max_right _ _)) with ⟨π, _⟩
    exact ⟨π⟩

/-- Refutational soundness and completeness of propositional Resolution on finite variable types:
a CNF formula admits a Resolution refutation if and only if it is unsatisfiable. -/
theorem nonempty_refutation_iff_not_isSatisfiable [Finite α] [DecidableEq α]
    {F : CNFFormula α} : Nonempty (Refutation F) ↔ ¬ IsSatisfiable F := by
  have : Fintype α := Fintype.ofFinite α
  exact ⟨fun ⟨π⟩ ↦ not_isSatisfiable_of_refutation π, fun hunsat ↦
    exists_refutation_on_vars (Fintype.card α) Finset.univ rfl F
      (fun _ _ _ _ ↦ Finset.mem_univ _) hunsat⟩

/-- Minimum width among all Resolution refutations of `F`. -/
noncomputable def minRefutationWidth [DecidableEq α] (F : CNFFormula α) : ℕ :=
  sInf {w : ℕ | ∃ π : Refutation F, π.width ≤ w}

/-- Definitional unfolding of `PropositionalResolution.minRefutationWidth`. -/
theorem minRefutationWidth_def [DecidableEq α] :
    (minRefutationWidth : CNFFormula α → ℕ) =
      fun F ↦ sInf {w : ℕ | ∃ π : Refutation F, π.width ≤ w} := by rfl

/-- Minimum size among all Resolution refutations of `F`. -/
noncomputable def minRefutationSize [DecidableEq α] (F : CNFFormula α) : ℕ :=
  sInf {s : ℕ | ∃ π : Refutation F, π.size ≤ s}

/-- Definitional unfolding of `PropositionalResolution.minRefutationSize`. -/
theorem minRefutationSize_def [DecidableEq α] :
    (minRefutationSize : CNFFormula α → ℕ) =
      fun F ↦ sInf {s : ℕ | ∃ π : Refutation F, π.size ≤ s} := by rfl

/-- Every Resolution refutation of `F` has width at least `minRefutationWidth F`. -/
theorem minRefutationWidth_le [DecidableEq α] {F : CNFFormula α} (π : Refutation F) :
    minRefutationWidth F ≤ π.width := Nat.sInf_le ⟨π, le_rfl⟩

/-- Any refutable CNF formula attains `minRefutationWidth F` by some refutation. -/
theorem exists_refutation_width_eq [DecidableEq α] {F : CNFFormula α}
    (h : Nonempty (Refutation F)) : ∃ π : Refutation F, π.width = minRefutationWidth F := by
  rcases h with ⟨π₀⟩
  rcases Nat.sInf_mem (⟨π₀.width, π₀, le_rfl⟩ : {w | ∃ π : Refutation F, π.width ≤ w}.Nonempty)
    with ⟨π, hπ⟩
  exact ⟨π, le_antisymm hπ (minRefutationWidth_le π)⟩

/-- Every Resolution refutation of `F` has size at least `minRefutationSize F`. -/
theorem minRefutationSize_le [DecidableEq α] {F : CNFFormula α} (π : Refutation F) :
    minRefutationSize F ≤ π.size := Nat.sInf_le ⟨π, le_rfl⟩

/-- Any refutable CNF formula attains `minRefutationSize F` by some refutation. -/
theorem exists_refutation_size_eq [DecidableEq α] {F : CNFFormula α}
    (h : Nonempty (Refutation F)) : ∃ π : Refutation F, π.size = minRefutationSize F := by
  rcases h with ⟨π₀⟩
  rcases Nat.sInf_mem (⟨π₀.size, π₀, le_rfl⟩ : {s | ∃ π : Refutation F, π.size ≤ s}.Nonempty)
    with ⟨π, hπ⟩
  exact ⟨π, le_antisymm hπ (minRefutationSize_le π)⟩

/-- Any refutable CNF formula has `1 ≤ minRefutationSize F`. -/
theorem one_le_minRefutationSize [DecidableEq α] {F : CNFFormula α}
    (h : Nonempty (Refutation F)) : 1 ≤ minRefutationSize F := by
  rcases exists_refutation_size_eq h with ⟨π, hπ⟩
  rw [← hπ, Derivation.size]; exact List.length_pos_of_mem π.empty_mem

end Resolution

/-! ### Boundary-Expansion Width Lower Bound -/

section BoundaryWidth

variable {α : Type u}

/-- The clause boundary of a subformula `G`: variables occurring in exactly one clause of `G`. -/
def clauseBoundary [DecidableEq α] (G : CNFFormula α) : Finset α :=
  (G.biUnion clauseVars).filter (fun v ↦ (G.filter (fun D ↦ v ∈ clauseVars D)).card = 1)

/-- Definitional unfolding of `PropositionalResolution.clauseBoundary`. -/
theorem clauseBoundary_def [DecidableEq α] :
    (clauseBoundary : CNFFormula α → Finset α) =
      fun G ↦ (G.biUnion clauseVars).filter
        (fun v ↦ (G.filter (fun D ↦ v ∈ clauseVars D)).card = 1) := by rfl

@[simp] theorem mem_clauseBoundary [DecidableEq α] {G : CNFFormula α} {v : α} :
    v ∈ clauseBoundary G ↔
      v ∈ G.biUnion clauseVars ∧ (G.filter (fun D ↦ v ∈ clauseVars D)).card = 1 := by
  simp [clauseBoundary]

private theorem evalClause_update_of_notMem_clauseVars [DecidableEq α] {C : Clause α}
    {σ : α → Bool} {v : α} {b : Bool} (hv : v ∉ clauseVars C) :
    evalClause C (Function.update σ v b) = evalClause C σ := by
  apply Bool.eq_iff_iff.mpr; simp only [evalClause_eq_true_iff]
  constructor <;> rintro ⟨l, hl, hval⟩ <;>
    exact ⟨l, hl, by
      have hlv : l.var ≠ v := fun h ↦ hv (mem_clauseVars.mpr ⟨l, hl, h⟩)
      simpa [Literal.eval, Function.update_of_ne hlv] using hval⟩

/-- If `G ⊆ F` is cardinality-minimal among subsets of `F` entailing `C`, then every boundary
variable of `G` must occur in `C`. -/
theorem boundary_subset_clauseVars_of_minimal_entails [DecidableEq α] {F G : CNFFormula α}
    {C : Clause α} (hGF : G ⊆ F) (hEnt : EntailsClause G C)
    (hMin : ∀ G' ⊆ F, G'.card < G.card → ¬ EntailsClause G' C) :
    clauseBoundary G ⊆ clauseVars C := by
  intro v hv; by_contra hvC
  rcases Finset.card_eq_one.mp (mem_clauseBoundary.mp hv).2 with ⟨D, hD_eq⟩
  rcases Finset.mem_filter.mp (hD_eq ▸ Finset.mem_singleton_self D) with ⟨hDG, hvD⟩
  have hNotEnt := hMin (G.erase D) ((Finset.erase_subset D G).trans hGF)
    (Finset.card_erase_lt_of_mem hDG)
  rw [entailsClause_iff] at hNotEnt; push Not at hNotEnt
  rcases hNotEnt with ⟨σ, hσ, hCfalse⟩
  rcases mem_clauseVars.mp hvD with ⟨l, hlD, hlv⟩
  have hCtrue := hEnt (Function.update σ v l.polarity) fun E hEG ↦ by
    by_cases hED : E = D
    · subst hED; exact (evalClause_eq_true_iff _ _).mpr ⟨l, hlD, by simp [Literal.eval, hlv]⟩
    · have hvE : v ∉ clauseVars E := fun hvE ↦
        hED (Finset.mem_singleton.mp (hD_eq ▸ Finset.mem_filter.mpr ⟨hEG, hvE⟩))
      rw [evalClause_update_of_notMem_clauseVars hvE]
      exact hσ E (Finset.mem_erase.mpr ⟨hED, hEG⟩)
  rw [evalClause_update_of_notMem_clauseVars hvC] at hCtrue; exact hCfalse hCtrue

/-- Cardinality corollary of `boundary_subset_clauseVars_of_minimal_entails`: `|∂G| ≤ |C|`. -/
theorem card_boundary_le_card_of_minimal_entails [DecidableEq α] {F G : CNFFormula α}
    {C : Clause α} (hGF : G ⊆ F) (hEnt : EntailsClause G C)
    (hMin : ∀ G' ⊆ F, G'.card < G.card → ¬ EntailsClause G' C) :
    (clauseBoundary G).card ≤ C.card :=
  (Finset.card_le_card (boundary_subset_clauseVars_of_minimal_entails hGF hEnt hMin)).trans
    Finset.card_image_le

/-- Ben-Sasson–Wigderson boundary-expansion width lower bound (2001): if every unsatisfiable
subformula of `F` has size at least `2 * m₀` (`1 ≤ m₀`) and every subformula of size in
`[m₀, 2 * m₀)` has boundary size at least `W`, then every refutation of `F` has width at least
`W`. -/
theorem boundary_width_lower_bound [DecidableEq α] {F : CNFFormula α} {m₀ W : ℕ} (hm₀ : 1 ≤ m₀)
    (hUnsat : ∀ G ⊆ F, ¬ IsSatisfiable G → 2 * m₀ ≤ G.card)
    (hExp : ∀ G ⊆ F, m₀ ≤ G.card → G.card < 2 * m₀ → W ≤ (clauseBoundary G).card)
    (π : Refutation F) : W ≤ π.width := by
  let μ : Clause α → ℕ := fun C ↦ sInf {k : ℕ | ∃ G ⊆ F, G.card = k ∧ EntailsClause G C}
  have hμ_mem : ∀ C, EntailsClause F C → ∃ G ⊆ F, G.card = μ C ∧ EntailsClause G C ∧
      ∀ G' ⊆ F, G'.card < G.card → ¬ EntailsClause G' C := by
    intro C hC
    rcases Nat.sInf_mem (⟨F.card, F, Finset.Subset.rfl, rfl, hC⟩ :
        {k | ∃ G ⊆ F, G.card = k ∧ EntailsClause G C}.Nonempty) with ⟨G, hGF, hGcard, hGEnt⟩
    exact ⟨G, hGF, hGcard, hGEnt, fun G' hG'F hlt hG'Ent ↦
      absurd hlt (Nat.not_lt.mpr (hGcard ▸ Nat.sInf_le ⟨G', hG'F, rfl, hG'Ent⟩))⟩
  have hμ_le_one : ∀ C ∈ F, μ C ≤ 1 := fun C hC ↦
    Nat.sInf_le ⟨{C}, Finset.singleton_subset_iff.mpr hC, Finset.card_singleton C,
      fun _ hσ ↦ hσ C (Finset.mem_singleton_self C)⟩
  have hμ_empty : 2 * m₀ ≤ μ (∅ : Clause α) := by
    rcases hμ_mem ∅ (π.toDerivation.entailsClause_of_mem π.empty_mem) with
      ⟨G, hGF, hGcard, hGEnt, _⟩
    exact hGcard ▸ hUnsat G hGF ((entailsClause_empty_iff G).mp hGEnt)
  have hμ_res : ∀ {C₁ C₂ R : Clause α} {v : α}, EntailsClause F C₁ → EntailsClause F C₂ →
      IsResolvent C₁ C₂ v R → μ R ≤ μ C₁ + μ C₂ := by
    intro C₁ C₂ R v h₁ h₂ hR
    rcases hμ_mem C₁ h₁ with ⟨G₁, hG₁F, hG₁c, hG₁E, _⟩
    rcases hμ_mem C₂ h₂ with ⟨G₂, hG₂F, hG₂c, hG₂E, _⟩
    have hU_E : EntailsClause (G₁ ∪ G₂) R := entailsClause_of_isResolvent
      (fun σ hσ ↦ hG₁E σ (fun D hD ↦ hσ D (Finset.mem_union_left _ hD)))
      (fun σ hσ ↦ hG₂E σ (fun D hD ↦ hσ D (Finset.mem_union_right _ hD))) hR
    have hle : μ R ≤ (G₁ ∪ G₂).card :=
      Nat.sInf_le ⟨G₁ ∪ G₂, Finset.union_subset hG₁F hG₂F, rfl, hU_E⟩
    exact hle.trans ((Finset.card_union_le G₁ G₂).trans (by omega))
  have hex : ∃ n : ℕ, ∃ hn : n < π.steps.length, m₀ ≤ μ (π.steps[n]'hn) := by
    rcases List.getElem_of_mem π.empty_mem with ⟨i, hi, hi_eq⟩
    exact ⟨i, hi, by rw [hi_eq]; omega⟩
  classical
  let i₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨hi₀, hμi₀_ge⟩
  have hmin_i₀ : ∀ j (hj : j < i₀), μ (π.steps[j]'(lt_trans hj hi₀)) < m₀ := fun j hj ↦ by
    have hnot := Nat.find_min hex hj; push Not at hnot; exact hnot (lt_trans hj hi₀)
  have hμC_lt : μ (π.steps[i₀]'hi₀) < 2 * m₀ := by
    rcases π.valid ⟨i₀, hi₀⟩ with hC_in | ⟨j, k, v, hj, hk, hres⟩
    · have := hμ_le_one (π.steps[i₀]'hi₀) hC_in; omega
    · have h1 := hmin_i₀ j.val hj; have h2 := hmin_i₀ k.val hk
      have hle : μ (π.steps[i₀]'hi₀) ≤ μ (π.steps[j.val]'j.isLt) + μ (π.steps[k.val]'k.isLt) :=
        hμ_res (π.toDerivation.entailsClause_of_mem (List.getElem_mem j.isLt))
          (π.toDerivation.entailsClause_of_mem (List.getElem_mem k.isLt)) hres
      omega
  rcases hμ_mem (π.steps[i₀]'hi₀) (π.toDerivation.entailsClause_of_mem (List.getElem_mem hi₀))
    with ⟨G, hGF, hGcard, hGEnt, hGMin⟩
  exact ((hExp G hGF (hGcard.symm ▸ hμi₀_ge) (hGcard.symm ▸ hμC_lt)).trans
    (card_boundary_le_card_of_minimal_entails hGF hGEnt hGMin)).trans
    (π.card_le_width_of_mem (List.getElem_mem hi₀))

/-- Minimum-width formulation of the Ben-Sasson–Wigderson boundary-expansion lower bound. -/
theorem boundary_minRefutationWidth_lower_bound [DecidableEq α] {F : CNFFormula α} {m₀ W : ℕ}
    (hm₀ : 1 ≤ m₀) (hUnsat : ∀ G ⊆ F, ¬ IsSatisfiable G → 2 * m₀ ≤ G.card)
    (hExp : ∀ G ⊆ F, m₀ ≤ G.card → G.card < 2 * m₀ → W ≤ (clauseBoundary G).card)
    (hRef : Nonempty (Refutation F)) : W ≤ minRefutationWidth F := by
  rcases exists_refutation_width_eq hRef with ⟨π, hπ⟩
  rw [← hπ]; exact boundary_width_lower_bound hm₀ hUnsat hExp π

end BoundaryWidth

end PropositionalResolution
