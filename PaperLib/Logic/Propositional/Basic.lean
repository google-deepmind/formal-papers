module

public import Mathlib.Data.Fintype.Powerset

/-!
# Classical Propositional Logic and Atomic Boolean Normal Form

This module develops classical propositional logic over an arbitrary propositional-variable type
`Φ`:
- Inductive formula syntax (`PropositionalLogic.PropFormula`) with derived connectives (`imp`,
  `iff`, `conjList`, `disjList`, `conjFinset`, `disjFinset`) and finite-signature complete state
  descriptions (`atomFormula`).
- Truth-assignment semantics (`eval`, `indicator`) and set-valued model semantics (`truthSet`,
  `Satisfies`, `valAt`), together with tautologies / validity (`IsTautology`), satisfiability
  (`IsSatisfiable`), semantic entailment (`Entails`), semantic equivalence (`SemEquiv`), and
  pointwise theory equivalence (`theory`, `TheoryEquiv`, `theoryEquivSetoid`).
- For finite variable types `[Fintype Φ]`, atomic completeness, pairwise-disjoint model partitions,
  compatible atoms (`compatibleAtoms`), and canonical atomic disjunctive normal form
  (`semEquiv_disjList_compatibleAtoms`, `semEquiv_disjFinset_compatibleAtoms`,
  `truthSet_eq_biUnion_compatibleAtoms`).

## Main declarations

- `PropositionalLogic.PropFormula`: inductive syntax of classical propositional formulas over `Φ`,
  with derived connectives `imp`, `iff`, `conjList`, `disjList`, `conjFinset`, `disjFinset`, and
  `atomFormula`.
- `PropositionalLogic.eval`, `PropositionalLogic.indicator`, `PropositionalLogic.truthSet`,
  `PropositionalLogic.Satisfies`, `PropositionalLogic.valAt`: Boolean truth-assignment evaluation,
  set-valued truth sets, satisfaction, and local Boolean valuations.
- `PropositionalLogic.IsTautology`, `PropositionalLogic.IsSatisfiable`,
  `PropositionalLogic.Entails`, `PropositionalLogic.SemEquiv`, `PropositionalLogic.theory`,
  `PropositionalLogic.TheoryEquiv`, `PropositionalLogic.theoryEquivSetoid`: tautologies (classical
  validity), satisfiability, entailment, semantic equivalence, and pointwise theory equivalence.
- `PropositionalLogic.compatibleAtoms`, `PropositionalLogic.entails_atomFormula_iff_eval`,
  `PropositionalLogic.semEquiv_disjList_compatibleAtoms`,
  `PropositionalLogic.semEquiv_disjFinset_compatibleAtoms`,
  `PropositionalLogic.truthSet_eq_biUnion_compatibleAtoms`: atom completeness and atomic
  disjunctive normal form over finite signatures.

## References

* Enderton, H. B. (2001), A Mathematical Introduction to Logic (2nd ed.), Academic Press —
  standard textbook reference for classical propositional syntax, truth-assignment semantics,
  and normal forms (lacking in module docstring and annotations).
* Carnap, R. (1950), Logical Foundations of Probability, University of Chicago Press — classical
  source for complete state descriptions (atoms) over a finite propositional signature.
* Adam Bjorndahl, Joseph Y. Halpern, *Language-based Decisions*, arXiv:2106.11494 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace PropositionalLogic

section Syntax

/-- Formulas of classical propositional logic over a variable type `Φ`. -/
inductive PropFormula (Φ : Type*) : Type _ where
  /-- Propositional variable `p : Φ`. -/
  | var : Φ → PropFormula Φ
  /-- Verum constant `⊤`. -/
  | top : PropFormula Φ
  /-- Falsum constant `⊥`. -/
  | bot : PropFormula Φ
  /-- Classical negation `¬ φ`. -/
  | neg : PropFormula Φ → PropFormula Φ
  /-- Conjunction `φ ∧ ψ`. -/
  | and : PropFormula Φ → PropFormula Φ → PropFormula Φ
  /-- Disjunction `φ ∨ ψ`. -/
  | or : PropFormula Φ → PropFormula Φ → PropFormula Φ
  deriving DecidableEq

/-- Default propositional formula `⊤`. -/
instance PropFormula.instInhabited (Φ : Type*) : Inhabited (PropFormula Φ) := ⟨.top⟩

/-- Every propositional formula type `PropFormula Φ` is nontrivial (`⊤ ≠ ⊥`). -/
instance PropFormula.instNontrivial (Φ : Type*) : Nontrivial (PropFormula Φ) :=
  ⟨⟨.top, .bot, nofun⟩⟩

variable {Φ : Type*}

/-- Material implication `φ → ψ`, defined as `(¬ φ) ∨ ψ`. -/
def imp (φ ψ : PropFormula Φ) : PropFormula Φ := .or (.neg φ) ψ

lemma imp_def (φ ψ : PropFormula Φ) : imp φ ψ = .or (.neg φ) ψ := rfl

/-- Material biconditional `φ ↔ ψ`, defined as `(φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : PropFormula Φ) : PropFormula Φ := .and (imp φ ψ) (imp ψ φ)

lemma iff_def (φ ψ : PropFormula Φ) : iff φ ψ = .and (imp φ ψ) (imp ψ φ) := rfl

/-- Finite conjunction of a list of propositional formulas, folding right with `⊤` and `∧`. -/
def conjList : List (PropFormula Φ) → PropFormula Φ
  | [] => .top
  | φ :: l => .and φ (conjList l)

lemma conjList_def (l : List (PropFormula Φ)) :
    conjList l = match l with | [] => .top | φ :: tl => .and φ (conjList tl) := by
  cases l <;> rfl

@[simp, grind =] lemma conjList_nil : conjList ([] : List (PropFormula Φ)) = .top := rfl

@[simp, grind =] lemma conjList_cons (φ : PropFormula Φ) (l : List (PropFormula Φ)) :
    conjList (φ :: l) = .and φ (conjList l) := rfl

/-- Finite disjunction of a list of propositional formulas, folding right with `⊥` and `∨`. -/
def disjList : List (PropFormula Φ) → PropFormula Φ
  | [] => .bot
  | φ :: l => .or φ (disjList l)

lemma disjList_def (l : List (PropFormula Φ)) :
    disjList l = match l with | [] => .bot | φ :: tl => .or φ (disjList tl) := by
  cases l <;> rfl

@[simp, grind =] lemma disjList_nil : disjList ([] : List (PropFormula Φ)) = .bot := rfl

@[simp, grind =] lemma disjList_cons (φ : PropFormula Φ) (l : List (PropFormula Φ)) :
    disjList (φ :: l) = .or φ (disjList l) := rfl

/-- Finite conjunction of a `Finset` of propositional formulas via `Finset.toList`. -/
noncomputable def conjFinset (s : Finset (PropFormula Φ)) : PropFormula Φ := conjList s.toList

lemma conjFinset_def (s : Finset (PropFormula Φ)) : conjFinset s = conjList s.toList := rfl

/-- Finite disjunction of a `Finset` of propositional formulas via `Finset.toList`. -/
noncomputable def disjFinset (s : Finset (PropFormula Φ)) : PropFormula Φ := disjList s.toList

lemma disjFinset_def (s : Finset (PropFormula Φ)) : disjFinset s = disjList s.toList := rfl

/-- Complete atomic state description `α_X` for a subset `X : Finset Φ` over a finite variable
type `Φ`: the conjunction over all `p : Φ` of `var p` if `p ∈ X` and `neg (var p)` otherwise. -/
noncomputable def atomFormula [Fintype Φ] (X : Finset Φ) : PropFormula Φ := by
  classical
  exact conjList ((Finset.univ : Finset Φ).toList.map
    fun p ↦ if p ∈ X then .var p else .neg (.var p))

lemma atomFormula_def [Fintype Φ] (X : Finset Φ) :
    atomFormula X = by
      classical
      exact conjList ((Finset.univ : Finset Φ).toList.map
        fun p ↦ if p ∈ X then .var p else .neg (.var p)) :=
  rfl

end Syntax

section Semantics

universe v
variable {Φ : Type v} {Ω : Type*}

/-- Boolean truth-assignment evaluation `eval v φ : Bool` along `v : Φ → Bool`. -/
def eval (v : Φ → Bool) : PropFormula Φ → Bool
  | .var p => v p
  | .top => true
  | .bot => false
  | .neg φ => !(eval v φ)
  | .and φ ψ => eval v φ && eval v ψ
  | .or φ ψ => eval v φ || eval v ψ

lemma eval_def (v : Φ → Bool) (φ : PropFormula Φ) :
    eval v φ = match φ with
      | .var p => v p | .top => true | .bot => false
      | .neg ψ => !(eval v ψ) | .and ψ χ => eval v ψ && eval v χ
      | .or ψ χ => eval v ψ || eval v χ := by
  cases φ <;> rfl

@[simp, grind =] lemma eval_var (v : Φ → Bool) (p : Φ) : eval v (.var p) = v p := rfl

@[simp, grind =] lemma eval_top (v : Φ → Bool) : eval v .top = true := rfl

@[simp, grind =] lemma eval_bot (v : Φ → Bool) : eval v .bot = false := rfl

@[simp, grind =] lemma eval_neg (v : Φ → Bool) (φ : PropFormula Φ) :
    eval v (.neg φ) = !(eval v φ) := rfl

@[simp, grind =] lemma eval_and (v : Φ → Bool) (φ ψ : PropFormula Φ) :
    eval v (.and φ ψ) = (eval v φ && eval v ψ) := rfl

@[simp, grind =] lemma eval_or (v : Φ → Bool) (φ ψ : PropFormula Φ) :
    eval v (.or φ ψ) = (eval v φ || eval v ψ) := rfl

/-- Evaluation of material implication `PropositionalLogic.imp`. -/
@[simp, grind =]
theorem eval_imp (v : Φ → Bool) (φ ψ : PropFormula Φ) :
    eval v (imp φ ψ) = (!(eval v φ) || eval v ψ) := rfl

/-- Evaluation of material biconditional `PropositionalLogic.iff`. -/
@[simp, grind =]
theorem eval_iff (v : Φ → Bool) (φ ψ : PropFormula Φ) :
    eval v (iff φ ψ) = (eval v φ == eval v ψ) := by
  rw [iff_def, eval_and, eval_imp, eval_imp]
  cases eval v φ <;> cases eval v ψ <;> rfl

/-- Evaluation of `conjList l` is `true` iff every formula in `l` evaluates to `true`. -/
@[simp, grind =]
theorem eval_conjList_eq_true_iff (v : Φ → Bool) (l : List (PropFormula Φ)) :
    eval v (conjList l) = true ↔ ∀ φ ∈ l, eval v φ = true := by
  induction l with | nil => simp | cons ψ tl ih => simp [ih]

/-- Evaluation of `disjList l` is `true` iff some formula in `l` evaluates to `true`. -/
@[simp, grind =]
theorem eval_disjList_eq_true_iff (v : Φ → Bool) (l : List (PropFormula Φ)) :
    eval v (disjList l) = true ↔ ∃ φ ∈ l, eval v φ = true := by
  induction l with | nil => simp | cons ψ tl ih => simp [ih]

/-- Evaluation of `conjFinset s` is `true` iff every formula in `s` evaluates to `true`. -/
@[simp, grind =]
theorem eval_conjFinset_eq_true_iff (v : Φ → Bool) (s : Finset (PropFormula Φ)) :
    eval v (conjFinset s) = true ↔ ∀ φ ∈ s, eval v φ = true := by
  rw [conjFinset_def, eval_conjList_eq_true_iff]; simp

/-- Evaluation of `disjFinset s` is `true` iff some formula in `s` evaluates to `true`. -/
@[simp, grind =]
theorem eval_disjFinset_eq_true_iff (v : Φ → Bool) (s : Finset (PropFormula Φ)) :
    eval v (disjFinset s) = true ↔ ∃ φ ∈ s, eval v φ = true := by
  rw [disjFinset_def, eval_disjList_eq_true_iff]; simp

/-- Boolean indicator truth assignment `χ_X : Φ → Bool` assigning `true` precisely to elements of
`X : Finset Φ`. -/
noncomputable def indicator (X : Finset Φ) : Φ → Bool := fun p ↦ by
  classical exact decide (p ∈ X)

lemma indicator_def (X : Finset Φ) (p : Φ) :
    indicator X p = by classical exact decide (p ∈ X) := rfl

@[simp, grind =] lemma indicator_eq_true_iff (X : Finset Φ) (p : Φ) :
    indicator X p = true ↔ p ∈ X := by classical simp [indicator]

@[simp, grind =] lemma indicator_eq_false_iff (X : Finset Φ) (p : Φ) :
    indicator X p = false ↔ p ∉ X := by classical simp [indicator]

/-- Truth set `⟦φ⟧_V ⊆ Ω` of a propositional formula `φ` under `V : Φ → Set Ω`. -/
def truthSet (V : Φ → Set Ω) : PropFormula Φ → Set Ω
  | .var p => V p
  | .top => Set.univ
  | .bot => ∅
  | .neg φ => (truthSet V φ)ᶜ
  | .and φ ψ => truthSet V φ ∩ truthSet V ψ
  | .or φ ψ => truthSet V φ ∪ truthSet V ψ

lemma truthSet_def (V : Φ → Set Ω) (φ : PropFormula Φ) :
    truthSet V φ = match φ with
      | .var p => V p | .top => Set.univ | .bot => ∅
      | .neg ψ => (truthSet V ψ)ᶜ | .and ψ χ => truthSet V ψ ∩ truthSet V χ
      | .or ψ χ => truthSet V ψ ∪ truthSet V χ := by
  cases φ <;> rfl

@[simp, grind =] lemma truthSet_var (V : Φ → Set Ω) (p : Φ) : truthSet V (.var p) = V p := rfl

@[simp, grind =] lemma truthSet_top (V : Φ → Set Ω) : truthSet V .top = Set.univ := rfl

@[simp, grind =] lemma truthSet_bot (V : Φ → Set Ω) : truthSet V .bot = ∅ := rfl

@[simp, grind =] lemma truthSet_neg (V : Φ → Set Ω) (φ : PropFormula Φ) :
    truthSet V (.neg φ) = (truthSet V φ)ᶜ := rfl

@[simp, grind =] lemma truthSet_and (V : Φ → Set Ω) (φ ψ : PropFormula Φ) :
    truthSet V (.and φ ψ) = truthSet V φ ∩ truthSet V ψ := rfl

@[simp, grind =] lemma truthSet_or (V : Φ → Set Ω) (φ ψ : PropFormula Φ) :
    truthSet V (.or φ ψ) = truthSet V φ ∪ truthSet V ψ := rfl

/-- Truth set of material implication `PropositionalLogic.imp`. -/
@[simp, grind =]
theorem truthSet_imp (V : Φ → Set Ω) (φ ψ : PropFormula Φ) :
    truthSet V (imp φ ψ) = (truthSet V φ)ᶜ ∪ truthSet V ψ := rfl

/-- Truth set of material biconditional `PropositionalLogic.iff`. -/
@[simp, grind =]
theorem truthSet_iff (V : Φ → Set Ω) (φ ψ : PropFormula Φ) :
    truthSet V (iff φ ψ) =
      ((truthSet V φ)ᶜ ∪ truthSet V ψ) ∩ ((truthSet V ψ)ᶜ ∪ truthSet V φ) := rfl

/-- Truth set of a list conjunction `conjList l` equals the indexed intersection over `l`. -/
@[simp, grind =]
theorem truthSet_conjList (V : Φ → Set Ω) (l : List (PropFormula Φ)) :
    truthSet V (conjList l) = ⋂ φ ∈ l, truthSet V φ := by
  induction l with | nil => simp | cons ψ tl ih => ext ω; simp [ih]

/-- Truth set of a list disjunction `disjList l` equals the indexed union over `l`. -/
@[simp, grind =]
theorem truthSet_disjList (V : Φ → Set Ω) (l : List (PropFormula Φ)) :
    truthSet V (disjList l) = ⋃ φ ∈ l, truthSet V φ := by
  induction l with | nil => simp | cons ψ tl ih => ext ω; simp [ih]

/-- Truth set of a finite-set conjunction `conjFinset s` equals the indexed intersection over
`s`. -/
@[simp, grind =]
theorem truthSet_conjFinset (V : Φ → Set Ω) (s : Finset (PropFormula Φ)) :
    truthSet V (conjFinset s) = ⋂ φ ∈ s, truthSet V φ := by
  rw [conjFinset_def, truthSet_conjList]; ext ω; simp

/-- Truth set of a finite-set disjunction `disjFinset s` equals the indexed union over `s`. -/
@[simp, grind =]
theorem truthSet_disjFinset (V : Φ → Set Ω) (s : Finset (PropFormula Φ)) :
    truthSet V (disjFinset s) = ⋃ φ ∈ s, truthSet V φ := by
  rw [disjFinset_def, truthSet_disjList]; ext ω; simp

/-- Satisfaction relation `(Ω, V), ω ⊨ φ`, defined as membership `ω ∈ truthSet V φ`. -/
def Satisfies (V : Φ → Set Ω) (ω : Ω) (φ : PropFormula Φ) : Prop := ω ∈ truthSet V φ

lemma satisfies_def (V : Φ → Set Ω) (ω : Ω) (φ : PropFormula Φ) :
    Satisfies V ω φ = (ω ∈ truthSet V φ) := rfl

@[simp, grind =] lemma satisfies_iff {V : Φ → Set Ω} {ω : Ω} {φ : PropFormula Φ} :
    Satisfies V ω φ ↔ ω ∈ truthSet V φ := Iff.rfl

/-- Local Boolean truth assignment `v_{V, ω} : Φ → Bool` extracted from an atomic valuation
`V : Φ → Set Ω` at a point `ω : Ω`. -/
noncomputable def valAt (V : Φ → Set Ω) (ω : Ω) : Φ → Bool := fun p ↦ by
  classical exact decide (ω ∈ V p)

lemma valAt_def (V : Φ → Set Ω) (ω : Ω) (p : Φ) :
    valAt V ω p = by classical exact decide (ω ∈ V p) := rfl

@[simp, grind =] lemma valAt_eq_true_iff (V : Φ → Set Ω) (ω : Ω) (p : Φ) :
    valAt V ω p = true ↔ ω ∈ V p := by classical simp [valAt]

/-- Pointwise bridge between set-valued truth sets and Boolean evaluation:
`ω ∈ truthSet V φ ↔ eval (valAt V ω) φ = true`. -/
theorem mem_truthSet_iff_eval (V : Φ → Set Ω) (ω : Ω) (φ : PropFormula Φ) :
    ω ∈ truthSet V φ ↔ eval (valAt V ω) φ = true := by
  induction φ with
  | var p => simp
  | top => simp
  | bot => simp
  | neg ψ ih => simp [ih]
  | and ψ χ ihψ ihχ => simp [ihψ, ihχ]
  | or ψ χ ihψ ihχ => simp [ihψ, ihχ]

/-- Classical tautology (validity): `φ` evaluates to `true` under every truth assignment. -/
def IsTautology (φ : PropFormula Φ) : Prop := ∀ v : Φ → Bool, eval v φ = true

lemma isTautology_def (φ : PropFormula Φ) :
    IsTautology φ = (∀ v : Φ → Bool, eval v φ = true) := rfl

@[simp, grind =] lemma isTautology_iff {φ : PropFormula Φ} :
    IsTautology φ ↔ ∀ v : Φ → Bool, eval v φ = true := Iff.rfl

/-- Model-theoretic characterization of tautologies: `φ` is a tautology iff its truth set equals
`Set.univ` in every nonempty model `(Ω, V)` at universe level `u`. -/
theorem isTautology_iff_forall_truthSet_eq_univ.{u} {φ : PropFormula Φ} :
    IsTautology φ ↔ ∀ (Ω : Type u) [Nonempty Ω] (V : Φ → Set Ω), truthSet V φ = Set.univ := by
  refine ⟨fun h Ω _ V ↦ ?_, fun h v ↦ ?_⟩
  · ext ω; simp [mem_truthSet_iff_eval, h (valAt V ω)]
  · let V : Φ → Set (PUnit.{u + 1}) := fun p ↦ if v p = true then Set.univ else ∅
    have hmem : PUnit.unit ∈ truthSet V φ := by rw [h PUnit.{u + 1} V]; trivial
    have hval : valAt V PUnit.unit = v := by
      funext p; cases hp : v p <;> simp [V, valAt, hp]
    simpa [hval] using (mem_truthSet_iff_eval V PUnit.unit φ).mp hmem

/-- Classical satisfiability: there exists a truth assignment `v : Φ → Bool` making `φ` true. -/
def IsSatisfiable (φ : PropFormula Φ) : Prop := ∃ v : Φ → Bool, eval v φ = true

lemma isSatisfiable_def (φ : PropFormula Φ) :
    IsSatisfiable φ = (∃ v : Φ → Bool, eval v φ = true) := rfl

lemma isSatisfiable_iff {φ : PropFormula Φ} :
    IsSatisfiable φ ↔ ∃ v : Φ → Bool, eval v φ = true := Iff.rfl

/-- Semantic entailment `φ ⊨ ψ`, defined as tautologyhood of `imp φ ψ`. -/
def Entails (φ ψ : PropFormula Φ) : Prop := IsTautology (imp φ ψ)

lemma entails_def (φ ψ : PropFormula Φ) : Entails φ ψ = IsTautology (imp φ ψ) := rfl

/-- Characterization of semantic entailment via Boolean truth assignments. -/
theorem entails_iff_eval {φ ψ : PropFormula Φ} :
    Entails φ ψ ↔ ∀ v : Φ → Bool, eval v φ = true → eval v ψ = true := by
  simp only [Entails, isTautology_iff, eval_imp, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨fun h v hφ ↦ ?_, fun h v ↦ ?_⟩
  · rcases h v with hfalse | htrue
    · rw [hφ] at hfalse; exact absurd hfalse (by decide)
    · exact htrue
  · cases hφ : eval v φ
    · exact Or.inl rfl
    · exact Or.inr (h v hφ)

/-- Model-theoretic characterization of semantic entailment via truth-set inclusion across all
nonempty models at universe level `u`. -/
theorem entails_iff_forall_truthSet_subset.{u} {φ ψ : PropFormula Φ} :
    Entails φ ψ ↔ ∀ (Ω : Type u) [Nonempty Ω] (V : Φ → Set Ω), truthSet V φ ⊆ truthSet V ψ := by
  rw [entails_def, isTautology_iff_forall_truthSet_eq_univ.{v, u}]
  refine ⟨fun h Ω _ V ω hω ↦ ?_, fun h Ω _ V ↦ ?_⟩
  · have hmem : ω ∈ truthSet V (imp φ ψ) := by rw [h Ω V]; trivial
    rcases hmem with hnot | hψ
    · exact absurd hω hnot
    · exact hψ
  · ext ω
    simp only [truthSet_imp, Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases hω : ω ∈ truthSet V φ
    · exact Or.inr (h Ω V hω)
    · exact Or.inl hω

/-- Semantic entailment implies truth-set inclusion in every model `(Ω, V)`. -/
theorem Entails.truthSet_subset {φ ψ : PropFormula Φ} (h : Entails φ ψ) (V : Φ → Set Ω) :
    truthSet V φ ⊆ truthSet V ψ := fun ω hω ↦
  (mem_truthSet_iff_eval V ω ψ).mpr
    (entails_iff_eval.mp h (valAt V ω) ((mem_truthSet_iff_eval V ω φ).mp hω))

/-- Reflexivity of semantic entailment. -/
theorem Entails.refl (φ : PropFormula Φ) : Entails φ φ :=
  entails_iff_eval.mpr fun _ h ↦ h

/-- Transitivity of semantic entailment. -/
theorem Entails.trans {φ ψ χ : PropFormula Φ} (h₁ : Entails φ ψ) (h₂ : Entails ψ χ) :
    Entails φ χ :=
  entails_iff_eval.mpr fun v hφ ↦ entails_iff_eval.mp h₂ v (entails_iff_eval.mp h₁ v hφ)

/-- Semantic equivalence `φ ≡ ψ`, defined as tautologyhood of `iff φ ψ`. -/
def SemEquiv (φ ψ : PropFormula Φ) : Prop := IsTautology (iff φ ψ)

lemma semEquiv_def (φ ψ : PropFormula Φ) : SemEquiv φ ψ = IsTautology (iff φ ψ) := rfl

/-- Characterization of semantic equivalence as pointwise equality of Boolean evaluations. -/
theorem semEquiv_iff_eval {φ ψ : PropFormula Φ} :
    SemEquiv φ ψ ↔ ∀ v : Φ → Bool, eval v φ = eval v ψ := by simp [SemEquiv]

/-- Semantic equivalence implies equality of truth sets in every model `(Ω, V)`. -/
theorem SemEquiv.truthSet_eq {φ ψ : PropFormula Φ} (h : SemEquiv φ ψ) (V : Φ → Set Ω) :
    truthSet V φ = truthSet V ψ := by
  ext ω; rw [mem_truthSet_iff_eval, mem_truthSet_iff_eval, semEquiv_iff_eval.mp h (valAt V ω)]

/-- Reflexivity of semantic equivalence. -/
theorem SemEquiv.refl (φ : PropFormula Φ) : SemEquiv φ φ :=
  semEquiv_iff_eval.mpr fun _ ↦ rfl

/-- Symmetry of semantic equivalence. -/
theorem SemEquiv.symm {φ ψ : PropFormula Φ} (h : SemEquiv φ ψ) : SemEquiv ψ φ :=
  semEquiv_iff_eval.mpr fun v ↦ (semEquiv_iff_eval.mp h v).symm

/-- Transitivity of semantic equivalence. -/
theorem SemEquiv.trans {φ ψ χ : PropFormula Φ} (h₁ : SemEquiv φ ψ) (h₂ : SemEquiv ψ χ) :
    SemEquiv φ χ :=
  semEquiv_iff_eval.mpr fun v ↦ (semEquiv_iff_eval.mp h₁ v).trans (semEquiv_iff_eval.mp h₂ v)

/-- Two formulas are semantically equivalent if and only if they mutually entail each other. -/
theorem semEquiv_iff_entails_and_entails {φ ψ : PropFormula Φ} :
    SemEquiv φ ψ ↔ Entails φ ψ ∧ Entails ψ φ := by
  rw [semEquiv_iff_eval, entails_iff_eval, entails_iff_eval]
  refine ⟨fun h ↦ ⟨fun v hφ ↦ by rw [← h v]; exact hφ, fun v hψ ↦ by rw [h v]; exact hψ⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ v
  cases hφ : eval v φ <;> cases hψ : eval v ψ
  · rfl
  · exact (h₂ v hψ).symm.trans hφ |>.symm
  · exact (h₁ v hφ).symm.trans hψ
  · rfl

/-- The propositional theory `{φ | ω ∈ truthSet V φ}` of a point `ω : Ω` under `V : Φ → Set Ω`. -/
def theory (V : Φ → Set Ω) (ω : Ω) : Set (PropFormula Φ) := {φ | ω ∈ truthSet V φ}

lemma theory_def (V : Φ → Set Ω) (ω : Ω) : theory V ω = {φ | ω ∈ truthSet V φ} := rfl

@[simp, grind =] lemma mem_theory_iff {V : Φ → Set Ω} {ω : Ω} {φ : PropFormula Φ} :
    φ ∈ theory V ω ↔ ω ∈ truthSet V φ := Iff.rfl

/-- Pointwise propositional theory equivalence: `ω₁` and `ω₂` satisfy the same formulas under
`V`. -/
def TheoryEquiv (V : Φ → Set Ω) (ω₁ ω₂ : Ω) : Prop := theory V ω₁ = theory V ω₂

lemma theoryEquiv_def (V : Φ → Set Ω) (ω₁ ω₂ : Ω) :
    TheoryEquiv V ω₁ ω₂ = (theory V ω₁ = theory V ω₂) := rfl

/-- Two points are theory-equivalent under `V` iff they agree on every atomic variable `p : Φ`. -/
theorem theoryEquiv_iff_forall_var {V : Φ → Set Ω} {ω₁ ω₂ : Ω} :
    TheoryEquiv V ω₁ ω₂ ↔ ∀ p : Φ, ω₁ ∈ V p ↔ ω₂ ∈ V p := by
  refine ⟨fun h p ↦ ?_, fun h ↦ ?_⟩
  · have hp : PropFormula.var p ∈ theory V ω₁ ↔ PropFormula.var p ∈ theory V ω₂ := by rw [h]
    simpa using hp
  · have hval : valAt V ω₁ = valAt V ω₂ := by funext p; classical simp [valAt, h p]
    ext φ; simp [mem_truthSet_iff_eval, hval]

/-- `TheoryEquiv V` is an equivalence relation on `Ω`. -/
theorem theoryEquiv_equivalence (V : Φ → Set Ω) : Equivalence (TheoryEquiv V) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- The `Setoid` on `Ω` induced by `TheoryEquiv V`. -/
def theoryEquivSetoid (V : Φ → Set Ω) : Setoid Ω where
  r := TheoryEquiv V
  iseqv := theoryEquiv_equivalence V

@[simp] lemma theoryEquivSetoid_r (V : Φ → Set Ω) (ω₁ ω₂ : Ω) :
    (theoryEquivSetoid V).r ω₁ ω₂ ↔ TheoryEquiv V ω₁ ω₂ := Iff.rfl

end Semantics

section AtomsAndDNF

variable {Φ : Type*} [Fintype Φ] {Ω : Type*}

/-- An atom `atomFormula X` evaluates to `true` under `v` iff `v` agrees pointwise with `X`. -/
theorem eval_atomFormula_iff (v : Φ → Bool) (X : Finset Φ) :
    eval v (atomFormula X) = true ↔ ∀ p : Φ, v p = true ↔ p ∈ X := by
  classical
  rw [atomFormula_def, eval_conjList_eq_true_iff]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine ⟨fun h p ↦ ?_, fun h p ↦ ?_⟩
  · have hp := h p
    by_cases hpX : p ∈ X
    · simp only [hpX, ↓reduceIte, eval_var] at hp
      exact ⟨fun _ ↦ hpX, fun _ ↦ hp⟩
    · simp only [hpX, ↓reduceIte, eval_neg, eval_var, Bool.not_eq_true'] at hp
      exact ⟨fun hv ↦ absurd (hv.symm.trans hp) (by decide), fun hmem ↦ absurd hmem hpX⟩
  · by_cases hpX : p ∈ X
    · simp only [hpX, ↓reduceIte, eval_var]; exact (h p).mpr hpX
    · simp only [hpX, ↓reduceIte, eval_neg, eval_var, Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr fun hv ↦ hpX ((h p).mp hv)

/-- Under the indicator valuation `indicator Y`, `atomFormula X` evaluates to `true` iff `Y = X`.
-/
theorem eval_indicator_atomFormula_iff (Y X : Finset Φ) :
    eval (indicator Y) (atomFormula X) = true ↔ Y = X := by
  rw [eval_atomFormula_iff]; simp [Finset.ext_iff]

/-- Distinct subsets of a finite variable type `Φ` yield syntactically distinct atoms. -/
theorem atomFormula_injective : Function.Injective (atomFormula (Φ := Φ)) := fun X Y h ↦
  (eval_indicator_atomFormula_iff X Y).mp (by rw [← h, eval_indicator_atomFormula_iff])

/-- Membership in the truth set of `atomFormula X` means matching `X` on every variable `p : Φ`. -/
theorem mem_truthSet_atomFormula_iff (V : Φ → Set Ω) (ω : Ω) (X : Finset Φ) :
    ω ∈ truthSet V (atomFormula X) ↔ ∀ p : Φ, ω ∈ V p ↔ p ∈ X := by
  rw [mem_truthSet_iff_eval, eval_atomFormula_iff]; simp

/-- Any two points in the truth set of the same atom `atomFormula X` are theory-equivalent. -/
theorem theoryEquiv_of_mem_truthSet_atomFormula {V : Φ → Set Ω} {ω₁ ω₂ : Ω} {X : Finset Φ}
    (h₁ : ω₁ ∈ truthSet V (atomFormula X)) (h₂ : ω₂ ∈ truthSet V (atomFormula X)) :
    TheoryEquiv V ω₁ ω₂ := by
  rw [theoryEquiv_iff_forall_var]
  rw [mem_truthSet_atomFormula_iff] at h₁ h₂
  exact fun p ↦ (h₁ p).trans (h₂ p).symm

/-- An atom `atomFormula X` semantically entails `φ` iff `φ` evaluates to `true` at `indicator X`.
-/
theorem entails_atomFormula_iff_eval (X : Finset Φ) (φ : PropFormula Φ) :
    Entails (atomFormula X) φ ↔ eval (indicator X) φ = true := by
  rw [entails_iff_eval]
  refine ⟨fun h ↦ h (indicator X) ((eval_indicator_atomFormula_iff X X).mpr rfl), fun h v hv ↦ ?_⟩
  have hveq : v = indicator X := by
    funext p
    have hp := (eval_atomFormula_iff v X).mp hv p
    cases hvp : v p
    · symm; rw [indicator_eq_false_iff]
      intro hpX; have ht := hp.mpr hpX; rw [hvp] at ht; exact absurd ht (by decide)
    · symm; rw [indicator_eq_true_iff]; exact hp.mp hvp
  rw [hveq]; exact h

/-- Completeness of atoms: every atom `atomFormula X` entails either `φ` or `neg φ`. -/
theorem atomFormula_determines (X : Finset Φ) (φ : PropFormula Φ) :
    Entails (atomFormula X) φ ∨ Entails (atomFormula X) (.neg φ) := by
  simp only [entails_atomFormula_iff_eval, eval_neg, Bool.not_eq_true']
  cases eval (indicator X) φ <;> simp

/-- Consistency of atoms: no atom `atomFormula X` entails both `φ` and `neg φ`. -/
theorem not_entails_atomFormula_and_neg (X : Finset Φ) (φ : PropFormula Φ) :
    ¬ (Entails (atomFormula X) φ ∧ Entails (atomFormula X) (.neg φ)) := by
  simp [entails_atomFormula_iff_eval]

/-- An atom `atomFormula X` entails `var p` iff `p ∈ X`. -/
@[simp, grind =]
theorem entails_atomFormula_var_iff (X : Finset Φ) (p : Φ) :
    Entails (atomFormula X) (.var p) ↔ p ∈ X := by simp [entails_atomFormula_iff_eval]

/-- Every atom `atomFormula X` entails `top`. -/
@[simp]
theorem entails_atomFormula_top (X : Finset Φ) : Entails (atomFormula X) .top := by
  simp [entails_atomFormula_iff_eval]

/-- No atom `atomFormula X` entails `bot`. -/
@[simp]
theorem not_entails_atomFormula_bot (X : Finset Φ) : ¬ Entails (atomFormula X) .bot := by
  simp [entails_atomFormula_iff_eval]

/-- Atom entailment commutes with classical negation. -/
theorem entails_atomFormula_neg_iff (X : Finset Φ) (φ : PropFormula Φ) :
    Entails (atomFormula X) (.neg φ) ↔ ¬ Entails (atomFormula X) φ := by
  simp [entails_atomFormula_iff_eval]

/-- Atom entailment commutes with conjunction. -/
theorem entails_atomFormula_and_iff (X : Finset Φ) (φ ψ : PropFormula Φ) :
    Entails (atomFormula X) (.and φ ψ) ↔
      Entails (atomFormula X) φ ∧ Entails (atomFormula X) ψ := by
  simp [entails_atomFormula_iff_eval]

/-- Atom entailment commutes with disjunction. -/
theorem entails_atomFormula_or_iff (X : Finset Φ) (φ ψ : PropFormula Φ) :
    Entails (atomFormula X) (.or φ ψ) ↔
      Entails (atomFormula X) φ ∨ Entails (atomFormula X) ψ := by
  simp [entails_atomFormula_iff_eval]

/-- Atom entailment commutes with material implication. -/
theorem entails_atomFormula_imp_iff (X : Finset Φ) (φ ψ : PropFormula Φ) :
    Entails (atomFormula X) (imp φ ψ) ↔
      (Entails (atomFormula X) φ → Entails (atomFormula X) ψ) := by
  simp only [entails_atomFormula_iff_eval, eval_imp, Bool.or_eq_true, Bool.not_eq_true']
  cases eval (indicator X) φ <;> cases eval (indicator X) ψ <;> simp

/-- Atom entailment commutes with material biconditional. -/
theorem entails_atomFormula_iff_iff (X : Finset Φ) (φ ψ : PropFormula Φ) :
    Entails (atomFormula X) (iff φ ψ) ↔
      (Entails (atomFormula X) φ ↔ Entails (atomFormula X) ψ) := by
  simp [entails_atomFormula_iff_eval]

/-- One atom `atomFormula X` entails another `atomFormula Y` iff `X = Y`. -/
@[simp, grind =]
theorem entails_atomFormula_atomFormula_iff (X Y : Finset Φ) :
    Entails (atomFormula X) (atomFormula Y) ↔ X = Y := by
  rw [entails_atomFormula_iff_eval, eval_indicator_atomFormula_iff]

/-- The finite set of subsets `X : Finset Φ` whose atom `atomFormula X` entails `φ`. -/
noncomputable def compatibleAtoms (φ : PropFormula Φ) : Finset (Finset Φ) := by
  classical exact Finset.univ.filter fun X ↦ Entails (atomFormula X) φ

lemma compatibleAtoms_def (φ : PropFormula Φ) :
    compatibleAtoms φ = by classical exact Finset.univ.filter fun X ↦ Entails (atomFormula X) φ :=
  rfl

/-- Membership in `compatibleAtoms φ` is equivalent to `Entails (atomFormula X) φ`. -/
@[simp, grind =]
theorem mem_compatibleAtoms_iff (X : Finset Φ) (φ : PropFormula Φ) :
    X ∈ compatibleAtoms φ ↔ Entails (atomFormula X) φ := by
  classical simp [compatibleAtoms]

/-- `compatibleAtoms φ` is nonempty if and only if `φ` is satisfiable. -/
theorem compatibleAtoms_nonempty_iff (φ : PropFormula Φ) :
    (compatibleAtoms φ).Nonempty ↔ IsSatisfiable φ := by
  classical
  refine ⟨fun ⟨X, hX⟩ ↦ ⟨indicator X, (entails_atomFormula_iff_eval X φ).mp
    ((mem_compatibleAtoms_iff X φ).mp hX)⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  let X : Finset Φ := Finset.univ.filter fun p ↦ v p = true
  have hind : indicator X = v := by funext p; cases hp : v p <;> simp [X, hp]
  refine ⟨X, (mem_compatibleAtoms_iff X φ).mpr ?_⟩
  rw [entails_atomFormula_iff_eval, hind]; exact hv

/-- Atomic disjunctive normal form along any list enumerating `compatibleAtoms φ`. -/
theorem semEquiv_disjList_compatibleAtoms (φ : PropFormula Φ) (L : List (Finset Φ))
    (hL : ∀ X : Finset Φ, X ∈ L ↔ Entails (atomFormula X) φ) :
    SemEquiv φ (disjList (L.map atomFormula)) := by
  classical
  rw [semEquiv_iff_eval]
  intro v
  let Xv : Finset Φ := Finset.univ.filter fun p ↦ v p = true
  have hind : indicator Xv = v := by funext p; cases hp : v p <;> simp [Xv, hp]
  have hiff : eval v φ = true ↔ eval v (disjList (L.map atomFormula)) = true := by
    rw [eval_disjList_eq_true_iff]
    refine ⟨fun hφ ↦ ⟨atomFormula Xv, List.mem_map.mpr ⟨Xv, (hL Xv).mpr ?_, rfl⟩, ?_⟩, ?_⟩
    · rw [entails_atomFormula_iff_eval, hind]; exact hφ
    · rw [← hind, eval_indicator_atomFormula_iff]
    · rintro ⟨ψ, hψ, hval⟩
      rcases List.mem_map.mp hψ with ⟨X, hXL, rfl⟩
      exact entails_iff_eval.mp ((hL X).mp hXL) v hval
  cases h₁ : eval v φ <;> cases h₂ : eval v (disjList (L.map atomFormula))
  · rfl
  · exact absurd (hiff.mpr h₂) (by rw [h₁]; decide)
  · exact absurd (hiff.mp h₁) (by rw [h₂]; decide)
  · rfl

/-- Canonical atomic disjunctive normal form using `disjFinset` over the `Finset.image` of
`compatibleAtoms φ` under `atomFormula` (using classical equality on `PropFormula Φ`). -/
theorem semEquiv_disjFinset_compatibleAtoms (φ : PropFormula Φ) :
    let _ := Classical.decEq (PropFormula Φ)
    SemEquiv φ (disjFinset ((compatibleAtoms φ).image atomFormula)) := by
  let _ := Classical.decEq (PropFormula Φ)
  have hlist := semEquiv_disjList_compatibleAtoms φ (compatibleAtoms φ).toList fun X ↦ by simp
  refine hlist.trans (semEquiv_iff_eval.mpr fun v ↦ ?_)
  have hiff : eval v (disjList ((compatibleAtoms φ).toList.map atomFormula)) = true ↔
      eval v (disjFinset ((compatibleAtoms φ).image atomFormula)) = true := by simp
  cases h₁ : eval v (disjList ((compatibleAtoms φ).toList.map atomFormula)) <;>
    cases h₂ : eval v (disjFinset ((compatibleAtoms φ).image atomFormula))
  · rfl
  · exact absurd (hiff.mpr h₂) (by rw [h₁]; decide)
  · exact absurd (hiff.mp h₁) (by rw [h₂]; decide)
  · rfl

/-- Truth-set decomposition of `φ` into the union of truth sets of its compatible atoms. -/
theorem truthSet_eq_biUnion_compatibleAtoms (V : Φ → Set Ω) (φ : PropFormula Φ) :
    truthSet V φ = ⋃ X ∈ compatibleAtoms φ, truthSet V (atomFormula X) := by
  let _ := Classical.decEq (PropFormula Φ)
  have h := (semEquiv_disjFinset_compatibleAtoms φ).truthSet_eq V
  rw [truthSet_disjFinset] at h
  rw [h]; ext ω; simp

/-- The truth sets of all atoms `atomFormula X` cover any model domain `Ω`. -/
theorem iUnion_truthSet_atomFormula_eq_univ (V : Φ → Set Ω) :
    ⋃ X : Finset Φ, truthSet V (atomFormula X) = Set.univ := by
  classical
  ext ω
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨Finset.univ.filter fun p ↦ ω ∈ V p, ?_⟩
  rw [mem_truthSet_atomFormula_iff]
  intro p; simp

/-- Distinct atoms have disjoint truth sets in every model `(Ω, V)`. -/
theorem disjoint_truthSet_atomFormula (V : Φ → Set Ω) {X Y : Finset Φ} (h : X ≠ Y) :
    Disjoint (truthSet V (atomFormula X)) (truthSet V (atomFormula Y)) := by
  rw [Set.disjoint_left]
  intro ω hX hY
  rw [mem_truthSet_atomFormula_iff] at hX hY
  apply h; ext p; exact (hX p).symm.trans (hY p)

end AtomsAndDNF

section SeparationWitnesses

/-- Witness on `Fin 2`: `var 0 ∨ ¬ var 0` is a tautology. -/
theorem isTautology_or_var_neg_var_fin2 :
    IsTautology (.or (.var (0 : Fin 2)) (.neg (.var 0))) := by
  intro v; simp only [eval_or, eval_var, eval_neg]; cases v 0 <;> rfl

/-- Witness on `Fin 2`: `var 0` is satisfiable yet not a tautology. -/
theorem isSatisfiable_and_not_isTautology_var_fin2 :
    IsSatisfiable (.var (0 : Fin 2)) ∧ ¬ IsTautology (.var (0 : Fin 2)) := by
  refine ⟨⟨fun _ ↦ true, rfl⟩, fun h ↦ ?_⟩
  have hfalse : eval (fun _ : Fin 2 ↦ false) (.var 0) = true := h (fun _ ↦ false)
  exact absurd hfalse (by decide)

/-- Witness on `Fin 2`: `var 0 ∧ ¬ var 0` is unsatisfiable. -/
theorem not_isSatisfiable_and_var_neg_var_fin2 :
    ¬ IsSatisfiable (.and (.var (0 : Fin 2)) (.neg (.var 0))) := by
  rintro ⟨v, hv⟩; cases h0 : v 0 <;> simp [h0] at hv

/-- Witness on `Fin 2`: the atoms for `∅` and `{0}` are syntactically distinct. -/
theorem atomFormula_empty_ne_singleton_fin2 :
    atomFormula (∅ : Finset (Fin 2)) ≠ atomFormula ({0} : Finset (Fin 2)) := by
  intro h
  have hmem : (0 : Fin 2) ∈ (∅ : Finset (Fin 2)) := by
    rw [atomFormula_injective h]; exact Finset.mem_singleton_self 0
  exact Finset.notMem_empty 0 hmem

end SeparationWitnesses

end PropositionalLogic
