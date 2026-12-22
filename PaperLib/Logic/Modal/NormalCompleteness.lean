module

public import PaperLib.Logic.NonClassical.KripkeSemantics
import Mathlib.Order.Zorn

/-!
# Normal Modal Hilbert Calculi, Canonical Models, and Finite Kripke Completeness

Syntactic combinators (biconditional, reflexive necessity, list conjunctions/disjunctions,
variable and unboxed-variable extraction, simultaneous substitution), classical propositional
Hilbert calculus (`UnimodalFormula.DerivesCL`) with propositional Boolean completeness and
Lindenbaum's lemma, necessitation-free boxed-axiom Hilbert calculi for $\mathbf{K}$,
$\mathbf{K4}$, and $\mathbf{S4}$ (deduction theorems, compactness, admissibility of
necessitation, equivalence with rule-based $\mathbf{K}$, and soundness), canonical models for
normal modal logics, finite Kripke completeness via minimal and Lemmon–Segerberg transitive
filtrations, and separation witnesses. All results use standard Lean axioms.

## Main declarations

- `UnimodalFormula.iff`, `UnimodalFormula.boxdot`, `UnimodalFormula.conjList`,
  `UnimodalFormula.disjList`, `UnimodalFormula.vars`, `UnimodalFormula.unboxedVars`,
  `UnimodalFormula.subst`: derived connectives, variable sets, and substitution.
- `UnimodalFormula.DerivesCL`, `UnimodalFormula.IsTautology`, `UnimodalFormula.propEval`,
  `UnimodalFormula.IsConsistentCL`, `UnimodalFormula.IsMaximalConsistentCL`,
  `UnimodalFormula.exists_isMaximalConsistentCL_superset`,
  `UnimodalFormula.derivesCL_iff_propEval`: classical propositional calculus and completeness.
- `UnimodalFormula.DerivesK`, `UnimodalFormula.DerivesKRule`,
  `UnimodalFormula.derivesK_empty_iff_derivesKRule`, `UnimodalFormula.DerivesK4`,
  `UnimodalFormula.DerivesS4`, `UnimodalFormula.sound_K`, `UnimodalFormula.sound_K4`,
  `UnimodalFormula.sound_S4`: normal modal calculi and soundness.
- `UnimodalFormula.IsNormalLogic`, `UnimodalFormula.CanonicalWorld`,
  `UnimodalFormula.canonicalRel`, `UnimodalFormula.canonicalVal`,
  `UnimodalFormula.canonicalModel_existence`, `UnimodalFormula.satisfies_canonicalModel_iff`:
  canonical models.
- `UnimodalFormula.exists_fin_countermodel_of_not_derivesK`,
  `UnimodalFormula.exists_fin_trans_countermodel_of_not_derivesK4`,
  `UnimodalFormula.exists_fin_trans_refl_countermodel_of_not_derivesS4`,
  `UnimodalFormula.complete_K_finite`, `UnimodalFormula.complete_K4_finite_trans`,
  `UnimodalFormula.complete_S4_finite_trans_refl`, `UnimodalFormula.not_derivesK_axiom4`,
  `UnimodalFormula.not_derivesK4_axiomT`, `UnimodalFormula.not_derivesS4_bot`: finite Kripke
  completeness and separation witnesses.

## References

* Dick de Jongh & Frank Veltman (1990), Provability logics for relative interpretability,
  Mathematical Logic (PP '88), pp. 31–42 — classical source for ILM and Veltman completeness.
* Alessandro Berarducci (1990), The interpretability logic of Peano arithmetic, J. Symbolic
  Logic 55(3):1059–1089 — classical source for ILM / Berarducci completeness.
* Mojtaba Mojtahedi, Borja Sierra Miranda, *Provability Models*, arXiv:2510.06696 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace UnimodalFormula

/-! ### Derived connectives, variable sets, and simultaneous substitution -/

section Combinators
variable {P W : Type*}

/-- Propositional biconditional $\varphi \leftrightarrow \psi \coloneqq
(\varphi \to \psi) \land (\psi \to \varphi)$. -/
def iff (φ ψ : UnimodalFormula P) : UnimodalFormula P := (φ.imp ψ).and (ψ.imp φ)
lemma iff_def (φ ψ : UnimodalFormula P) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl
@[simp, grind =] lemma satisfies_iff_connective (R : W → W → Prop) (V : P → Set W) (w : W)
    (φ ψ : UnimodalFormula P) :
    satisfies R V w (φ.iff ψ) ↔ (satisfies R V w φ ↔ satisfies R V w ψ) := by
  rw [iff_def]; simp [iff_iff_implies_and_implies]

/-- Reflexive necessity $\boxdot \varphi \coloneqq \varphi \land \Box \varphi$. -/
def boxdot (φ : UnimodalFormula P) : UnimodalFormula P := φ.and φ.box
lemma boxdot_def (φ : UnimodalFormula P) : φ.boxdot = φ.and φ.box := rfl
@[simp, grind =] lemma satisfies_boxdot (R : W → W → Prop) (V : P → Set W) (w : W)
    (φ : UnimodalFormula P) :
    satisfies R V w φ.boxdot ↔ satisfies R V w φ ∧ ∀ u, R w u → satisfies R V u φ := by
  rw [boxdot_def]; simp

/-- Finite conjunction of a list of unimodal formulas, with empty conjunction `top`. -/
def conjList : List (UnimodalFormula P) → UnimodalFormula P
  | [] => top
  | φ :: l => φ.and (conjList l)
lemma conjList_def (l : List (UnimodalFormula P)) : conjList l = l.foldr and top := by
  induction l with | nil => rfl | cons φ l ih => simp [conjList, ih]
@[simp, grind =] lemma conjList_nil : conjList ([] : List (UnimodalFormula P)) = top := rfl
@[simp, grind =] lemma conjList_cons (φ : UnimodalFormula P) (l : List (UnimodalFormula P)) :
    conjList (φ :: l) = φ.and (conjList l) := rfl
@[simp, grind =] lemma satisfies_conjList (R : W → W → Prop) (V : P → Set W) (w : W)
    (l : List (UnimodalFormula P)) :
    satisfies R V w (conjList l) ↔ ∀ φ ∈ l, satisfies R V w φ := by
  induction l with | nil => simp | cons φ l ih => simp [ih]

/-- Finite disjunction of a list of unimodal formulas, with empty disjunction `bot`. -/
def disjList : List (UnimodalFormula P) → UnimodalFormula P
  | [] => bot
  | φ :: l => φ.or (disjList l)
lemma disjList_def (l : List (UnimodalFormula P)) : disjList l = l.foldr or bot := by
  induction l with | nil => rfl | cons φ l ih => simp [disjList, ih]
@[simp, grind =] lemma disjList_nil : disjList ([] : List (UnimodalFormula P)) = bot := rfl
@[simp, grind =] lemma disjList_cons (φ : UnimodalFormula P) (l : List (UnimodalFormula P)) :
    disjList (φ :: l) = φ.or (disjList l) := rfl
@[simp, grind =] lemma satisfies_disjList (R : W → W → Prop) (V : P → Set W) (w : W)
    (l : List (UnimodalFormula P)) :
    satisfies R V w (disjList l) ↔ ∃ φ ∈ l, satisfies R V w φ := by
  induction l with | nil => simp | cons φ l ih => simp [ih]

/-- Finite set of all propositional variables occurring in a unimodal formula. -/
def vars [DecidableEq P] : UnimodalFormula P → Finset P
  | var p => {p}
  | bot => ∅
  | imp φ ψ => vars φ ∪ vars ψ
  | box φ => vars φ
lemma vars_def [DecidableEq P] (φ : UnimodalFormula P) :
    vars φ = UnimodalFormula.casesOn φ (fun p ↦ {p}) ∅ (fun ψ χ ↦ vars ψ ∪ vars χ)
      (fun ψ ↦ vars ψ) := by cases φ <;> rfl
@[simp, grind =] lemma vars_var [DecidableEq P] (p : P) : vars (var p) = {p} := rfl
@[simp, grind =] lemma vars_bot [DecidableEq P] : vars (bot : UnimodalFormula P) = ∅ := rfl
@[simp, grind =] lemma vars_imp [DecidableEq P] (φ ψ : UnimodalFormula P) :
    vars (imp φ ψ) = vars φ ∪ vars ψ := rfl
@[simp, grind =] lemma vars_box [DecidableEq P] (φ : UnimodalFormula P) :
    vars (box φ) = vars φ := rfl
@[simp] lemma vars_neg [DecidableEq P] (φ : UnimodalFormula P) : vars φ.neg = vars φ := by
  rw [neg_def]; simp
@[simp] lemma vars_top [DecidableEq P] : vars (top : UnimodalFormula P) = ∅ := by
  rw [top_def]; simp
@[simp] lemma vars_or [DecidableEq P] (φ ψ : UnimodalFormula P) :
    vars (φ.or ψ) = vars φ ∪ vars ψ := by rw [or_def]; simp
@[simp] lemma vars_and [DecidableEq P] (φ ψ : UnimodalFormula P) :
    vars (φ.and ψ) = vars φ ∪ vars ψ := by rw [and_def]; simp
@[simp] lemma vars_diamond [DecidableEq P] (φ : UnimodalFormula P) :
    vars φ.diamond = vars φ := by rw [diamond_def]; simp
@[simp] lemma vars_iff [DecidableEq P] (φ ψ : UnimodalFormula P) :
    vars (φ.iff ψ) = vars φ ∪ vars ψ := by rw [iff_def]; simp [Finset.union_comm]
@[simp] lemma vars_boxdot [DecidableEq P] (φ : UnimodalFormula P) :
    vars φ.boxdot = vars φ := by rw [boxdot_def]; simp

/-- Finite set of propositional variables occurring outside the scope of any `box` modality. -/
def unboxedVars [DecidableEq P] : UnimodalFormula P → Finset P
  | var p => {p}
  | bot => ∅
  | imp φ ψ => unboxedVars φ ∪ unboxedVars ψ
  | box _ => ∅
lemma unboxedVars_def [DecidableEq P] (φ : UnimodalFormula P) :
    unboxedVars φ = UnimodalFormula.casesOn φ (fun p ↦ {p}) ∅
      (fun ψ χ ↦ unboxedVars ψ ∪ unboxedVars χ) (fun _ ↦ ∅) := by cases φ <;> rfl
@[simp, grind =] lemma unboxedVars_var [DecidableEq P] (p : P) :
    unboxedVars (var p) = {p} := rfl
@[simp, grind =] lemma unboxedVars_bot [DecidableEq P] :
    unboxedVars (bot : UnimodalFormula P) = ∅ := rfl
@[simp, grind =] lemma unboxedVars_imp [DecidableEq P] (φ ψ : UnimodalFormula P) :
    unboxedVars (imp φ ψ) = unboxedVars φ ∪ unboxedVars ψ := rfl
@[simp, grind =] lemma unboxedVars_box [DecidableEq P] (φ : UnimodalFormula P) :
    unboxedVars (box φ) = ∅ := rfl
@[simp] lemma unboxedVars_neg [DecidableEq P] (φ : UnimodalFormula P) :
    unboxedVars φ.neg = unboxedVars φ := by rw [neg_def]; simp
@[simp] lemma unboxedVars_top [DecidableEq P] :
    unboxedVars (top : UnimodalFormula P) = ∅ := by rw [top_def]; simp
@[simp] lemma unboxedVars_or [DecidableEq P] (φ ψ : UnimodalFormula P) :
    unboxedVars (φ.or ψ) = unboxedVars φ ∪ unboxedVars ψ := by rw [or_def]; simp
@[simp] lemma unboxedVars_and [DecidableEq P] (φ ψ : UnimodalFormula P) :
    unboxedVars (φ.and ψ) = unboxedVars φ ∪ unboxedVars ψ := by rw [and_def]; simp
@[simp] lemma unboxedVars_diamond [DecidableEq P] (φ : UnimodalFormula P) :
    unboxedVars φ.diamond = ∅ := by rw [diamond_def]; simp
@[simp] lemma unboxedVars_iff [DecidableEq P] (φ ψ : UnimodalFormula P) :
    unboxedVars (φ.iff ψ) = unboxedVars φ ∪ unboxedVars ψ := by
  rw [iff_def]; simp [Finset.union_comm]
@[simp] lemma unboxedVars_boxdot [DecidableEq P] (φ : UnimodalFormula P) :
    unboxedVars φ.boxdot = unboxedVars φ := by rw [boxdot_def]; simp
/-- Every unboxed variable of `φ` is a variable of `φ`. -/
theorem unboxedVars_subset_vars [DecidableEq P] (φ : UnimodalFormula P) :
    unboxedVars φ ⊆ vars φ := by
  induction φ with
  | var _ | bot | box _ => simp
  | imp _ _ h₁ h₂ => exact Finset.union_subset_union h₁ h₂

/-- Simultaneous uniform substitution of propositional variables by modal formulas. -/
def subst (σ : P → UnimodalFormula P) : UnimodalFormula P → UnimodalFormula P
  | var p => σ p
  | bot => bot
  | imp φ ψ => imp (subst σ φ) (subst σ ψ)
  | box φ => box (subst σ φ)
lemma subst_def (σ : P → UnimodalFormula P) (φ : UnimodalFormula P) :
    subst σ φ = UnimodalFormula.casesOn φ σ bot
      (fun ψ χ ↦ imp (subst σ ψ) (subst σ χ)) (fun ψ ↦ box (subst σ ψ)) := by cases φ <;> rfl
@[simp, grind =] lemma subst_var (σ : P → UnimodalFormula P) (p : P) :
    subst σ (var p) = σ p := rfl
@[simp, grind =] lemma subst_bot (σ : P → UnimodalFormula P) :
    subst σ (bot : UnimodalFormula P) = bot := rfl
@[simp, grind =] lemma subst_imp (σ : P → UnimodalFormula P) (φ ψ : UnimodalFormula P) :
    subst σ (imp φ ψ) = imp (subst σ φ) (subst σ ψ) := rfl
@[simp, grind =] lemma subst_box (σ : P → UnimodalFormula P) (φ : UnimodalFormula P) :
    subst σ (box φ) = box (subst σ φ) := rfl
@[simp] lemma subst_neg (σ : P → UnimodalFormula P) (φ : UnimodalFormula P) :
    subst σ φ.neg = (subst σ φ).neg := by rw [neg_def, neg_def]; rfl
@[simp] lemma subst_top (σ : P → UnimodalFormula P) :
    subst σ (top : UnimodalFormula P) = top := by rw [top_def]; simp
@[simp] lemma subst_or (σ : P → UnimodalFormula P) (φ ψ : UnimodalFormula P) :
    subst σ (φ.or ψ) = (subst σ φ).or (subst σ ψ) := by rw [or_def, or_def]; simp
@[simp] lemma subst_and (σ : P → UnimodalFormula P) (φ ψ : UnimodalFormula P) :
    subst σ (φ.and ψ) = (subst σ φ).and (subst σ ψ) := by rw [and_def, and_def]; simp
@[simp] lemma subst_diamond (σ : P → UnimodalFormula P) (φ : UnimodalFormula P) :
    subst σ φ.diamond = (subst σ φ).diamond := by rw [diamond_def, diamond_def]; simp
@[simp] lemma subst_iff (σ : P → UnimodalFormula P) (φ ψ : UnimodalFormula P) :
    subst σ (φ.iff ψ) = (subst σ φ).iff (subst σ ψ) := by rw [iff_def, iff_def]; simp
@[simp] lemma subst_boxdot (σ : P → UnimodalFormula P) (φ : UnimodalFormula P) :
    subst σ φ.boxdot = (subst σ φ).boxdot := by rw [boxdot_def, boxdot_def]; simp
@[simp] lemma subst_boxIter (σ : P → UnimodalFormula P) (n : ℕ) (φ : UnimodalFormula P) :
    subst σ (boxIter n φ) = boxIter n (subst σ φ) := by
  induction n with | zero => rfl | succ n ih => simp [ih]
/-- Substituting every atom by itself is the identity on formulas. -/
@[simp] theorem subst_var_id (φ : UnimodalFormula P) : subst var φ = φ := by
  induction φ <;> simp [*]
/-- Composition law for simultaneous substitution. -/
theorem subst_comp (τ σ : P → UnimodalFormula P) (φ : UnimodalFormula P) :
    subst τ (subst σ φ) = subst (fun p ↦ subst τ (σ p)) φ := by induction φ <;> simp [*]
/-- Kripke satisfaction of a substituted formula equals satisfaction under the induced
truth-set valuation. -/
theorem satisfies_subst (R : W → W → Prop) (V : P → Set W) (σ : P → UnimodalFormula P)
    (w : W) (φ : UnimodalFormula P) :
    satisfies R V w (subst σ φ) ↔ satisfies R (fun p ↦ truthSet R V (σ p)) w φ := by
  induction φ generalizing w with
  | var _ | bot => simp
  | imp _ _ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | box _ ih => simp [ih]

end Combinators

/-! ### Classical propositional Hilbert calculus, Boolean semantics, and Lindenbaum's lemma -/

section ClassicalPropositional
variable {P : Type*}

/-- Classical propositional Hilbert derivability over unimodal formulas from assumptions `Γ`,
with Łukasiewicz axioms `K`, `S`, double negation elimination `DNE`, and modus ponens `mp`. -/
inductive DerivesCL (Γ : Set (UnimodalFormula P)) : UnimodalFormula P → Prop
  | hyp {φ : UnimodalFormula P} (h : φ ∈ Γ) : DerivesCL Γ φ
  | axK (φ ψ : UnimodalFormula P) : DerivesCL Γ (φ.imp (ψ.imp φ))
  | axS (φ ψ χ : UnimodalFormula P) :
      DerivesCL Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | axDNE (φ : UnimodalFormula P) : DerivesCL Γ (φ.neg.neg.imp φ)
  | mp {φ ψ : UnimodalFormula P} :
      DerivesCL Γ (φ.imp ψ) → DerivesCL Γ φ → DerivesCL Γ ψ

/-- A unimodal formula is a classical propositional tautology if derivable in `DerivesCL ∅`. -/
def IsTautology (φ : UnimodalFormula P) : Prop := DerivesCL ∅ φ
lemma isTautology_def (φ : UnimodalFormula P) : IsTautology φ = DerivesCL ∅ φ := rfl
@[simp] lemma isTautology_iff {φ : UnimodalFormula P} : IsTautology φ ↔ DerivesCL ∅ φ := Iff.rfl

/-- Propositional Boolean evaluation of unimodal formulas, treating propositional atoms via
`vVar` and every boxed subformula `box φ` as an independent Boolean atom via `vBox`. -/
def propEval (vVar : P → Bool) (vBox : UnimodalFormula P → Bool) :
    UnimodalFormula P → Bool
  | var p => vVar p
  | bot => false
  | imp φ ψ => !propEval vVar vBox φ || propEval vVar vBox ψ
  | box φ => vBox φ
lemma propEval_def (vVar : P → Bool) (vBox : UnimodalFormula P → Bool)
    (φ : UnimodalFormula P) :
    propEval vVar vBox φ = UnimodalFormula.casesOn φ vVar false
      (fun ψ χ ↦ !propEval vVar vBox ψ || propEval vVar vBox χ) vBox := by cases φ <;> rfl
@[simp, grind =] lemma propEval_var (vVar : P → Bool) (vBox : UnimodalFormula P → Bool)
    (p : P) : propEval vVar vBox (var p) = vVar p := rfl
@[simp, grind =] lemma propEval_bot (vVar : P → Bool) (vBox : UnimodalFormula P → Bool) :
    propEval vVar vBox (bot : UnimodalFormula P) = false := rfl
@[simp, grind =] lemma propEval_imp (vVar : P → Bool) (vBox : UnimodalFormula P → Bool)
    (φ ψ : UnimodalFormula P) :
    propEval vVar vBox (imp φ ψ) = (!propEval vVar vBox φ || propEval vVar vBox ψ) := rfl
@[simp, grind =] lemma propEval_box (vVar : P → Bool) (vBox : UnimodalFormula P → Bool)
    (φ : UnimodalFormula P) : propEval vVar vBox (box φ) = vBox φ := rfl
@[simp, grind =] lemma propEval_neg (vVar : P → Bool) (vBox : UnimodalFormula P → Bool)
    (φ : UnimodalFormula P) : propEval vVar vBox φ.neg = !propEval vVar vBox φ := by
  rw [neg_def]; simp
@[simp, grind =] lemma propEval_top (vVar : P → Bool) (vBox : UnimodalFormula P → Bool) :
    propEval vVar vBox (top : UnimodalFormula P) = true := by rw [top_def]; simp
@[simp, grind =] lemma propEval_or (vVar : P → Bool) (vBox : UnimodalFormula P → Bool)
    (φ ψ : UnimodalFormula P) :
    propEval vVar vBox (φ.or ψ) = (propEval vVar vBox φ || propEval vVar vBox ψ) := by
  rw [or_def]; simp
@[simp, grind =] lemma propEval_and (vVar : P → Bool) (vBox : UnimodalFormula P → Bool)
    (φ ψ : UnimodalFormula P) :
    propEval vVar vBox (φ.and ψ) = (propEval vVar vBox φ && propEval vVar vBox ψ) := by
  rw [and_def]; simp only [propEval_neg, propEval_imp]
  cases propEval vVar vBox φ <;> cases propEval vVar vBox ψ <;> rfl
@[simp, grind =] lemma propEval_iff (vVar : P → Bool) (vBox : UnimodalFormula P → Bool)
    (φ ψ : UnimodalFormula P) :
    propEval vVar vBox (φ.iff ψ) = (propEval vVar vBox φ == propEval vVar vBox ψ) := by
  rw [iff_def]; simp only [propEval_and, propEval_imp]
  cases propEval vVar vBox φ <;> cases propEval vVar vBox ψ <;> rfl
@[simp, grind =] lemma propEval_conjList (vVar : P → Bool)
    (vBox : UnimodalFormula P → Bool) (l : List (UnimodalFormula P)) :
    propEval vVar vBox (conjList l) = l.all (propEval vVar vBox) := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]
@[simp, grind =] lemma propEval_disjList (vVar : P → Bool)
    (vBox : UnimodalFormula P → Bool) (l : List (UnimodalFormula P)) :
    propEval vVar vBox (disjList l) = l.any (propEval vVar vBox) := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Monotonicity of classical propositional derivability in the assumption set. -/
theorem DerivesCL.mono {Γ Δ : Set (UnimodalFormula P)} (hsub : Γ ⊆ Δ)
    {φ : UnimodalFormula P} (h : DerivesCL Γ φ) : DerivesCL Δ φ := by
  induction h with
  | hyp hφ => exact .hyp (hsub hφ)
  | axK φ ψ => exact .axK φ ψ
  | axS φ ψ χ => exact .axS φ ψ χ
  | axDNE φ => exact .axDNE φ
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Reflexivity of implication $\varphi \to \varphi$ in `DerivesCL`. -/
theorem DerivesCL.imp_refl (Γ : Set (UnimodalFormula P)) (φ : UnimodalFormula P) :
    DerivesCL Γ (φ.imp φ) :=
  .mp (.mp (.axS φ (φ.imp φ) φ) (.axK φ (φ.imp φ))) (.axK φ φ)

/-- Deduction theorem for `DerivesCL`: if `insert φ Γ ⊢ ψ`, then `Γ ⊢ φ → ψ`. -/
theorem DerivesCL.deduction {Γ : Set (UnimodalFormula P)} {φ ψ : UnimodalFormula P}
    (h : DerivesCL (insert φ Γ) ψ) : DerivesCL Γ (φ.imp ψ) := by
  induction h with
  | hyp hmem =>
    rcases hmem with rfl | hΓ
    · exact .imp_refl Γ _
    · exact .mp (.axK _ φ) (.hyp hΓ)
  | axK α β => exact .mp (.axK _ φ) (.axK α β)
  | axS α β γ => exact .mp (.axK _ φ) (.axS α β γ)
  | axDNE α => exact .mp (.axK _ φ) (.axDNE α)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.axS φ _ _) ih₁) ih₂

/-- Bidirectional deduction theorem for `DerivesCL`. -/
theorem derivesCL_imp_iff {Γ : Set (UnimodalFormula P)} {φ ψ : UnimodalFormula P} :
    DerivesCL Γ (φ.imp ψ) ↔ DerivesCL (insert φ Γ) ψ :=
  ⟨fun h ↦ .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ)),
    DerivesCL.deduction⟩

/-- Ex falso quodlibet $\bot \to \varphi$ in `DerivesCL`. -/
theorem DerivesCL.efq (Γ : Set (UnimodalFormula P)) (φ : UnimodalFormula P) :
    DerivesCL Γ (bot.imp φ) :=
  derivesCL_imp_iff.mpr (.mp (.axDNE φ) (.mp (.axK bot φ.neg) (.hyp (Set.mem_insert _ _))))
/-- Falsum elimination in `DerivesCL`. -/
theorem DerivesCL.bot_elim {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (h : DerivesCL Γ bot) : DerivesCL Γ φ := .mp (.efq Γ φ) h
/-- Proof by contradiction (reductio ad absurdum) in `DerivesCL`. -/
theorem DerivesCL.by_contradiction {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (h : DerivesCL (insert φ.neg Γ) bot) : DerivesCL Γ φ :=
  .mp (.axDNE φ) (derivesCL_imp_iff.mpr h)

/-- Uniform substitution preserves classical propositional derivability. -/
theorem DerivesCL.subst {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (σ : P → UnimodalFormula P) (h : DerivesCL Γ φ) :
    DerivesCL (UnimodalFormula.subst σ '' Γ) (UnimodalFormula.subst σ φ) := by
  induction h with
  | hyp hφ => exact .hyp ⟨_, hφ, rfl⟩
  | axK _ _ => exact .axK _ _
  | axS _ _ _ => exact .axS _ _ _
  | axDNE α => simpa only [subst_imp, subst_neg] using .axDNE (UnimodalFormula.subst σ α)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Uniform substitution preserves classical propositional tautologies. -/
theorem IsTautology.subst {φ : UnimodalFormula P} (σ : P → UnimodalFormula P)
    (h : IsTautology φ) : IsTautology (UnimodalFormula.subst σ φ) := by
  simpa using DerivesCL.subst σ h

private lemma finset_compact_mp {D : Set (UnimodalFormula P) → UnimodalFormula P → Prop}
    (hmono : ∀ {Γ Δ : Set (UnimodalFormula P)}, Γ ⊆ Δ → ∀ {φ : UnimodalFormula P}, D Γ φ → D Δ φ)
    (hmp : ∀ {Γ : Set (UnimodalFormula P)} {φ ψ : UnimodalFormula P},
      D Γ (φ.imp ψ) → D Γ φ → D Γ ψ)
    {Γ : Set (UnimodalFormula P)} {φ ψ : UnimodalFormula P}
    (h₁ : ∃ s : Finset (UnimodalFormula P), (s : Set _) ⊆ Γ ∧ D s (φ.imp ψ))
    (h₂ : ∃ s : Finset (UnimodalFormula P), (s : Set _) ⊆ Γ ∧ D s φ) :
    ∃ s : Finset (UnimodalFormula P), (s : Set _) ⊆ Γ ∧ D s ψ := by
  classical
  rcases h₁ with ⟨s₁, hs₁, hd₁⟩; rcases h₂ with ⟨s₂, hs₂, hd₂⟩
  exact ⟨s₁ ∪ s₂, by simpa using Set.union_subset hs₁ hs₂,
    hmp (hmono (fun _ hx ↦ Finset.mem_coe.mpr (Finset.mem_union_left s₂ hx)) hd₁)
      (hmono (fun _ hx ↦ Finset.mem_coe.mpr (Finset.mem_union_right s₁ hx)) hd₂)⟩

/-- Compactness of `DerivesCL`: every derivation uses only finitely many premises. -/
theorem derivesCL_iff_exists_finset {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} :
    DerivesCL Γ φ ↔
      ∃ s : Finset (UnimodalFormula P),
        (s : Set (UnimodalFormula P)) ⊆ Γ ∧ DerivesCL (s : Set (UnimodalFormula P)) φ :=
  ⟨fun h ↦ by
    induction h with
    | @hyp α hα => exact ⟨{α}, by simp [hα], .hyp (by simp)⟩
    | axK α β => exact ⟨∅, by simp, .axK α β⟩
    | axS α β γ => exact ⟨∅, by simp, .axS α β γ⟩
    | axDNE α => exact ⟨∅, by simp, .axDNE α⟩
    | mp _ _ ih₁ ih₂ => exact finset_compact_mp DerivesCL.mono DerivesCL.mp ih₁ ih₂,
   fun ⟨_, hs, hd⟩ ↦ hd.mono hs⟩

/-- Classical propositional consistency of a set of unimodal formulas. -/
def IsConsistentCL (Γ : Set (UnimodalFormula P)) : Prop := ¬ DerivesCL Γ bot
lemma isConsistentCL_def (Γ : Set (UnimodalFormula P)) :
    IsConsistentCL Γ = ¬ DerivesCL Γ bot := rfl
@[simp] lemma isConsistentCL_iff {Γ : Set (UnimodalFormula P)} :
    IsConsistentCL Γ ↔ ¬ DerivesCL Γ bot := Iff.rfl

/-- Maximal classical propositional consistency: a consistent set containing every formula or
its negation. -/
def IsMaximalConsistentCL (Γ : Set (UnimodalFormula P)) : Prop :=
  IsConsistentCL Γ ∧ ∀ φ : UnimodalFormula P, φ ∈ Γ ∨ φ.neg ∈ Γ
lemma isMaximalConsistentCL_def (Γ : Set (UnimodalFormula P)) :
    IsMaximalConsistentCL Γ =
      (IsConsistentCL Γ ∧ ∀ φ : UnimodalFormula P, φ ∈ Γ ∨ φ.neg ∈ Γ) := rfl
@[simp] lemma isMaximalConsistentCL_iff {Γ : Set (UnimodalFormula P)} :
    IsMaximalConsistentCL Γ ↔
      IsConsistentCL Γ ∧ ∀ φ : UnimodalFormula P, φ ∈ Γ ∨ φ.neg ∈ Γ := Iff.rfl

private lemma finset_subset_mem_of_chain {α : Type*}
    {C : Set (Set α)} (hC : IsChain (· ⊆ ·) C) (hne : C.Nonempty)
    (s : Finset α) (hs : (s : Set α) ⊆ ⋃₀ C) : ∃ Δ ∈ C, (s : Set α) ⊆ Δ := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨Δ, hΔ⟩ := hne; exact ⟨Δ, hΔ, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨Δ₁, hΔ₁C, haΔ₁⟩ :=
      Set.mem_sUnion.mp (hs (Finset.mem_coe.mpr (Finset.mem_insert_self a s)))
    obtain ⟨Δ₂, hΔ₂C, hsΔ₂⟩ :=
      ih fun x hx ↦ hs (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    rcases hC.total hΔ₁C hΔ₂C with h12 | h21
    · refine ⟨Δ₂, hΔ₂C, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxs
      · exact h12 haΔ₁
      · exact hsΔ₂ hxs
    · refine ⟨Δ₁, hΔ₁C, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxs
      · exact haΔ₁
      · exact h21 (hsΔ₂ hxs)

/-- Lindenbaum's lemma: every classically consistent set of unimodal formulas extends to a
maximally consistent set. -/
theorem exists_isMaximalConsistentCL_superset {Γ : Set (UnimodalFormula P)}
    (hΓ : IsConsistentCL Γ) :
    ∃ w : Set (UnimodalFormula P), Γ ⊆ w ∧ IsMaximalConsistentCL w := by
  let S : Set (Set (UnimodalFormula P)) := {Δ | Γ ⊆ Δ ∧ IsConsistentCL Δ}
  have hchain : ∀ C ⊆ S, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ S, ∀ Δ ∈ C, Δ ⊆ ub := by
    intro C hCS hC hne
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun Δ hΔ ↦ Set.subset_sUnion_of_mem hΔ⟩
    · obtain ⟨Δ, hΔ⟩ := hne; exact (hCS hΔ).1.trans (Set.subset_sUnion_of_mem hΔ)
    · intro hbot
      obtain ⟨s, hs, hd⟩ := derivesCL_iff_exists_finset.mp hbot
      obtain ⟨Δ, hΔC, hsΔ⟩ := finset_subset_mem_of_chain hC hne s hs
      exact (hCS hΔC).2 (hd.mono hsΔ)
  obtain ⟨w, hΓw, hmax⟩ := zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, hΓ⟩
  have hwCons : IsConsistentCL w := hmax.prop.2
  refine ⟨w, hΓw, hwCons, fun φ ↦ ?_⟩
  by_cases hcons : IsConsistentCL (insert φ w)
  · left
    have hmem : insert φ w ∈ S := ⟨hΓw.trans (Set.subset_insert φ w), hcons⟩
    exact (hmax.eq_of_subset hmem (Set.subset_insert φ w)).symm ▸ Set.mem_insert φ w
  · right
    have hneg : DerivesCL w φ.neg := derivesCL_imp_iff.mpr (Classical.not_not.mp hcons)
    have hconsNeg : IsConsistentCL (insert φ.neg w) :=
      fun hbot ↦ hwCons (.mp (derivesCL_imp_iff.mpr hbot) hneg)
    have hmem : insert φ.neg w ∈ S := ⟨hΓw.trans (Set.subset_insert φ.neg w), hconsNeg⟩
    exact (hmax.eq_of_subset hmem (Set.subset_insert φ.neg w)).symm ▸ Set.mem_insert φ.neg w

/-- Falsum never belongs to a maximally consistent set. -/
theorem IsMaximalConsistentCL.bot_not_mem {w : Set (UnimodalFormula P)}
    (hw : IsMaximalConsistentCL w) : bot ∉ w := fun hbot ↦ hw.1 (.hyp hbot)
/-- A maximally consistent set is deductively closed under `DerivesCL`. -/
theorem IsMaximalConsistentCL.mem_of_derivesCL {w : Set (UnimodalFormula P)}
    (hw : IsMaximalConsistentCL w) {φ : UnimodalFormula P} (h : DerivesCL w φ) : φ ∈ w :=
  (hw.2 φ).elim id fun hneg ↦ (hw.1 (.mp (.hyp hneg) h)).elim
/-- Membership in a maximally consistent set coincides with `DerivesCL`-derivability. -/
theorem IsMaximalConsistentCL.mem_iff_derivesCL {w : Set (UnimodalFormula P)}
    (hw : IsMaximalConsistentCL w) {φ : UnimodalFormula P} : φ ∈ w ↔ DerivesCL w φ :=
  ⟨DerivesCL.hyp, hw.mem_of_derivesCL⟩
/-- Negation membership in a maximally consistent set. -/
theorem IsMaximalConsistentCL.neg_mem_iff {w : Set (UnimodalFormula P)}
    (hw : IsMaximalConsistentCL w) {φ : UnimodalFormula P} : φ.neg ∈ w ↔ φ ∉ w :=
  ⟨fun hneg hφ ↦ hw.1 (.mp (.hyp hneg) (.hyp hφ)), fun hnot ↦ (hw.2 φ).elim (hnot · |>.elim) id⟩
/-- Implication membership in a maximally consistent set. -/
theorem IsMaximalConsistentCL.imp_mem_iff {w : Set (UnimodalFormula P)}
    (hw : IsMaximalConsistentCL w) {φ ψ : UnimodalFormula P} :
    φ.imp ψ ∈ w ↔ (φ ∈ w → ψ ∈ w) := by
  refine ⟨fun himp hφ ↦ hw.mem_of_derivesCL (.mp (.hyp himp) (.hyp hφ)), fun h ↦ ?_⟩
  by_cases hφ : φ ∈ w
  · exact hw.mem_of_derivesCL (.mp (.axK ψ φ) (.hyp (h hφ)))
  · refine hw.mem_of_derivesCL (derivesCL_imp_iff.mpr (.bot_elim ?_))
    exact .mp (.hyp (Set.mem_insert_of_mem φ (hw.neg_mem_iff.mpr hφ))) (.hyp (Set.mem_insert φ w))

/-- Characterization of maximal consistent sets as inclusion-maximal consistent sets. -/
theorem isMaximalConsistentCL_iff_maximal {w : Set (UnimodalFormula P)} :
    IsMaximalConsistentCL w ↔
      IsConsistentCL w ∧ ∀ Δ : Set (UnimodalFormula P), w ⊆ Δ → IsConsistentCL Δ → Δ = w := by
  refine ⟨fun hw ↦ ⟨hw.1, fun Δ hwΔ hΔ ↦ Set.Subset.antisymm (fun φ hφΔ ↦
      (hw.2 φ).elim id fun hneg ↦ (hΔ (.mp (.hyp (hwΔ hneg)) (.hyp hφΔ))).elim) hwΔ⟩,
    fun ⟨hw, hmax⟩ ↦ ⟨hw, fun φ ↦ ?_⟩⟩
  by_cases hcons : IsConsistentCL (insert φ w)
  · left; exact (hmax (insert φ w) (Set.subset_insert φ w) hcons) ▸ Set.mem_insert φ w
  · right
    have hneg : DerivesCL w φ.neg := derivesCL_imp_iff.mpr (Classical.not_not.mp hcons)
    have hconsNeg : IsConsistentCL (insert φ.neg w) :=
      fun hbot ↦ hw (.mp (derivesCL_imp_iff.mpr hbot) hneg)
    exact (hmax (insert φ.neg w) (Set.subset_insert φ.neg w) hconsNeg) ▸
      Set.mem_insert φ.neg w

/-- Propositional Boolean soundness of `DerivesCL`. -/
theorem DerivesCL.propEval_eq_true {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (h : DerivesCL Γ φ) (vVar : P → Bool) (vBox : UnimodalFormula P → Bool)
    (hΓ : ∀ ψ ∈ Γ, propEval vVar vBox ψ = true) : propEval vVar vBox φ = true := by
  induction h with
  | hyp hφ => exact hΓ _ hφ
  | axK α β =>
    simp only [propEval_imp]; cases propEval vVar vBox α <;> cases propEval vVar vBox β <;> rfl
  | axS α β γ =>
    simp only [propEval_imp]
    cases propEval vVar vBox α <;> cases propEval vVar vBox β <;>
      cases propEval vVar vBox γ <;> rfl
  | axDNE α => simp only [propEval_imp, propEval_neg]; cases propEval vVar vBox α <;> rfl
  | mp _ _ ih₁ ih₂ => simp only [propEval_imp] at ih₁; rw [ih₂] at ih₁; simpa using ih₁

/-- Propositional soundness and completeness of `DerivesCL` with respect to Boolean valuations
treating boxed formulas as independent atoms. -/
theorem derivesCL_iff_propEval {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} :
    DerivesCL Γ φ ↔
      ∀ (vVar : P → Bool) (vBox : UnimodalFormula P → Bool),
        (∀ ψ ∈ Γ, propEval vVar vBox ψ = true) → propEval vVar vBox φ = true := by
  refine ⟨fun h vVar vBox hΓ ↦ h.propEval_eq_true vVar vBox hΓ, fun hsem ↦ ?_⟩
  by_contra hnot
  obtain ⟨w, hwsub, hw⟩ := exists_isMaximalConsistentCL_superset
    (fun hbot ↦ hnot (.by_contradiction hbot))
  classical
  let vVar : P → Bool := fun p ↦ decide (var p ∈ w)
  let vBox : UnimodalFormula P → Bool := fun ψ ↦ decide (box ψ ∈ w)
  have htruth : ∀ χ : UnimodalFormula P, propEval vVar vBox χ = true ↔ χ ∈ w := by
    intro χ
    induction χ with
    | var p => simp [vVar]
    | bot => simp [hw.bot_not_mem]
    | imp α β ihα ihβ =>
      rw [propEval_imp, hw.imp_mem_iff, ← ihα, ← ihβ]
      cases propEval vVar vBox α <;> cases propEval vVar vBox β <;> simp
    | box α => simp [vBox]
  have hΓ : ∀ ψ ∈ Γ, propEval vVar vBox ψ = true :=
    fun ψ hψ ↦ (htruth ψ).mpr (hwsub (Set.mem_insert_of_mem φ.neg hψ))
  exact hw.neg_mem_iff.mp (hwsub (Set.mem_insert φ.neg Γ)) ((htruth φ).mp (hsem vVar vBox hΓ))

/-- A unimodal formula is a classical propositional tautology iff it evaluates to `true` under
every propositional Boolean valuation treating boxed formulas as independent atoms. -/
theorem isTautology_iff_forall_propEval {φ : UnimodalFormula P} :
    IsTautology φ ↔ ∀ (vVar : P → Bool) (vBox : UnimodalFormula P → Bool),
      propEval vVar vBox φ = true := by simp [derivesCL_iff_propEval]

/-- Verum `top` belongs to every maximally consistent set. -/
theorem IsMaximalConsistentCL.top_mem {w : Set (UnimodalFormula P)}
    (hw : IsMaximalConsistentCL w) : top ∈ w :=
  hw.mem_of_derivesCL (derivesCL_iff_propEval.mpr fun _ _ _ ↦ by simp)
/-- Conjunction membership in a maximally consistent set. -/
theorem IsMaximalConsistentCL.and_mem_iff {w : Set (UnimodalFormula P)}
    (hw : IsMaximalConsistentCL w) {φ ψ : UnimodalFormula P} :
    φ.and ψ ∈ w ↔ φ ∈ w ∧ ψ ∈ w := by
  rw [and_def, hw.neg_mem_iff, hw.imp_mem_iff, hw.neg_mem_iff]; tauto
/-- Disjunction membership in a maximally consistent set. -/
theorem IsMaximalConsistentCL.or_mem_iff {w : Set (UnimodalFormula P)}
    (hw : IsMaximalConsistentCL w) {φ ψ : UnimodalFormula P} :
    φ.or ψ ∈ w ↔ φ ∈ w ∨ ψ ∈ w := by rw [or_def, hw.imp_mem_iff, hw.neg_mem_iff]; tauto
/-- Biconditional membership in a maximally consistent set. -/
theorem IsMaximalConsistentCL.iff_mem_iff {w : Set (UnimodalFormula P)}
    (hw : IsMaximalConsistentCL w) {φ ψ : UnimodalFormula P} :
    φ.iff ψ ∈ w ↔ (φ ∈ w ↔ ψ ∈ w) := by
  rw [iff_def, hw.and_mem_iff, hw.imp_mem_iff, hw.imp_mem_iff]; tauto
/-- List-conjunction membership in a maximally consistent set. -/
theorem IsMaximalConsistentCL.conjList_mem_iff {w : Set (UnimodalFormula P)}
    (hw : IsMaximalConsistentCL w) {l : List (UnimodalFormula P)} :
    conjList l ∈ w ↔ ∀ φ ∈ l, φ ∈ w := by
  induction l with | nil => simp [hw.top_mem] | cons _ _ ih => simp [hw.and_mem_iff, ih]

section DerivedCL
variable {Γ : Set (UnimodalFormula P)} {φ ψ χ : UnimodalFormula P}

/-- Transitivity of implication in `DerivesCL`. -/
theorem DerivesCL.imp_trans (h₁ : DerivesCL Γ (φ.imp ψ)) (h₂ : DerivesCL Γ (ψ.imp χ)) :
    DerivesCL Γ (φ.imp χ) := by
  rw [derivesCL_iff_propEval] at h₁ h₂ ⊢; intro v b hΓ
  have e₁ := h₁ v b hΓ; have e₂ := h₂ v b hΓ; simp only [propEval_imp] at e₁ e₂ ⊢
  cases hφ : propEval v b φ <;> cases hψ : propEval v b ψ <;>
    cases hχ : propEval v b χ <;> simp_all
/-- Modus tollens in `DerivesCL`. -/
theorem DerivesCL.modus_tollens (h₁ : DerivesCL Γ (φ.imp ψ)) (h₂ : DerivesCL Γ ψ.neg) :
    DerivesCL Γ φ.neg := by
  rw [derivesCL_iff_propEval] at h₁ h₂ ⊢; intro v b hΓ
  have e₁ := h₁ v b hΓ; have e₂ := h₂ v b hΓ; simp only [propEval_imp, propEval_neg] at e₁ e₂ ⊢
  cases hφ : propEval v b φ <;> cases hψ : propEval v b ψ <;> simp_all
/-- Contraposition in `DerivesCL`. -/
theorem DerivesCL.contrapose (h : DerivesCL Γ (φ.imp ψ)) : DerivesCL Γ (ψ.neg.imp φ.neg) := by
  rw [derivesCL_iff_propEval] at h ⊢; intro v b hΓ
  have e := h v b hΓ; simp only [propEval_imp, propEval_neg] at e ⊢
  cases hφ : propEval v b φ <;> cases hψ : propEval v b ψ <;> simp_all
/-- Conjunction introduction in `DerivesCL`. -/
theorem DerivesCL.and_intro (h₁ : DerivesCL Γ φ) (h₂ : DerivesCL Γ ψ) :
    DerivesCL Γ (φ.and ψ) := by
  rw [derivesCL_iff_propEval] at h₁ h₂ ⊢; intro v b hΓ; simp [h₁ v b hΓ, h₂ v b hΓ]
/-- Left conjunction elimination in `DerivesCL`. -/
theorem DerivesCL.and_left (h : DerivesCL Γ (φ.and ψ)) : DerivesCL Γ φ := by
  rw [derivesCL_iff_propEval] at h ⊢; intro v b hΓ
  have e := h v b hΓ; rw [propEval_and] at e; exact ((Bool.and_eq_true _ _).mp e).1
/-- Right conjunction elimination in `DerivesCL`. -/
theorem DerivesCL.and_right (h : DerivesCL Γ (φ.and ψ)) : DerivesCL Γ ψ := by
  rw [derivesCL_iff_propEval] at h ⊢; intro v b hΓ
  have e := h v b hΓ; rw [propEval_and] at e; exact ((Bool.and_eq_true _ _).mp e).2
/-- Left disjunction introduction in `DerivesCL`. -/
theorem DerivesCL.or_inl (h : DerivesCL Γ φ) : DerivesCL Γ (φ.or ψ) := by
  rw [derivesCL_iff_propEval] at h ⊢; intro v b hΓ; simp [h v b hΓ]
/-- Right disjunction introduction in `DerivesCL`. -/
theorem DerivesCL.or_inr (h : DerivesCL Γ ψ) : DerivesCL Γ (φ.or ψ) := by
  rw [derivesCL_iff_propEval] at h ⊢; intro v b hΓ; simp [h v b hΓ]
/-- Disjunction elimination in `DerivesCL`. -/
theorem DerivesCL.or_elim (h : DerivesCL Γ (φ.or ψ)) (h₁ : DerivesCL Γ (φ.imp χ))
    (h₂ : DerivesCL Γ (ψ.imp χ)) : DerivesCL Γ χ := by
  rw [derivesCL_iff_propEval] at h h₁ h₂ ⊢; intro v b hΓ
  have e := h v b hΓ; have e₁ := h₁ v b hΓ; have e₂ := h₂ v b hΓ
  simp only [propEval_or, propEval_imp] at e e₁ e₂
  cases hφ : propEval v b φ <;> cases hψ : propEval v b ψ <;>
    cases hχ : propEval v b χ <;> simp_all
/-- Biconditional introduction in `DerivesCL`. -/
theorem DerivesCL.iff_intro (h₁ : DerivesCL Γ (φ.imp ψ)) (h₂ : DerivesCL Γ (ψ.imp φ)) :
    DerivesCL Γ (φ.iff ψ) := h₁.and_intro h₂
/-- Forward direction of biconditional in `DerivesCL`. -/
theorem DerivesCL.iff_mp (h : DerivesCL Γ (φ.iff ψ)) : DerivesCL Γ (φ.imp ψ) := h.and_left
/-- Backward direction of biconditional in `DerivesCL`. -/
theorem DerivesCL.iff_mpr (h : DerivesCL Γ (φ.iff ψ)) : DerivesCL Γ (ψ.imp φ) := h.and_right
/-- Symmetry of biconditional in `DerivesCL`. -/
theorem DerivesCL.iff_symm (h : DerivesCL Γ (φ.iff ψ)) : DerivesCL Γ (ψ.iff φ) :=
  h.iff_mpr.iff_intro h.iff_mp
/-- Transitivity of biconditional in `DerivesCL`. -/
theorem DerivesCL.iff_trans (h₁ : DerivesCL Γ (φ.iff ψ)) (h₂ : DerivesCL Γ (ψ.iff χ)) :
    DerivesCL Γ (φ.iff χ) :=
  (h₁.iff_mp.imp_trans h₂.iff_mp).iff_intro (h₂.iff_mpr.imp_trans h₁.iff_mpr)

/-- List-conjunction introduction in `DerivesCL`. -/
theorem DerivesCL.conjList_intro {l : List (UnimodalFormula P)}
    (h : ∀ α ∈ l, DerivesCL Γ α) : DerivesCL Γ (conjList l) := by
  induction l with
  | nil => exact derivesCL_iff_propEval.mpr fun _ _ _ ↦ by simp
  | cons α l ih => exact (h α (by simp)).and_intro (ih fun β hβ ↦ h β (by simp [hβ]))

/-- Projecting a member from a derived list conjunction in `DerivesCL`. -/
theorem DerivesCL.conjList_mem {l : List (UnimodalFormula P)} (h : DerivesCL Γ (conjList l))
    (hφ : φ ∈ l) : DerivesCL Γ φ := by
  induction l with
  | nil => cases hφ
  | cons ψ l ih =>
    rcases List.mem_cons.mp hφ with rfl | hmem
    · exact h.and_left
    · exact ih h.and_right hmem

/-- Deduction equivalence for finite list conjunctions in `DerivesCL`. -/
theorem derivesCL_conjList_imp_iff {l : List (UnimodalFormula P)} :
    DerivesCL Γ ((conjList l).imp φ) ↔ DerivesCL (Γ ∪ {ψ | ψ ∈ l}) φ := by
  simp only [derivesCL_iff_propEval, propEval_imp, propEval_conjList, Bool.or_eq_true,
    Bool.not_eq_true']
  refine ⟨fun h v b hall ↦ ?_, fun h v b hΓ ↦ ?_⟩
  · have hl : ∀ ψ ∈ l, propEval v b ψ = true := fun ψ hψ ↦ hall ψ (Or.inr hψ)
    rcases h v b (fun ψ hψ ↦ hall ψ (Or.inl hψ)) with hfalse | htrue
    · exact (Bool.false_ne_true (hfalse.symm.trans (List.all_eq_true.mpr hl))).elim
    · exact htrue
  · by_cases hl : l.all (propEval v b) = true
    · exact Or.inr (h v b fun ψ hψ ↦ hψ.elim (hΓ ψ) (List.all_eq_true.mp hl ψ))
    · exact Or.inl (Bool.eq_false_iff.mpr hl)

/-- List-conjunction compactness characterization of `DerivesCL`. -/
theorem derivesCL_iff_exists_conjList :
    DerivesCL Γ φ ↔
      ∃ l : List (UnimodalFormula P), (∀ ψ ∈ l, ψ ∈ Γ) ∧ DerivesCL ∅ ((conjList l).imp φ) := by
  refine ⟨fun h ↦ ?_, fun ⟨l, hl, hd⟩ ↦ ?_⟩
  · obtain ⟨s, hs, hd⟩ := derivesCL_iff_exists_finset.mp h
    refine ⟨s.toList, fun ψ hψ ↦ hs (Finset.mem_toList.mp hψ), ?_⟩
    rw [derivesCL_conjList_imp_iff]
    exact hd.mono fun ψ hψ ↦ Or.inr (Finset.mem_toList.mpr hψ)
  · rw [derivesCL_conjList_imp_iff] at hd
    exact hd.mono fun ψ hψ ↦ Or.elim hψ False.elim (hl ψ)

/-- List-disjunction introduction in `DerivesCL`. -/
theorem DerivesCL.disjList_intro {l : List (UnimodalFormula P)} (hφ : φ ∈ l)
    (h : DerivesCL Γ φ) : DerivesCL Γ (disjList l) := by
  induction l with
  | nil => cases hφ
  | cons ψ l ih =>
    rcases List.mem_cons.mp hφ with rfl | hmem
    · exact h.or_inl
    · exact (ih hmem).or_inr

/-- List-disjunction elimination in `DerivesCL`. -/
theorem DerivesCL.disjList_elim {l : List (UnimodalFormula P)} (h : DerivesCL Γ (disjList l))
    (hcases : ∀ α ∈ l, DerivesCL Γ (α.imp χ)) : DerivesCL Γ χ := by
  induction l generalizing Γ with
  | nil => exact h.bot_elim
  | cons ψ l ih =>
    exact h.or_elim (hcases ψ (by simp)) (derivesCL_imp_iff.mpr
      (ih (.hyp (Set.mem_insert _ _))
        fun α hα ↦ (hcases α (by simp [hα])).mono (Set.subset_insert _ _)))

end DerivedCL
end ClassicalPropositional

/-! ### Normal modal Hilbert systems `K`, `K4`, and `S4` -/

section ModalSystems
variable {P W : Type*}

/-- Necessitation-free boxed-axiom Hilbert calculus for the minimal normal modal logic
$\mathbf{K}$ from local assumptions `Γ`. -/
inductive DerivesK (Γ : Set (UnimodalFormula P)) : UnimodalFormula P → Prop
  | hyp {φ : UnimodalFormula P} (h : φ ∈ Γ) : DerivesK Γ φ
  | taut (n : ℕ) {φ : UnimodalFormula P} (h : IsTautology φ) : DerivesK Γ (boxIter n φ)
  | axK (n : ℕ) (φ ψ : UnimodalFormula P) :
      DerivesK Γ (boxIter n ((box (φ.imp ψ)).imp ((box φ).imp (box ψ))))
  | mp {φ ψ : UnimodalFormula P} : DerivesK Γ (φ.imp ψ) → DerivesK Γ φ → DerivesK Γ ψ

/-- Monotonicity of `DerivesK` in the assumption set. -/
theorem DerivesK.mono {Γ Δ : Set (UnimodalFormula P)} (hsub : Γ ⊆ Δ)
    {φ : UnimodalFormula P} (h : DerivesK Γ φ) : DerivesK Δ φ := by
  induction h with
  | hyp hφ => exact .hyp (hsub hφ)
  | taut n h => exact .taut n h
  | axK n α β => exact .axK n α β
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Every classical propositional derivation is a `DerivesK` derivation. -/
theorem DerivesK.of_derivesCL {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (h : DerivesCL Γ φ) : DerivesK Γ φ := by
  induction h with
  | hyp hφ => exact .hyp hφ
  | axK α β => exact .taut 0 (.axK α β)
  | axS α β γ => exact .taut 0 (.axS α β γ)
  | axDNE α => exact .taut 0 (.axDNE α)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Deduction theorem for `DerivesK`. -/
theorem DerivesK.deduction {Γ : Set (UnimodalFormula P)} {φ ψ : UnimodalFormula P}
    (h : DerivesK (insert φ Γ) ψ) : DerivesK Γ (φ.imp ψ) := by
  induction h with
  | hyp hmem =>
    rcases hmem with rfl | hΓ
    · exact .of_derivesCL (.imp_refl Γ _)
    · exact .mp (.taut 0 (.axK _ φ)) (.hyp hΓ)
  | taut n h => exact .mp (.taut 0 (.axK _ φ)) (.taut n h)
  | axK n α β => exact .mp (.taut 0 (.axK _ φ)) (.axK n α β)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.taut 0 (.axS φ _ _)) ih₁) ih₂

/-- Bidirectional deduction theorem for `DerivesK`. -/
theorem derivesK_imp_iff {Γ : Set (UnimodalFormula P)} {φ ψ : UnimodalFormula P} :
    DerivesK Γ (φ.imp ψ) ↔ DerivesK (insert φ Γ) ψ :=
  ⟨fun h ↦ .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ)), DerivesK.deduction⟩

/-- Compactness of `DerivesK`. -/
theorem derivesK_iff_exists_finset {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} :
    DerivesK Γ φ ↔
      ∃ s : Finset (UnimodalFormula P),
        (s : Set (UnimodalFormula P)) ⊆ Γ ∧ DerivesK (s : Set (UnimodalFormula P)) φ :=
  ⟨fun h ↦ by
    induction h with
    | @hyp α hα => exact ⟨{α}, by simp [hα], .hyp (by simp)⟩
    | taut n h => exact ⟨∅, by simp, .taut n h⟩
    | axK n α β => exact ⟨∅, by simp, .axK n α β⟩
    | mp _ _ ih₁ ih₂ => exact finset_compact_mp DerivesK.mono DerivesK.mp ih₁ ih₂,
   fun ⟨_, hs, hd⟩ ↦ hd.mono hs⟩

/-- Admissibility of the necessitation rule on theorems of `DerivesK`. -/
theorem DerivesK.nec {φ : UnimodalFormula P} (h : DerivesK ∅ φ) : DerivesK ∅ (box φ) := by
  induction h with
  | hyp hφ => exact hφ.elim
  | taut n ht => exact .taut (n + 1) ht
  | axK n α β => exact .axK (n + 1) α β
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.axK 0 _ _) ih₁) ih₂

/-- Monotonicity of necessity in `DerivesK`: from `⊢ φ → ψ` deduce `⊢ □φ → □ψ`. -/
theorem DerivesK.box_mono {φ ψ : UnimodalFormula P} (h : DerivesK ∅ (φ.imp ψ)) :
    DerivesK ∅ ((box φ).imp (box ψ)) := .mp (.axK 0 φ ψ) h.nec

/-- Distribution of necessity over binary conjunction in `DerivesK`. -/
theorem DerivesK.box_and_intro (φ ψ : UnimodalFormula P) :
    DerivesK ∅ (((box φ).and (box ψ)).imp (box (φ.and ψ))) := by
  have h1 : DerivesK ∅ ((box φ).imp (box (ψ.imp (φ.and ψ)))) :=
    .box_mono (.taut 0 (isTautology_iff_forall_propEval.mpr fun v b ↦ by
      simp only [propEval_imp, propEval_and]
      cases propEval v b φ <;> cases propEval v b ψ <;> rfl))
  have hcomb : DerivesK ∅
      (((box φ).imp (box (ψ.imp (φ.and ψ)))).imp
        (((box (ψ.imp (φ.and ψ))).imp ((box ψ).imp (box (φ.and ψ)))).imp
          (((box φ).and (box ψ)).imp (box (φ.and ψ))))) :=
    .taut 0 (isTautology_iff_forall_propEval.mpr fun v b ↦ by
      simp only [propEval_imp, propEval_and]
      cases propEval v b (box φ) <;> cases propEval v b (box (ψ.imp (φ.and ψ))) <;>
        cases propEval v b (box ψ) <;> cases propEval v b (box (φ.and ψ)) <;> rfl)
  exact .mp (.mp hcomb h1) (.axK 0 ψ (φ.and ψ))

/-- Finite conjunction of boxed formulas implies the box of the finite conjunction in `K`. -/
theorem DerivesK.conjList_map_box_imp_box_conjList (l : List (UnimodalFormula P)) :
    DerivesK ∅ ((conjList (l.map box)).imp (box (conjList l))) := by
  induction l with
  | nil =>
    exact .mp (.taut 0 (.axK _ top))
      (DerivesK.nec (.taut 0 (isTautology_iff_forall_propEval.mpr fun _ _ ↦ by simp)))
  | cons φ l ih =>
    have hcomb : DerivesK ∅
        (((conjList (l.map box)).imp (box (conjList l))).imp
          ((((box φ).and (box (conjList l))).imp (box (φ.and (conjList l)))).imp
            (((box φ).and (conjList (l.map box))).imp (box (φ.and (conjList l)))))) :=
      .taut 0 (isTautology_iff_forall_propEval.mpr fun v b ↦ by
        simp only [propEval_imp, propEval_and]
        cases propEval v b (box φ) <;> cases propEval v b (conjList (l.map box)) <;>
          cases propEval v b (box (conjList l)) <;>
          cases propEval v b (box (φ.and (conjList l))) <;> rfl)
    simpa [List.map_cons, conjList_cons] using .mp (.mp hcomb ih) (.box_and_intro φ (conjList l))

/-- Uniform substitution preserves `DerivesK` derivability. -/
theorem DerivesK.subst {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (σ : P → UnimodalFormula P) (h : DerivesK Γ φ) :
    DerivesK (UnimodalFormula.subst σ '' Γ) (UnimodalFormula.subst σ φ) := by
  induction h with
  | hyp hφ => exact .hyp ⟨_, hφ, rfl⟩
  | taut n ht => rw [subst_boxIter]; exact .taut n (ht.subst σ)
  | axK n α β =>
    simpa only [subst_boxIter, subst_imp, subst_box] using
      .axK n (UnimodalFormula.subst σ α) (UnimodalFormula.subst σ β)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Every classical propositional tautology is satisfied at every world of every Kripke model. -/
theorem IsTautology.satisfies (R : W → W → Prop) (V : P → Set W) (w : W)
    {φ : UnimodalFormula P} (h : IsTautology φ) : UnimodalFormula.satisfies R V w φ := by
  classical
  let vVar : P → Bool := fun p ↦ decide (w ∈ V p)
  let vBox : UnimodalFormula P → Bool :=
    fun ψ ↦ decide (UnimodalFormula.satisfies R V w (box ψ))
  have heq : ∀ χ : UnimodalFormula P,
      propEval vVar vBox χ = true ↔ UnimodalFormula.satisfies R V w χ := by
    intro χ
    induction χ with
    | var p => simp [vVar]
    | bot => simp
    | imp α β ihα ihβ =>
      rw [propEval_imp, satisfies_imp, ← ihα, ← ihβ]
      cases propEval vVar vBox α <;> cases propEval vVar vBox β <;> simp
    | box α => simp [vBox]
  exact (heq φ).mp (isTautology_iff_forall_propEval.mp h vVar vBox)

/-- A formula satisfied at every world of a Kripke model has every `boxIter n` satisfied at
every world. -/
theorem satisfies_boxIter_of_forall (R : W → W → Prop) (V : P → Set W)
    {φ : UnimodalFormula P} (h : ∀ w : W, satisfies R V w φ) :
    ∀ (n : ℕ) (w : W), satisfies R V w (boxIter n φ)
  | 0, w => h w
  | n + 1, _ => fun u _ ↦ satisfies_boxIter_of_forall R V h n u

/-- Kripke soundness of `DerivesK` over arbitrary frames. -/
theorem sound_K (R : W → W → Prop) (V : P → Set W) (w : W)
    {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (h : DerivesK Γ φ) (hΓ : ∀ ψ ∈ Γ, satisfies R V w ψ) : satisfies R V w φ := by
  induction h with
  | hyp hφ => exact hΓ _ hφ
  | taut n ht => exact satisfies_boxIter_of_forall R V (fun u ↦ ht.satisfies R V u) n w
  | axK n α β =>
    exact satisfies_boxIter_of_forall R V (fun u ↦ frameValid_axiomK R α β V u) n w
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂

/-- Every theorem of `DerivesK` is valid on every Kripke frame. -/
theorem DerivesK.frameValid (R : W → W → Prop) {φ : UnimodalFormula P}
    (h : DerivesK ∅ φ) : FrameValid R φ := fun V w ↦ sound_K R V w h (fun _ hmem ↦ hmem.elim)

/-- Standard rule-based Hilbert calculus for the minimal normal modal logic $\mathbf{K}$,
with tautologies, axiom `K`, modus ponens, and explicit necessitation. -/
inductive DerivesKRule : UnimodalFormula P → Prop
  | taut {φ : UnimodalFormula P} (h : IsTautology φ) : DerivesKRule φ
  | axK (φ ψ : UnimodalFormula P) :
      DerivesKRule ((box (φ.imp ψ)).imp ((box φ).imp (box ψ)))
  | mp {φ ψ : UnimodalFormula P} : DerivesKRule (φ.imp ψ) → DerivesKRule φ → DerivesKRule ψ
  | nec {φ : UnimodalFormula P} : DerivesKRule φ → DerivesKRule (box φ)

/-- Iterated necessitation in rule-based `DerivesKRule`. -/
theorem DerivesKRule.necIter {φ : UnimodalFormula P} (h : DerivesKRule φ) :
    ∀ n : ℕ, DerivesKRule (boxIter n φ)
  | 0 => h
  | n + 1 => .nec (h.necIter n)

/-- Equivalence of theoremhood in the boxed-axiom calculus `DerivesK ∅` and the standard
rule-based calculus `DerivesKRule`. -/
theorem derivesK_empty_iff_derivesKRule {φ : UnimodalFormula P} :
    DerivesK ∅ φ ↔ DerivesKRule φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | hyp hφ => exact hφ.elim
    | taut n ht => exact (DerivesKRule.taut ht).necIter n
    | axK n α β => exact (DerivesKRule.axK α β).necIter n
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  · induction h with
    | taut ht => exact .taut 0 ht
    | axK α β => exact .axK 0 α β
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
    | nec _ ih => exact ih.nec

/-- Necessitation-free Hilbert calculus for the transitive normal modal logic $\mathbf{K4}$
from local assumptions `Γ`. -/
inductive DerivesK4 (Γ : Set (UnimodalFormula P)) : UnimodalFormula P → Prop
  | hyp {φ : UnimodalFormula P} (h : φ ∈ Γ) : DerivesK4 Γ φ
  | ofK {φ : UnimodalFormula P} (h : DerivesK ∅ φ) : DerivesK4 Γ φ
  | ax4 (φ : UnimodalFormula P) : DerivesK4 Γ ((box φ).imp (box (box φ)))
  | axBox4 (φ : UnimodalFormula P) : DerivesK4 Γ (box ((box φ).imp (box (box φ))))
  | mp {φ ψ : UnimodalFormula P} : DerivesK4 Γ (φ.imp ψ) → DerivesK4 Γ φ → DerivesK4 Γ ψ

/-- Monotonicity of `DerivesK4` in the assumption set. -/
theorem DerivesK4.mono {Γ Δ : Set (UnimodalFormula P)} (hsub : Γ ⊆ Δ)
    {φ : UnimodalFormula P} (h : DerivesK4 Γ φ) : DerivesK4 Δ φ := by
  induction h with
  | hyp hφ => exact .hyp (hsub hφ)
  | ofK hK => exact .ofK hK
  | ax4 α => exact .ax4 α
  | axBox4 α => exact .axBox4 α
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Every `DerivesK` derivation embeds into `DerivesK4`. -/
theorem DerivesK4.of_derivesK {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (h : DerivesK Γ φ) : DerivesK4 Γ φ := by
  induction h with
  | hyp hφ => exact .hyp hφ
  | taut n ht => exact .ofK (.taut n ht)
  | axK n α β => exact .ofK (.axK n α β)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Deduction theorem for `DerivesK4`. -/
theorem DerivesK4.deduction {Γ : Set (UnimodalFormula P)} {φ ψ : UnimodalFormula P}
    (h : DerivesK4 (insert φ Γ) ψ) : DerivesK4 Γ (φ.imp ψ) := by
  induction h with
  | hyp hmem =>
    rcases hmem with rfl | hΓ
    · exact .ofK (.of_derivesCL (.imp_refl ∅ _))
    · exact .mp (.ofK (.taut 0 (.axK _ φ))) (.hyp hΓ)
  | ofK hK => exact .mp (.ofK (.taut 0 (.axK _ φ))) (.ofK hK)
  | ax4 α => exact .mp (.ofK (.taut 0 (.axK _ φ))) (.ax4 α)
  | axBox4 α => exact .mp (.ofK (.taut 0 (.axK _ φ))) (.axBox4 α)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.ofK (.taut 0 (.axS φ _ _))) ih₁) ih₂

/-- Bidirectional deduction theorem for `DerivesK4`. -/
theorem derivesK4_imp_iff {Γ : Set (UnimodalFormula P)} {φ ψ : UnimodalFormula P} :
    DerivesK4 Γ (φ.imp ψ) ↔ DerivesK4 (insert φ Γ) ψ :=
  ⟨fun h ↦ .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ)), DerivesK4.deduction⟩

/-- Compactness of `DerivesK4`. -/
theorem derivesK4_iff_exists_finset {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} :
    DerivesK4 Γ φ ↔
      ∃ s : Finset (UnimodalFormula P),
        (s : Set (UnimodalFormula P)) ⊆ Γ ∧ DerivesK4 (s : Set (UnimodalFormula P)) φ :=
  ⟨fun h ↦ by
    induction h with
    | @hyp α hα => exact ⟨{α}, by simp [hα], .hyp (by simp)⟩
    | ofK hK => exact ⟨∅, by simp, .ofK hK⟩
    | ax4 α => exact ⟨∅, by simp, .ax4 α⟩
    | axBox4 α => exact ⟨∅, by simp, .axBox4 α⟩
    | mp _ _ ih₁ ih₂ => exact finset_compact_mp DerivesK4.mono DerivesK4.mp ih₁ ih₂,
   fun ⟨_, hs, hd⟩ ↦ hd.mono hs⟩

/-- Admissibility of necessitation on theorems of `DerivesK4`. -/
theorem DerivesK4.nec {φ : UnimodalFormula P} (h : DerivesK4 ∅ φ) : DerivesK4 ∅ (box φ) := by
  induction h with
  | hyp hφ => exact hφ.elim
  | ofK hK => exact .ofK hK.nec
  | ax4 α => exact .axBox4 α
  | axBox4 α => exact .mp (.ax4 ((box α).imp (box (box α)))) (.axBox4 α)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.ofK (.axK 0 _ _)) ih₁) ih₂

/-- Uniform substitution preserves `DerivesK4` derivability. -/
theorem DerivesK4.subst {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (σ : P → UnimodalFormula P) (h : DerivesK4 Γ φ) :
    DerivesK4 (UnimodalFormula.subst σ '' Γ) (UnimodalFormula.subst σ φ) := by
  induction h with
  | hyp hφ => exact .hyp ⟨_, hφ, rfl⟩
  | ofK hK => have hK' := hK.subst σ; rw [Set.image_empty] at hK'; exact .ofK hK'
  | ax4 α => exact .ax4 (UnimodalFormula.subst σ α)
  | axBox4 α => exact .axBox4 (UnimodalFormula.subst σ α)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Soundness of `DerivesK4` over transitive Kripke frames. -/
theorem sound_K4 (R : W → W → Prop) (hTrans : ∀ x y z : W, R x y → R y z → R x z)
    (V : P → Set W) (w : W) {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (h : DerivesK4 Γ φ) (hΓ : ∀ ψ ∈ Γ, satisfies R V w ψ) : satisfies R V w φ := by
  induction h with
  | hyp hφ => exact hΓ _ hφ
  | ofK hK => exact hK.frameValid R V w
  | ax4 _ => exact fun hbox u hwu v huv ↦ hbox v (hTrans w u v hwu huv)
  | axBox4 _ => exact fun u _ hbox v huv z hvz ↦ hbox z (hTrans u v z huv hvz)
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂

/-- Every theorem of `DerivesK4` is valid on every transitive Kripke frame. -/
theorem DerivesK4.frameValid (R : W → W → Prop)
    (hTrans : ∀ x y z : W, R x y → R y z → R x z) {φ : UnimodalFormula P}
    (h : DerivesK4 ∅ φ) : FrameValid R φ :=
  fun V w ↦ sound_K4 R hTrans V w h (fun _ hmem ↦ hmem.elim)

/-- Necessitation-free Hilbert calculus for the reflexive transitive normal modal logic
$\mathbf{S4}$ from local assumptions `Γ`. -/
inductive DerivesS4 (Γ : Set (UnimodalFormula P)) : UnimodalFormula P → Prop
  | hyp {φ : UnimodalFormula P} (h : φ ∈ Γ) : DerivesS4 Γ φ
  | ofK4 {φ : UnimodalFormula P} (h : DerivesK4 ∅ φ) : DerivesS4 Γ φ
  | axT (φ : UnimodalFormula P) : DerivesS4 Γ ((box φ).imp φ)
  | axBoxT (φ : UnimodalFormula P) : DerivesS4 Γ (box ((box φ).imp φ))
  | mp {φ ψ : UnimodalFormula P} : DerivesS4 Γ (φ.imp ψ) → DerivesS4 Γ φ → DerivesS4 Γ ψ

/-- Monotonicity of `DerivesS4` in the assumption set. -/
theorem DerivesS4.mono {Γ Δ : Set (UnimodalFormula P)} (hsub : Γ ⊆ Δ)
    {φ : UnimodalFormula P} (h : DerivesS4 Γ φ) : DerivesS4 Δ φ := by
  induction h with
  | hyp hφ => exact .hyp (hsub hφ)
  | ofK4 hK4 => exact .ofK4 hK4
  | axT α => exact .axT α
  | axBoxT α => exact .axBoxT α
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Every `DerivesK4` derivation embeds into `DerivesS4`. -/
theorem DerivesS4.of_derivesK4 {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (h : DerivesK4 Γ φ) : DerivesS4 Γ φ := by
  induction h with
  | hyp hφ => exact .hyp hφ
  | ofK hK => exact .ofK4 (.ofK hK)
  | ax4 α => exact .ofK4 (.ax4 α)
  | axBox4 α => exact .ofK4 (.axBox4 α)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Deduction theorem for `DerivesS4`. -/
theorem DerivesS4.deduction {Γ : Set (UnimodalFormula P)} {φ ψ : UnimodalFormula P}
    (h : DerivesS4 (insert φ Γ) ψ) : DerivesS4 Γ (φ.imp ψ) := by
  induction h with
  | hyp hmem =>
    rcases hmem with rfl | hΓ
    · exact .ofK4 (.ofK (.of_derivesCL (.imp_refl ∅ _)))
    · exact .mp (.ofK4 (.ofK (.taut 0 (.axK _ φ)))) (.hyp hΓ)
  | ofK4 hK4 => exact .mp (.ofK4 (.ofK (.taut 0 (.axK _ φ)))) (.ofK4 hK4)
  | axT α => exact .mp (.ofK4 (.ofK (.taut 0 (.axK _ φ)))) (.axT α)
  | axBoxT α => exact .mp (.ofK4 (.ofK (.taut 0 (.axK _ φ)))) (.axBoxT α)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.ofK4 (.ofK (.taut 0 (.axS φ _ _)))) ih₁) ih₂

/-- Bidirectional deduction theorem for `DerivesS4`. -/
theorem derivesS4_imp_iff {Γ : Set (UnimodalFormula P)} {φ ψ : UnimodalFormula P} :
    DerivesS4 Γ (φ.imp ψ) ↔ DerivesS4 (insert φ Γ) ψ :=
  ⟨fun h ↦ .mp (h.mono (Set.subset_insert φ Γ)) (.hyp (Set.mem_insert φ Γ)), DerivesS4.deduction⟩

/-- Compactness of `DerivesS4`. -/
theorem derivesS4_iff_exists_finset {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P} :
    DerivesS4 Γ φ ↔
      ∃ s : Finset (UnimodalFormula P),
        (s : Set (UnimodalFormula P)) ⊆ Γ ∧ DerivesS4 (s : Set (UnimodalFormula P)) φ :=
  ⟨fun h ↦ by
    induction h with
    | @hyp α hα => exact ⟨{α}, by simp [hα], .hyp (by simp)⟩
    | ofK4 hK4 => exact ⟨∅, by simp, .ofK4 hK4⟩
    | axT α => exact ⟨∅, by simp, .axT α⟩
    | axBoxT α => exact ⟨∅, by simp, .axBoxT α⟩
    | mp _ _ ih₁ ih₂ => exact finset_compact_mp DerivesS4.mono DerivesS4.mp ih₁ ih₂,
   fun ⟨_, hs, hd⟩ ↦ hd.mono hs⟩

/-- Admissibility of necessitation on theorems of `DerivesS4`. -/
theorem DerivesS4.nec {φ : UnimodalFormula P} (h : DerivesS4 ∅ φ) : DerivesS4 ∅ (box φ) := by
  induction h with
  | hyp hφ => exact hφ.elim
  | ofK4 hK4 => exact .ofK4 hK4.nec
  | axT α => exact .axBoxT α
  | axBoxT α => exact .mp (.ofK4 (.ax4 ((box α).imp α))) (.axBoxT α)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.ofK4 (.ofK (.axK 0 _ _))) ih₁) ih₂

/-- Uniform substitution preserves `DerivesS4` derivability. -/
theorem DerivesS4.subst {Γ : Set (UnimodalFormula P)} {φ : UnimodalFormula P}
    (σ : P → UnimodalFormula P) (h : DerivesS4 Γ φ) :
    DerivesS4 (UnimodalFormula.subst σ '' Γ) (UnimodalFormula.subst σ φ) := by
  induction h with
  | hyp hφ => exact .hyp ⟨_, hφ, rfl⟩
  | ofK4 hK4 => have hK4' := hK4.subst σ; rw [Set.image_empty] at hK4'; exact .ofK4 hK4'
  | axT α => exact .axT (UnimodalFormula.subst σ α)
  | axBoxT α => exact .axBoxT (UnimodalFormula.subst σ α)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Soundness of `DerivesS4` over transitive reflexive Kripke frames. -/
theorem sound_S4 (R : W → W → Prop) (hTrans : ∀ x y z : W, R x y → R y z → R x z)
    (hRefl : ∀ x : W, R x x) (V : P → Set W) (w : W) {Γ : Set (UnimodalFormula P)}
    {φ : UnimodalFormula P} (h : DerivesS4 Γ φ) (hΓ : ∀ ψ ∈ Γ, satisfies R V w ψ) :
    satisfies R V w φ := by
  induction h with
  | hyp hφ => exact hΓ _ hφ
  | ofK4 hK4 => exact hK4.frameValid R hTrans V w
  | axT _ => exact fun hbox ↦ hbox w (hRefl w)
  | axBoxT _ => exact fun u _ hbox ↦ hbox u (hRefl u)
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂

/-- Every theorem of `DerivesS4` is valid on every transitive reflexive Kripke frame. -/
theorem DerivesS4.frameValid (R : W → W → Prop)
    (hTrans : ∀ x y z : W, R x y → R y z → R x z) (hRefl : ∀ x : W, R x x)
    {φ : UnimodalFormula P} (h : DerivesS4 ∅ φ) : FrameValid R φ :=
  fun V w ↦ sound_S4 R hTrans hRefl V w h (fun _ hmem ↦ hmem.elim)

end ModalSystems

/-! ### Canonical models, filtrations, and finite Kripke completeness -/

section CanonicalCompleteness
universe u v
variable {P : Type u}

/-- A set `L` of unimodal formulas is a normal modal logic if it contains all theorems of
$\mathbf{K}$ and is closed under modus ponens and necessitation. -/
def IsNormalLogic (L : Set (UnimodalFormula P)) : Prop :=
  (∀ φ : UnimodalFormula P, DerivesK ∅ φ → φ ∈ L) ∧
  (∀ φ ψ : UnimodalFormula P, φ.imp ψ ∈ L → φ ∈ L → ψ ∈ L) ∧
  (∀ φ : UnimodalFormula P, φ ∈ L → box φ ∈ L)
lemma isNormalLogic_def (L : Set (UnimodalFormula P)) :
    IsNormalLogic L =
      ((∀ φ : UnimodalFormula P, DerivesK ∅ φ → φ ∈ L) ∧
       (∀ φ ψ : UnimodalFormula P, φ.imp ψ ∈ L → φ ∈ L → ψ ∈ L) ∧
       (∀ φ : UnimodalFormula P, φ ∈ L → box φ ∈ L)) := rfl
@[simp] lemma isNormalLogic_iff {L : Set (UnimodalFormula P)} :
    IsNormalLogic L ↔
      (∀ φ : UnimodalFormula P, DerivesK ∅ φ → φ ∈ L) ∧
      (∀ φ ψ : UnimodalFormula P, φ.imp ψ ∈ L → φ ∈ L → ψ ∈ L) ∧
      (∀ φ : UnimodalFormula P, φ ∈ L → box φ ∈ L) := Iff.rfl

/-- The theorem set of `DerivesK` is a normal modal logic. -/
theorem isNormalLogic_derivesK : IsNormalLogic {φ : UnimodalFormula P | DerivesK ∅ φ} :=
  ⟨fun _ h ↦ h, fun _ _ h₁ h₂ ↦ .mp h₁ h₂, fun _ h ↦ h.nec⟩
/-- The theorem set of `DerivesK4` is a normal modal logic. -/
theorem isNormalLogic_derivesK4 : IsNormalLogic {φ : UnimodalFormula P | DerivesK4 ∅ φ} :=
  ⟨fun _ h ↦ .ofK h, fun _ _ h₁ h₂ ↦ .mp h₁ h₂, fun _ h ↦ h.nec⟩
/-- The theorem set of `DerivesS4` is a normal modal logic. -/
theorem isNormalLogic_derivesS4 : IsNormalLogic {φ : UnimodalFormula P | DerivesS4 ∅ φ} :=
  ⟨fun _ h ↦ .ofK4 (.ofK h), fun _ _ h₁ h₂ ↦ .mp h₁ h₂, fun _ h ↦ h.nec⟩

/-- Canonical worlds for a normal modal logic `L`: maximally classically consistent sets
extending `L`. -/
def CanonicalWorld (L : Set (UnimodalFormula P)) : Type u :=
  {w : Set (UnimodalFormula P) // IsMaximalConsistentCL w ∧ L ⊆ w}

/-- Canonical accessibility relation $w R_L u \iff \{\varphi \mid \Box\varphi \in w\} \subseteq
u$. -/
def canonicalRel (L : Set (UnimodalFormula P)) (w u : CanonicalWorld L) : Prop :=
  ∀ φ : UnimodalFormula P, box φ ∈ w.val → φ ∈ u.val
lemma canonicalRel_def (L : Set (UnimodalFormula P)) (w u : CanonicalWorld L) :
    canonicalRel L w u = ∀ φ : UnimodalFormula P, box φ ∈ w.val → φ ∈ u.val := rfl
@[simp, grind =] lemma canonicalRel_iff {L : Set (UnimodalFormula P)}
    {w u : CanonicalWorld L} :
    canonicalRel L w u ↔ ∀ φ : UnimodalFormula P, box φ ∈ w.val → φ ∈ u.val := Iff.rfl

/-- Canonical valuation $V_L(p) = \{w \mid p \in w\}$ on `CanonicalWorld L`. -/
def canonicalVal (L : Set (UnimodalFormula P)) (p : P) : Set (CanonicalWorld L) :=
  {w | var p ∈ w.val}
lemma canonicalVal_def (L : Set (UnimodalFormula P)) (p : P) :
    canonicalVal L p = {w | var p ∈ w.val} := rfl
@[simp, grind =] lemma mem_canonicalVal_iff {L : Set (UnimodalFormula P)} {p : P}
    {w : CanonicalWorld L} : w ∈ canonicalVal L p ↔ var p ∈ w.val := Iff.rfl

private lemma IsNormalLogic.conjList_mem {L : Set (UnimodalFormula P)}
    (hL : IsNormalLogic L) {l : List (UnimodalFormula P)} (hl : ∀ ψ ∈ l, ψ ∈ L) :
    conjList l ∈ L := by
  induction l with
  | nil => exact hL.1 top (.taut 0 (isTautology_iff_forall_propEval.mpr fun _ _ ↦ by simp))
  | cons φ l ih =>
    have hpair : φ.imp ((conjList l).imp (φ.and (conjList l))) ∈ L :=
      hL.1 _ (.taut 0 (isTautology_iff_forall_propEval.mpr fun v b ↦ by
        simp only [propEval_imp, propEval_and]
        cases propEval v b φ <;> cases propEval v b (conjList l) <;> rfl))
    exact hL.2.1 _ _ (hL.2.1 _ _ hpair (hl φ (by simp))) (ih fun ψ hψ ↦ hl ψ (by simp [hψ]))

/-- Every non-theorem of a normal modal logic `L` is omitted by some canonical world. -/
theorem exists_canonicalWorld_not_mem {L : Set (UnimodalFormula P)}
    (hL : IsNormalLogic L) {φ : UnimodalFormula P} (hφ : φ ∉ L) :
    ∃ w : CanonicalWorld L, φ ∉ w.val := by
  have hcons : IsConsistentCL (insert φ.neg L) := by
    intro hbot
    obtain ⟨l, hl, hcl⟩ := derivesCL_iff_exists_conjList.mp (.by_contradiction hbot)
    exact hφ (hL.2.1 _ _ (hL.1 _ (.of_derivesCL hcl)) (hL.conjList_mem hl))
  obtain ⟨w, hwsub, hw⟩ := exists_isMaximalConsistentCL_superset hcons
  exact ⟨⟨w, hw, fun ψ hψ ↦ hwsub (Set.mem_insert_of_mem φ.neg hψ)⟩,
    hw.neg_mem_iff.mp (hwsub (Set.mem_insert φ.neg L))⟩

/-- Canonical model Existence Lemma: if `box φ ∉ w`, then there is a canonical successor `u`
of `w` with `φ ∉ u`. -/
theorem canonicalModel_existence {L : Set (UnimodalFormula P)} (hL : IsNormalLogic L)
    (w : CanonicalWorld L) {φ : UnimodalFormula P} (hnot : box φ ∉ w.val) :
    ∃ u : CanonicalWorld L, canonicalRel L w u ∧ φ ∉ u.val := by
  let Δ : Set (UnimodalFormula P) := {ψ | box ψ ∈ w.val}
  have hLΔ : L ⊆ Δ := fun ψ hψ ↦ w.property.2 (hL.2.2 ψ hψ)
  have hcons : IsConsistentCL (insert φ.neg Δ) := by
    intro hbot
    obtain ⟨l, hl, hcl⟩ := derivesCL_iff_exists_conjList.mp (.by_contradiction hbot)
    have htr : DerivesK ∅
        (((conjList (l.map box)).imp (box (conjList l))).imp
          (((box (conjList l)).imp (box φ)).imp
            ((conjList (l.map box)).imp (box φ)))) :=
      .taut 0 (isTautology_iff_forall_propEval.mpr fun v b ↦ by
        simp only [propEval_imp]
        cases propEval v b (conjList (l.map box)) <;> cases propEval v b (box (conjList l)) <;>
          cases propEval v b (box φ) <;> rfl)
    have himpW : (conjList (l.map box)).imp (box φ) ∈ w.val :=
      w.property.2 (hL.1 _ (.mp (.mp htr (.conjList_map_box_imp_box_conjList l))
        (.box_mono (.of_derivesCL hcl))))
    have hconjW : conjList (l.map box) ∈ w.val :=
      w.property.1.conjList_mem_iff.mpr fun χ hχ ↦ by
        rcases List.mem_map.mp hχ with ⟨ψ, hψl, rfl⟩; exact hl ψ hψl
    exact hnot (w.property.1.imp_mem_iff.mp himpW hconjW)
  obtain ⟨u, husub, hu⟩ := exists_isMaximalConsistentCL_superset hcons
  exact ⟨⟨u, hu, hLΔ.trans (fun ψ hψ ↦ husub (Set.mem_insert_of_mem φ.neg hψ))⟩,
    fun ψ hψ ↦ husub (Set.mem_insert_of_mem φ.neg hψ),
    hu.neg_mem_iff.mp (husub (Set.mem_insert φ.neg Δ))⟩

/-- Canonical model Truth Lemma: satisfaction at a canonical world `w` coincides with
membership in `w`. -/
theorem satisfies_canonicalModel_iff {L : Set (UnimodalFormula P)} (hL : IsNormalLogic L)
    (w : CanonicalWorld L) (φ : UnimodalFormula P) :
    satisfies (canonicalRel L) (canonicalVal L) w φ ↔ φ ∈ w.val := by
  induction φ generalizing w with
  | var _ => simp
  | bot => simp [w.property.1.bot_not_mem]
  | imp _ _ ihα ihβ => simp [ihα w, ihβ w, w.property.1.imp_mem_iff]
  | box α ih =>
    simp only [satisfies_box]
    refine ⟨fun hsat ↦ ?_, fun hbox u hwu ↦ (ih u).mpr (hwu α hbox)⟩
    by_contra hnot
    obtain ⟨u, hwu, hαu⟩ := canonicalModel_existence hL w hnot
    exact hαu ((ih u).mp (hsat u hwu))

/-- Any normal modal logic containing axiom `4` has a transitive canonical frame. -/
theorem canonicalRel_trans_of_ax4 {L : Set (UnimodalFormula P)}
    (h4 : ∀ φ : UnimodalFormula P, (box φ).imp (box (box φ)) ∈ L) :
    ∀ x y z : CanonicalWorld L,
      canonicalRel L x y → canonicalRel L y z → canonicalRel L x z := fun x _ _ hxy hyz φ hbox ↦
  hyz φ (hxy (box φ) (x.property.1.imp_mem_iff.mp (x.property.2 (h4 φ)) hbox))

/-- Any normal modal logic containing axiom `T` has a reflexive canonical frame. -/
theorem canonicalRel_refl_of_axT {L : Set (UnimodalFormula P)}
    (hT : ∀ φ : UnimodalFormula P, (box φ).imp φ ∈ L) :
    ∀ x : CanonicalWorld L, canonicalRel L x x := fun x φ hbox ↦
  x.property.1.imp_mem_iff.mp (x.property.2 (hT φ)) hbox

/-- Transport of Kripke satisfaction across a bijection of world types. -/
theorem satisfies_equiv_iff {W₁ W₂ : Type*} (e : W₁ ≃ W₂) (R₁ : W₁ → W₁ → Prop)
    (V₁ : P → Set W₁) (w : W₁) (φ : UnimodalFormula P) :
    satisfies (fun x y ↦ R₁ (e.symm x) (e.symm y)) (fun p ↦ e.symm ⁻¹' V₁ p) (e w) φ ↔
      satisfies R₁ V₁ w φ := by
  induction φ generalizing w with
  | var _ | bot => simp
  | imp _ _ ihα ihβ => simp [ihα w, ihβ w]
  | box _ ih =>
    simp only [satisfies_box, Equiv.symm_apply_apply]
    refine ⟨fun h u hwu ↦ (ih u).mp (h (e u) (by simpa using hwu)), fun h u₂ hwu₂ ↦ ?_⟩
    rw [← e.apply_symm_apply u₂]
    exact (ih (e.symm u₂)).mpr (h (e.symm u₂) hwu₂)

private lemma exists_fin_countermodel_of_finite {W : Type*} [Finite W]
    {R : W → W → Prop} {V : P → Set W} {w : W} {φ : UnimodalFormula P}
    (hnsat : ¬ satisfies R V w φ) :
    ∃ (n : ℕ) (e : W ≃ Fin (n + 1)),
      ¬ satisfies (fun x y ↦ R (e.symm x) (e.symm y)) (fun p ↦ e.symm ⁻¹' V p) (e w) φ := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨w⟩).ne'
  let e : W ≃ Fin (n + 1) := (Fintype.equivFin W).trans (finCongr hn)
  exact ⟨n, e, fun hsat ↦ hnsat ((satisfies_equiv_iff e R V w φ).mp hsat)⟩

/-- Finite countermodel completeness for $\mathbf{K}$ on `Fin (n + 1)`. -/
theorem exists_fin_countermodel_of_not_derivesK {φ : UnimodalFormula P}
    (hnot : ¬ DerivesK ∅ φ) :
    ∃ (n : ℕ) (R : Fin (n + 1) → Fin (n + 1) → Prop)
      (V : P → Set (Fin (n + 1))) (w : Fin (n + 1)), ¬ satisfies R V w φ := by
  classical
  let L : Set (UnimodalFormula P) := {ψ | DerivesK ∅ ψ}
  have hL : IsNormalLogic L := isNormalLogic_derivesK
  obtain ⟨w₀, hφw₀⟩ := exists_canonicalWorld_not_mem hL hnot
  have hnsat : ¬ satisfies (canonicalRel L) (canonicalVal L) w₀ φ :=
    fun hsat ↦ hφw₀ ((satisfies_canonicalModel_iff hL w₀ φ).mp hsat)
  let S := subformulas φ
  have hnsatF :
      ¬ satisfies (minFiltrationRel (canonicalRel L) (canonicalVal L) S)
          (filtrationVal (canonicalRel L) (canonicalVal L) S)
          (toFiltrationWorld (canonicalRel L) (canonicalVal L) S w₀) φ :=
    fun hsat ↦ hnsat ((satisfies_minFiltrationRel_iff
      (isSubformulaClosed_subformulas φ) (self_mem_subformulas φ) w₀).mp hsat)
  obtain ⟨n, _, hfin⟩ := exists_fin_countermodel_of_finite hnsatF
  exact ⟨n, _, _, _, hfin⟩

private lemma exists_fin_transFiltration_of_normalLogic {L : Set (UnimodalFormula P)}
    (hL : IsNormalLogic L) (h4 : ∀ ψ : UnimodalFormula P, (box ψ).imp (box (box ψ)) ∈ L)
    {φ : UnimodalFormula P} (hnot : φ ∉ L) :
    ∃ (n : ℕ) (R : Fin (n + 1) → Fin (n + 1) → Prop)
      (V : P → Set (Fin (n + 1))) (w : Fin (n + 1)),
      (∀ x y z, R x y → R y z → R x z) ∧
      ((∀ ψ : UnimodalFormula P, (box ψ).imp ψ ∈ L) → ∀ x, R x x) ∧
      ¬ satisfies R V w φ := by
  classical
  have hTransC := canonicalRel_trans_of_ax4 h4
  obtain ⟨w₀, hφw₀⟩ := exists_canonicalWorld_not_mem hL hnot
  have hnsat : ¬ satisfies (canonicalRel L) (canonicalVal L) w₀ φ :=
    fun hsat ↦ hφw₀ ((satisfies_canonicalModel_iff hL w₀ φ).mp hsat)
  let S := subformulas φ
  let Rf := transFiltrationRel (canonicalRel L) (canonicalVal L) S
  let Vf := filtrationVal (canonicalRel L) (canonicalVal L) S
  let x₀ := toFiltrationWorld (canonicalRel L) (canonicalVal L) S w₀
  have hnsatF : ¬ satisfies Rf Vf x₀ φ := fun hsat ↦ hnsat
    ((satisfies_transFiltrationRel_iff (isSubformulaClosed_subformulas φ) hTransC
      (self_mem_subformulas φ) w₀).mp hsat)
  obtain ⟨n, e, hfin⟩ := exists_fin_countermodel_of_finite hnsatF
  have hTransF := (instIsTransTransFiltrationRel (canonicalRel L) (canonicalVal L) S).trans
  exact ⟨n, fun x y ↦ Rf (e.symm x) (e.symm y), fun p ↦ e.symm ⁻¹' Vf p, e x₀,
    fun _ _ _ hxy hyz ↦ hTransF _ _ _ hxy hyz,
    fun hT x ↦
      transFiltrationRel_refl (canonicalVal L) S (canonicalRel_refl_of_axT hT) (e.symm x),
    hfin⟩

/-- Finite transitive countermodel completeness for $\mathbf{K4}$ on `Fin (n + 1)`. -/
theorem exists_fin_trans_countermodel_of_not_derivesK4 {φ : UnimodalFormula P}
    (hnot : ¬ DerivesK4 ∅ φ) :
    ∃ (n : ℕ) (R : Fin (n + 1) → Fin (n + 1) → Prop)
      (V : P → Set (Fin (n + 1))) (w : Fin (n + 1)),
      (∀ x y z, R x y → R y z → R x z) ∧ ¬ satisfies R V w φ := by
  obtain ⟨n, R, V, w, hTrans, _, hnsat⟩ := exists_fin_transFiltration_of_normalLogic
    isNormalLogic_derivesK4 (fun ψ ↦ DerivesK4.ax4 ψ) hnot
  exact ⟨n, R, V, w, hTrans, hnsat⟩

/-- Finite transitive reflexive countermodel completeness for $\mathbf{S4}$ on `Fin (n + 1)`. -/
theorem exists_fin_trans_refl_countermodel_of_not_derivesS4 {φ : UnimodalFormula P}
    (hnot : ¬ DerivesS4 ∅ φ) :
    ∃ (n : ℕ) (R : Fin (n + 1) → Fin (n + 1) → Prop)
      (V : P → Set (Fin (n + 1))) (w : Fin (n + 1)),
      (∀ x y z, R x y → R y z → R x z) ∧ (∀ x, R x x) ∧ ¬ satisfies R V w φ := by
  obtain ⟨n, R, V, w, hTrans, hRefl, hnsat⟩ := exists_fin_transFiltration_of_normalLogic
    isNormalLogic_derivesS4 (fun ψ ↦ DerivesS4.ofK4 (.ax4 ψ)) hnot
  exact ⟨n, R, V, w, hTrans, hRefl (fun ψ ↦ DerivesS4.axT ψ), hnsat⟩

/-- Finite Kripke completeness for $\mathbf{K}$: every formula valid on all nonempty finite
Kripke models in universe `v` is derivable in `DerivesK ∅`. -/
theorem complete_K_finite {φ : UnimodalFormula P}
    (h : ∀ (W : Type v) [Finite W] [Nonempty W] (R : W → W → Prop)
      (V : P → Set W) (w : W), satisfies R V w φ) : DerivesK ∅ φ := by
  by_contra hnot
  obtain ⟨n, R, V, w, hnsat⟩ := exists_fin_countermodel_of_not_derivesK hnot
  let e : Fin (n + 1) ≃ ULift.{v} (Fin (n + 1)) := Equiv.ulift.symm
  exact hnsat ((satisfies_equiv_iff e R V w φ).mp (h (ULift.{v} (Fin (n + 1)))
    (fun x y ↦ R (e.symm x) (e.symm y)) (fun p ↦ e.symm ⁻¹' V p) (e w)))

/-- Soundness and finite Kripke completeness equivalence for $\mathbf{K}$. -/
theorem derivesK_empty_iff_forall_finite {φ : UnimodalFormula P} :
    DerivesK ∅ φ ↔
      ∀ (W : Type v) [Finite W] [Nonempty W] (R : W → W → Prop)
        (V : P → Set W) (w : W), satisfies R V w φ :=
  ⟨fun h _ _ _ R V w ↦ h.frameValid R V w, complete_K_finite⟩

/-- Finite transitive Kripke completeness for $\mathbf{K4}$. -/
theorem complete_K4_finite_trans {φ : UnimodalFormula P}
    (h : ∀ (W : Type v) [Finite W] [Nonempty W] (R : W → W → Prop),
      (∀ x y z, R x y → R y z → R x z) →
        ∀ (V : P → Set W) (w : W), satisfies R V w φ) : DerivesK4 ∅ φ := by
  by_contra hnot
  obtain ⟨n, R, V, w, hTrans, hnsat⟩ := exists_fin_trans_countermodel_of_not_derivesK4 hnot
  let e : Fin (n + 1) ≃ ULift.{v} (Fin (n + 1)) := Equiv.ulift.symm
  exact hnsat ((satisfies_equiv_iff e R V w φ).mp (h (ULift.{v} (Fin (n + 1)))
    (fun x y ↦ R (e.symm x) (e.symm y)) (fun _ _ _ hxy hyz ↦ hTrans _ _ _ hxy hyz)
    (fun p ↦ e.symm ⁻¹' V p) (e w)))

/-- Soundness and finite transitive Kripke completeness equivalence for $\mathbf{K4}$. -/
theorem derivesK4_empty_iff_forall_finite_trans {φ : UnimodalFormula P} :
    DerivesK4 ∅ φ ↔
      ∀ (W : Type v) [Finite W] [Nonempty W] (R : W → W → Prop),
        (∀ x y z, R x y → R y z → R x z) →
          ∀ (V : P → Set W) (w : W), satisfies R V w φ :=
  ⟨fun h _ _ _ R hTrans V w ↦ h.frameValid R hTrans V w, complete_K4_finite_trans⟩

/-- Finite transitive reflexive Kripke completeness for $\mathbf{S4}$. -/
theorem complete_S4_finite_trans_refl {φ : UnimodalFormula P}
    (h : ∀ (W : Type v) [Finite W] [Nonempty W] (R : W → W → Prop),
      (∀ x y z, R x y → R y z → R x z) → (∀ x, R x x) →
        ∀ (V : P → Set W) (w : W), satisfies R V w φ) : DerivesS4 ∅ φ := by
  by_contra hnot
  obtain ⟨n, R, V, w, hTrans, hRefl, hnsat⟩ :=
    exists_fin_trans_refl_countermodel_of_not_derivesS4 hnot
  let e : Fin (n + 1) ≃ ULift.{v} (Fin (n + 1)) := Equiv.ulift.symm
  exact hnsat ((satisfies_equiv_iff e R V w φ).mp (h (ULift.{v} (Fin (n + 1)))
    (fun x y ↦ R (e.symm x) (e.symm y)) (fun _ _ _ hxy hyz ↦ hTrans _ _ _ hxy hyz)
    (fun x ↦ hRefl (e.symm x)) (fun p ↦ e.symm ⁻¹' V p) (e w)))

/-- Soundness and finite transitive reflexive Kripke completeness equivalence for
$\mathbf{S4}$. -/
theorem derivesS4_empty_iff_forall_finite_trans_refl {φ : UnimodalFormula P} :
    DerivesS4 ∅ φ ↔
      ∀ (W : Type v) [Finite W] [Nonempty W] (R : W → W → Prop),
        (∀ x y z, R x y → R y z → R x z) → (∀ x, R x x) →
          ∀ (V : P → Set W) (w : W), satisfies R V w φ :=
  ⟨fun h _ _ _ R hTrans hRefl V w ↦ h.frameValid R hTrans hRefl V w,
    complete_S4_finite_trans_refl⟩

end CanonicalCompleteness

/-! ### Separation and consistency witnesses -/

section SeparationWitnesses
variable {P : Type*}

/-- Axiom `4` is not derivable in $\mathbf{K}$, separating $\mathbf{K}$ from $\mathbf{K4}$. -/
theorem not_derivesK_axiom4 (p : P) :
    ¬ DerivesK ∅ ((box (var p)).imp (box (box (var p)))) := by
  intro h
  let R : Fin 3 → Fin 3 → Prop := fun x y ↦ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
  let V : P → Set (Fin 3) := fun _ ↦ {0, 1}
  have hsat := h.frameValid R V 0
  simp only [satisfies_imp, satisfies_box, satisfies_var] at hsat
  have hbox : ∀ u : Fin 3, R 0 u → u ∈ V p := by
    rintro u (⟨_, rfl⟩ | ⟨h01, _⟩)
    · simp [V]
    · exact ((by decide : (0 : Fin 3) ≠ 1) h01).elim
  have h2 : (2 : Fin 3) ∈ V p := hsat hbox 1 (Or.inl ⟨rfl, rfl⟩) 2 (Or.inr ⟨rfl, rfl⟩)
  simp [V] at h2

/-- Axiom `T` is not derivable in $\mathbf{K4}$, separating $\mathbf{K4}$ from $\mathbf{S4}$. -/
theorem not_derivesK4_axiomT (p : P) : ¬ DerivesK4 ∅ ((box (var p)).imp (var p)) := by
  intro h
  have hsat := h.frameValid (fun _ _ : Unit ↦ False) (fun _ _ _ hxy _ ↦ hxy.elim) (fun _ ↦ ∅) ()
  simp only [satisfies_imp, satisfies_box, satisfies_var] at hsat
  exact hsat (fun _ hrel ↦ hrel.elim)

/-- Consistency of $\mathbf{S4}$: falsum `bot` is not derivable in `DerivesS4 ∅`. -/
theorem not_derivesS4_bot : ¬ DerivesS4 (∅ : Set (UnimodalFormula P)) bot :=
  fun h ↦ h.frameValid (fun _ _ : Unit ↦ True) (fun _ _ _ _ _ ↦ trivial) (fun _ ↦ trivial)
    (fun _ ↦ ∅) ()

end SeparationWitnesses

end UnimodalFormula
