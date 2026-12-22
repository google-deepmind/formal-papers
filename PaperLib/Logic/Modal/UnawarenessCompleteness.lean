module

public import PaperLib.Logic.Modal.Unawareness

import Mathlib.Order.Zorn

/-!
# Axiomatization, Canonical Structure, and Strong Completeness of Unawareness

This module formalizes the Hilbert-style proof system $\Lambda_{\mathrm{HMS}}$ for interactive
unawareness introduced by Heifetz, Meier, and Schipper (*Games and Economic Behavior*, 2008; see
also Modica and Rustichini, *Theory and Decision*, 1994, and *Games and Economic Behavior*, 1999;
Halpern and Rêgo, *Games and Economic Behavior*, 2008; Schipper, *Handbook of Epistemic Logic*,
2014), constructs the canonical unawareness structure over restricted maximal consistent sets, and
proves soundness and strong completeness with respect to three-valued epistemic semantics across
unawareness structures under standard Lean axioms.

## Main declarations

- `MultiModal.Formula.atomsList`, `MultiModal.Formula.mem_atomsList_iff`: list enumeration of the
  propositional variables occurring in a multimodal formula.
- `Unawareness.HmsProof`, `Unawareness.hmsLogic`, `Unawareness.top_mem_hmsLogic`,
  `Unawareness.box_top_mem_hmsLogic`, `Unawareness.axiomK_mem_hmsLogic`,
  `Unawareness.aware_top_mem_hmsLogic`, `Unawareness.aware_bot_mem_hmsLogic`,
  `Unawareness.weak_neg_introspection_mem_hmsLogic`,
  `Unawareness.unaware_imp_neg_box_mem_hmsLogic`, `Unawareness.aware_imp_box_aware_mem_hmsLogic`,
  `Unawareness.aware_iff_conjList_aware_var_mem_hmsLogic`,
  `Unawareness.aware_var_imp_box_em_mem_hmsLogic`, `Unawareness.aware_imp_box_of_mem_hmsLogic`:
  the proof system $\Lambda_{\mathrm{HMS}}$ and its core syntactic theorems.
- `Unawareness.HmsDerives`, `Unawareness.HmsConsistent`, `Unawareness.HmsEntails`,
  `Unawareness.hmsLogic_sound`, `Unawareness.hmsDerives_sound`,
  `Unawareness.bot_notMem_hmsLogic`, `Unawareness.hmsConsistent_empty`,
  `Unawareness.box_em_notMem_hmsLogic`: syntactic derivability, consistency, three-valued semantic
  entailment, soundness, consistency of the empty set, and failure of unrestricted necessitation.
- `Unawareness.subLang`, `Unawareness.IsRestrictedMCS`,
  `Unawareness.IsRestrictedMCS.inter_subLang`, `Unawareness.exists_isRestrictedMCS_superset`:
  restricted sublanguages, restricted maximal consistent sets, and Lindenbaum extension.
- `Unawareness.CanWorld`, `Unawareness.canSpace`, `Unawareness.canPoss`,
  `Unawareness.canonicalFrame`, `Unawareness.canonicalStructure`,
  `Unawareness.canonicalStructure_satisfies_iff`,
  `Unawareness.exists_structure_satisfies_of_hmsConsistent`,
  `Unawareness.hmsLogic_stronglyComplete`, `Unawareness.hmsDerives_iff_hmsEntails`,
  `Unawareness.mem_hmsLogic_iff_validOnAll`: the canonical unawareness frame and structure, the
  Truth Lemma, canonical satisfiability, and soundness and strong completeness of
  $\Lambda_{\mathrm{HMS}}$.

## References

* Gaia Belardinelli, Rasmus K. Rendsvig, *Awareness Logic: A Kripke-based Rendition of the
  Heifetz-Meier-Schipper Model*, arXiv:2012.12982 (2020) (source licensed under CC BY 4.0).
-/

public section

universe u v w

/-! ### Atom Support Lists on Multimodal Formulas -/

namespace MultiModal.Formula

variable {I : Type u} {P : Type v}

/-- Ordered list of propositional variable occurrences in a multimodal formula. -/
def atomsList : Formula I P → List P
  | .bot => [] | .var p => [p] | .neg φ => φ.atomsList
  | .and φ ψ => φ.atomsList ++ ψ.atomsList | .box _ φ => φ.atomsList

theorem atomsList_def (φ : Formula I P) :
    φ.atomsList = match φ with
      | .bot => [] | .var p => [p] | .neg ψ => ψ.atomsList
      | .and ψ χ => ψ.atomsList ++ χ.atomsList | .box _ ψ => ψ.atomsList := by cases φ <;> rfl

@[simp, grind =] theorem atomsList_bot : (Formula.bot : Formula I P).atomsList = [] := by rfl

@[simp, grind =] theorem atomsList_var (p : P) : (Formula.var p : Formula I P).atomsList = [p] :=
  by rfl

@[simp, grind =] theorem atomsList_neg (φ : Formula I P) : φ.neg.atomsList = φ.atomsList := by rfl

@[simp, grind =] theorem atomsList_and (φ ψ : Formula I P) :
    (φ.and ψ).atomsList = φ.atomsList ++ ψ.atomsList := by rfl

@[simp, grind =] theorem atomsList_box (a : I) (φ : Formula I P) :
    (Formula.box a φ).atomsList = φ.atomsList := by rfl

/-- Membership in `φ.atomsList` coincides with membership in the atom support `φ.atoms`. -/
@[simp, grind =] theorem mem_atomsList_iff {φ : Formula I P} {p : P} :
    p ∈ φ.atomsList ↔ p ∈ φ.atoms := by
  induction φ with
  | bot | var _ => simp
  | neg _ ih | box _ _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

end MultiModal.Formula

/-! ### The Heifetz–Meier–Schipper Proof System $\Lambda_{\mathrm{HMS}}$ -/

namespace Unawareness

/-- Hilbert-style proof predicate for the Heifetz–Meier–Schipper logic $\Lambda_{\mathrm{HMS}}$ of
interactive unawareness over agent set `Ag` and propositional variables `At`. -/
inductive HmsProof (Ag : Type u) (At : Type v) : MultiModal.Formula Ag At → Prop
  /-- Every substitution instance of a classical propositional tautology is provable. -/
  | tautology {φ : MultiModal.Formula Ag At} : φ.IsPropositionalTautology → HmsProof Ag At φ
  /-- Symmetry of awareness under negation: $A_a \neg \varphi \leftrightarrow A_a \varphi$. -/
  | aware_neg (a : Ag) (φ : MultiModal.Formula Ag At) :
      HmsProof Ag At (((φ.neg).aware a).iff (φ.aware a))
  /-- Awareness conjunction:
  $A_a(\varphi \land \psi) \leftrightarrow (A_a \varphi \land A_a \psi)$. -/
  | aware_and (a : Ag) (φ ψ : MultiModal.Formula Ag At) :
      HmsProof Ag At (((φ.and ψ).aware a).iff ((φ.aware a).and (ψ.aware a)))
  /-- Awareness knowledge reflection across agents:
  $A_a \varphi \leftrightarrow A_a \Box_b \varphi$. -/
  | aware_box (a b : Ag) (φ : MultiModal.Formula Ag At) :
      HmsProof Ag At ((φ.aware a).iff ((MultiModal.Formula.box b φ).aware a))
  /-- Truthfulness of knowledge: $\Box_a \varphi \to \varphi$. -/
  | axiomT (a : Ag) (φ : MultiModal.Formula Ag At) :
      HmsProof Ag At ((MultiModal.Formula.box a φ).imp φ)
  /-- Positive introspection of knowledge: $\Box_a \varphi \to \Box_a \Box_a \varphi$. -/
  | axiomFour (a : Ag) (φ : MultiModal.Formula Ag At) :
      HmsProof Ag At ((MultiModal.Formula.box a φ).imp (.box a (.box a φ)))
  /-- Modus ponens. -/
  | mp {φ ψ : MultiModal.Formula Ag At} :
      HmsProof Ag At (φ.imp ψ) → HmsProof Ag At φ → HmsProof Ag At ψ
  /-- Restricted RK-inference for $n \ge 0$: if $\mathrm{At}(\varphi) \subseteq
  \bigcup_{\psi \in l} \mathrm{At}(\psi)$ and $\bigwedge l \to \varphi$ is provable, then
  $\bigwedge_{\psi \in l} \Box_a \psi \to \Box_a \varphi$ is provable. -/
  | rk (a : Ag) (l : List (MultiModal.Formula Ag At)) (φ : MultiModal.Formula Ag At) :
      φ.atoms ⊆ (⋃ ψ ∈ l, ψ.atoms) → HmsProof Ag At ((MultiModal.Formula.conjList l).imp φ) →
      HmsProof Ag At ((MultiModal.Formula.conjList (l.map (.box a))).imp (.box a φ))

/-- The set $\Lambda_{\mathrm{HMS}}$ of formulas provable in `HmsProof Ag At`. -/
def hmsLogic (Ag : Type u) (At : Type v) : Set (MultiModal.Formula Ag At) :=
  { φ | HmsProof Ag At φ }

theorem hmsLogic_def (Ag : Type u) (At : Type v) :
    hmsLogic Ag At = { φ | HmsProof Ag At φ } := by rfl

@[simp, grind =] theorem mem_hmsLogic_iff {Ag : Type u} {At : Type v}
    {φ : MultiModal.Formula Ag At} : φ ∈ hmsLogic Ag At ↔ HmsProof Ag At φ := by rfl

section SyntacticTheorems

open MultiModal

variable {Ag : Type u} {At : Type v}

private lemma taut_mem {φ : Formula Ag At} (h : φ.IsPropositionalTautology) :
    φ ∈ hmsLogic Ag At := HmsProof.tautology h

private lemma mp_mem {φ ψ : Formula Ag At} (himp : φ.imp ψ ∈ hmsLogic Ag At)
    (hφ : φ ∈ hmsLogic Ag At) : ψ ∈ hmsLogic Ag At := HmsProof.mp himp hφ

private lemma imp_trans_mem {φ ψ χ : Formula Ag At} (h₁ : φ.imp ψ ∈ hmsLogic Ag At)
    (h₂ : ψ.imp χ ∈ hmsLogic Ag At) : φ.imp χ ∈ hmsLogic Ag At :=
  mp_mem (mp_mem (taut_mem fun v ↦ by
    simp only [Formula.propEval_imp]; exact fun ha hb hc ↦ hb (ha hc)) h₁) h₂

private lemma iff_left_mem {φ ψ : Formula Ag At} (h : φ.iff ψ ∈ hmsLogic Ag At) :
    φ.imp ψ ∈ hmsLogic Ag At :=
  mp_mem (taut_mem fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_iff]; exact Iff.mp) h

private lemma iff_right_mem {φ ψ : Formula Ag At} (h : φ.iff ψ ∈ hmsLogic Ag At) :
    ψ.imp φ ∈ hmsLogic Ag At :=
  mp_mem (taut_mem fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_iff]; exact Iff.mpr) h

private lemma iff_symm_mem {φ ψ : Formula Ag At} (h : φ.iff ψ ∈ hmsLogic Ag At) :
    ψ.iff φ ∈ hmsLogic Ag At :=
  mp_mem (taut_mem fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_iff]; exact Iff.symm) h

private lemma iff_trans_mem {φ ψ χ : Formula Ag At} (h₁ : φ.iff ψ ∈ hmsLogic Ag At)
    (h₂ : ψ.iff χ ∈ hmsLogic Ag At) : φ.iff χ ∈ hmsLogic Ag At :=
  mp_mem (mp_mem (taut_mem fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_iff]; exact Iff.trans) h₁) h₂

private lemma rk_singleton_mem (a : Ag) {ψ φ : Formula Ag At} (hatoms : φ.atoms ⊆ ψ.atoms)
    (himp : ψ.imp φ ∈ hmsLogic Ag At) : (Formula.box a ψ).imp (.box a φ) ∈ hmsLogic Ag At := by
  have hprem : (Formula.conjList [ψ]).imp φ ∈ hmsLogic Ag At :=
    mp_mem (taut_mem fun v ↦ by
      simp only [Formula.conjList_cons, Formula.conjList_nil, Formula.propEval_imp,
        Formula.propEval_and]; exact fun h h' ↦ h h'.1) himp
  refine mp_mem (taut_mem fun v ↦ ?_) (HmsProof.rk a [ψ] φ (by simpa using hatoms) hprem)
  simp only [List.map_cons, List.map_nil, Formula.conjList_cons, Formula.conjList_nil,
    Formula.propEval_imp, Formula.propEval_and, Formula.propEval_top]
  exact fun h hb ↦ h ⟨hb, trivial⟩

private lemma conjList_append_iff_taut (l₁ l₂ : List (Formula Ag At)) :
    ((Formula.conjList (l₁ ++ l₂)).iff
      ((Formula.conjList l₁).and (Formula.conjList l₂))).IsPropositionalTautology := by
  intro v; induction l₁ with
  | nil =>
    simp only [List.nil_append, Formula.conjList_nil, Formula.propEval_iff, Formula.propEval_and,
      Formula.propEval_top]; exact ⟨fun h ↦ ⟨trivial, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | cons x tl ih =>
    simp only [List.cons_append, Formula.conjList_cons, Formula.propEval_iff,
      Formula.propEval_and] at ih ⊢
    exact ⟨fun ⟨hx, htl⟩ ↦ let ⟨h₁, h₂⟩ := ih.mp htl; ⟨⟨hx, h₁⟩, h₂⟩,
      fun ⟨⟨hx, h₁⟩, h₂⟩ ↦ ⟨hx, ih.mpr ⟨h₁, h₂⟩⟩⟩

/-- Verum $\top$ is a theorem of $\Lambda_{\mathrm{HMS}}$. -/
theorem top_mem_hmsLogic : (Formula.top : Formula Ag At) ∈ hmsLogic Ag At :=
  taut_mem fun v ↦ (Formula.propEval_top v).mpr trivial

/-- Knowledge of $\top$: $\Box_a \top \in \Lambda_{\mathrm{HMS}}$ via $n = 0$ RK-inference. -/
theorem box_top_mem_hmsLogic (a : Ag) : (Formula.box a .top : Formula Ag At) ∈ hmsLogic Ag At :=
  mp_mem (HmsProof.rk a [] .top (by simp)
    (taut_mem fun v ↦ by simp only [Formula.propEval_imp]; exact id)) top_mem_hmsLogic

/-- Distribution axiom $\mathrm{K}_a(\varphi, \psi) \in \Lambda_{\mathrm{HMS}}$ via $n = 2$
RK-inference. -/
theorem axiomK_mem_hmsLogic (a : Ag) (φ ψ : Formula Ag At) :
    Formula.axiomK a φ ψ ∈ hmsLogic Ag At := by
  have hsub : ψ.atoms ⊆ ⋃ χ ∈ ([φ, φ.imp ψ] : List _), χ.atoms := fun p hp ↦ by simp [hp]
  have hprem : (Formula.conjList [φ, φ.imp ψ]).imp ψ ∈ hmsLogic Ag At := taut_mem fun v ↦ by
    simp only [Formula.conjList_cons, Formula.conjList_nil, Formula.propEval_imp,
      Formula.propEval_and]; exact fun ⟨hφ, himp, _⟩ ↦ himp hφ
  rw [Formula.axiomK_def]
  refine mp_mem (taut_mem fun v ↦ ?_) (HmsProof.rk a [φ, φ.imp ψ] ψ hsub hprem)
  simp only [List.map_cons, List.map_nil, Formula.conjList_cons, Formula.conjList_nil,
    Formula.propEval_imp, Formula.propEval_and, Formula.propEval_top]
  exact fun h h₁ h₂ ↦ h ⟨h₂, h₁, trivial⟩

/-- Every agent is aware of $\top$: $A_a \top \in \Lambda_{\mathrm{HMS}}$. -/
theorem aware_top_mem_hmsLogic (a : Ag) :
    (Formula.top.aware a : Formula Ag At) ∈ hmsLogic Ag At := by
  rw [Formula.aware_def]
  exact mp_mem (taut_mem fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_or]; exact Or.inl) (box_top_mem_hmsLogic a)

/-- Every agent is aware of $\bot$: $A_a \bot \in \Lambda_{\mathrm{HMS}}$. -/
theorem aware_bot_mem_hmsLogic (a : Ag) :
    (Formula.bot.aware a : Formula Ag At) ∈ hmsLogic Ag At :=
  mp_mem (iff_left_mem (HmsProof.aware_neg a .bot)) (Formula.top_def ▸ aware_top_mem_hmsLogic a)

/-- Weakened negative introspection:
$\Box_a \neg \Box_a \neg \Box_a \varphi \to A_a \varphi \in \Lambda_{\mathrm{HMS}}$. -/
theorem weak_neg_introspection_mem_hmsLogic (a : Ag) (φ : Formula Ag At) :
    ((Formula.box a (.neg (.box a (.neg (.box a φ))))).imp (φ.aware a)) ∈ hmsLogic Ag At := by
  let ψ : Formula Ag At := .neg (.box a (.neg (.box a φ)))
  have h₀ : (Formula.box a ψ).imp (ψ.aware a) ∈ hmsLogic Ag At := by
    rw [Formula.aware_def]
    exact taut_mem fun v ↦ by simp only [Formula.propEval_imp, Formula.propEval_or]; exact Or.inl
  exact imp_trans_mem h₀ (iff_left_mem (iff_trans_mem (iff_trans_mem (iff_trans_mem
    (HmsProof.aware_neg a _) (iff_symm_mem (HmsProof.aware_box a a _)))
    (HmsProof.aware_neg a _)) (iff_symm_mem (HmsProof.aware_box a a φ))))

/-- Contrapositive unawareness introspection:
$U_a \varphi \to \neg \Box_a \neg \Box_a \neg \Box_a \varphi \in \Lambda_{\mathrm{HMS}}$. -/
theorem unaware_imp_neg_box_mem_hmsLogic (a : Ag) (φ : Formula Ag At) :
    ((φ.unaware a).imp (.neg (.box a (.neg (.box a (.neg (.box a φ))))))) ∈ hmsLogic Ag At := by
  rw [Formula.unaware_def]
  refine mp_mem (taut_mem fun v ↦ ?_) (weak_neg_introspection_mem_hmsLogic a φ)
  simp only [Formula.propEval_imp, Formula.propEval_neg]; exact fun h hn hb ↦ hn (h hb)

/-- Positive introspection of awareness:
$A_a \varphi \to \Box_a A_a \varphi \in \Lambda_{\mathrm{HMS}}$. -/
theorem aware_imp_box_aware_mem_hmsLogic (a : Ag) (φ : Formula Ag At) :
    ((φ.aware a).imp (.box a (φ.aware a))) ∈ hmsLogic Ag At := by
  have hb₁ : (Formula.box a φ).imp (.box a (φ.aware a)) ∈ hmsLogic Ag At :=
    imp_trans_mem (HmsProof.axiomFour a φ) (rk_singleton_mem a (φ := φ.aware a) (by simp) (by
      rw [Formula.aware_def]; exact taut_mem fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_or]; exact Or.inl))
  have hb₂ : (Formula.box a (.neg (.box a φ))).imp (.box a (φ.aware a)) ∈ hmsLogic Ag At :=
    imp_trans_mem (HmsProof.axiomFour a (.neg (.box a φ)))
      (rk_singleton_mem a (φ := φ.aware a) (by simp) (by
        rw [Formula.aware_def]; exact taut_mem fun v ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_or]; exact Or.inr))
  refine mp_mem (mp_mem (taut_mem fun v ↦ ?_) hb₁) hb₂
  simp only [Formula.propEval_imp]; intro h₁ h₂ hor
  rw [Formula.aware_def, Formula.propEval_or] at hor; exact hor.elim h₁ h₂

/-- Propositional determination of awareness: $A_a \varphi$ is provably equivalent in
$\Lambda_{\mathrm{HMS}}$ to the conjunction of atomic awareness formulas $A_a p$ across
$p \in \varphi.\mathrm{atomsList}$. -/
theorem aware_iff_conjList_aware_var_mem_hmsLogic (a : Ag) (φ : Formula Ag At) :
    ((φ.aware a).iff
      (Formula.conjList (φ.atomsList.map fun p ↦ (Formula.var p).aware a))) ∈ hmsLogic Ag At := by
  induction φ with
  | bot =>
    simp only [Formula.atomsList_bot, List.map_nil, Formula.conjList_nil]
    refine mp_mem (mp_mem (taut_mem fun v ↦ ?_) (aware_bot_mem_hmsLogic a)) top_mem_hmsLogic
    simp only [Formula.propEval_imp, Formula.propEval_iff]
    exact fun ha ht ↦ ⟨fun _ ↦ ht, fun _ ↦ ha⟩
  | var p =>
    simp only [Formula.atomsList_var, List.map_cons, List.map_nil, Formula.conjList_cons,
      Formula.conjList_nil]
    exact taut_mem fun v ↦ by
      simp only [Formula.propEval_iff, Formula.propEval_and, Formula.propEval_top]
      exact ⟨fun h ↦ ⟨h, trivial⟩, And.left⟩
  | neg ψ ih => exact iff_trans_mem (HmsProof.aware_neg a ψ) ih
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [Formula.atomsList_and, List.map_append]
    have hmid : (((ψ₁.aware a).and (ψ₂.aware a)).iff
        ((Formula.conjList (ψ₁.atomsList.map fun p ↦ (Formula.var p).aware a)).and
          (Formula.conjList (ψ₂.atomsList.map fun p ↦ (Formula.var p).aware a)))) ∈
        hmsLogic Ag At := by
      refine mp_mem (mp_mem (taut_mem fun v ↦ ?_) ih₁) ih₂
      simp only [Formula.propEval_imp, Formula.propEval_iff, Formula.propEval_and]
      exact fun e₁ e₂ ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ⟨e₁.mp h₁, e₂.mp h₂⟩,
        fun ⟨h₁, h₂⟩ ↦ ⟨e₁.mpr h₁, e₂.mpr h₂⟩⟩
    exact iff_trans_mem (iff_trans_mem (HmsProof.aware_and a ψ₁ ψ₂) hmid)
      (iff_symm_mem (taut_mem (conjList_append_iff_taut _ _)))
  | box b ψ ih => exact iff_trans_mem (iff_symm_mem (HmsProof.aware_box a b ψ)) ih

/-- Atomic awareness implies knowledge of atomic excluded middle:
$A_a p \to \Box_a(p \lor \neg p) \in \Lambda_{\mathrm{HMS}}$. -/
theorem aware_var_imp_box_em_mem_hmsLogic (a : Ag) (p : At) :
    (((Formula.var p).aware a).imp (.box a ((Formula.var p).or (.neg (.var p))))) ∈
      hmsLogic Ag At := by
  let em : Formula Ag At := (Formula.var p).or (.neg (.var p))
  have hem : ∀ ψ : Formula Ag At, ψ.imp em ∈ hmsLogic Ag At := fun _ ↦ taut_mem fun v ↦ by
    simp only [em, Formula.propEval_imp, Formula.propEval_or, Formula.propEval_neg]
    exact fun _ ↦ Classical.em _
  have hb₁ := rk_singleton_mem a (by simp [em]) (hem (.var p))
  have hb₂ := rk_singleton_mem a (by simp [em]) (hem (.neg (.box a (.var p))))
  rw [Formula.aware_def]; refine mp_mem (mp_mem (taut_mem fun v ↦ ?_) hb₁) hb₂
  simp only [Formula.propEval_imp, Formula.propEval_or]; exact fun h₁ h₂ hor ↦ hor.elim h₁ h₂

private lemma conjList_aware_imp_box_em_mem (a : Ag) (l : List At) :
    ((Formula.conjList (l.map fun p ↦ (Formula.var p).aware a)).imp
      (Formula.conjList (l.map fun p ↦ .box a ((Formula.var p).or (.neg (.var p)))))) ∈
      hmsLogic Ag At := by
  induction l with
  | nil => exact taut_mem fun v ↦ by simp only [Formula.propEval_imp]; exact id
  | cons p tl ih =>
    simp only [List.map_cons, Formula.conjList_cons]
    refine mp_mem (mp_mem (taut_mem fun v ↦ ?_) (aware_var_imp_box_em_mem_hmsLogic a p)) ih
    simp only [Formula.propEval_imp, Formula.propEval_and]
    exact fun hp htl ⟨h₁, h₂⟩ ↦ ⟨hp h₁, htl h₂⟩

/-- Awareness-restricted necessitation: whenever $\varphi \in \Lambda_{\mathrm{HMS}}$,
$A_a \varphi \to \Box_a \varphi \in \Lambda_{\mathrm{HMS}}$. -/
theorem aware_imp_box_of_mem_hmsLogic (a : Ag) {φ : Formula Ag At} (hφ : φ ∈ hmsLogic Ag At) :
    ((φ.aware a).imp (.box a φ)) ∈ hmsLogic Ag At := by
  let emList : List (Formula Ag At) := φ.atomsList.map fun p ↦ (Formula.var p).or (.neg (.var p))
  have hsub : φ.atoms ⊆ ⋃ ψ ∈ emList, ψ.atoms := fun p hp ↦
    Set.mem_iUnion₂.mpr ⟨_, List.mem_map.mpr ⟨p, Formula.mem_atomsList_iff.mpr hp, rfl⟩, by simp⟩
  have hprem : (Formula.conjList emList).imp φ ∈ hmsLogic Ag At :=
    mp_mem (taut_mem fun v ↦ by simp only [Formula.propEval_imp]; exact fun h _ ↦ h) hφ
  have hrk : (Formula.conjList
      (φ.atomsList.map fun p ↦ .box a ((Formula.var p).or (.neg (.var p))))).imp (.box a φ) ∈
      hmsLogic Ag At := by
    simpa [emList, List.map_map, Function.comp_def] using HmsProof.rk a emList φ hsub hprem
  exact imp_trans_mem (iff_left_mem (aware_iff_conjList_aware_var_mem_hmsLogic a φ))
    (imp_trans_mem (conjList_aware_imp_box_em_mem a φ.atomsList) hrk)

end SyntacticTheorems

/-! ### Syntactic Derivability, Consistency, Entailment, and Soundness -/

/-- Finitary syntactic derivability $\Gamma \vdash_{\mathrm{HMS}} \varphi$ in
$\Lambda_{\mathrm{HMS}}$. -/
def HmsDerives {Ag : Type u} {At : Type v} (Γ : Set (MultiModal.Formula Ag At))
    (φ : MultiModal.Formula Ag At) : Prop :=
  ∃ l : List (MultiModal.Formula Ag At),
    (∀ ψ ∈ l, ψ ∈ Γ) ∧ (MultiModal.Formula.conjList l).imp φ ∈ hmsLogic Ag At

theorem hmsDerives_def {Ag : Type u} {At : Type v} (Γ : Set (MultiModal.Formula Ag At))
    (φ : MultiModal.Formula Ag At) :
    HmsDerives Γ φ = ∃ l : List (MultiModal.Formula Ag At),
      (∀ ψ ∈ l, ψ ∈ Γ) ∧ (MultiModal.Formula.conjList l).imp φ ∈ hmsLogic Ag At := by rfl

@[simp, grind =] theorem hmsDerives_iff {Ag : Type u} {At : Type v}
    {Γ : Set (MultiModal.Formula Ag At)} {φ : MultiModal.Formula Ag At} :
    HmsDerives Γ φ ↔ ∃ l : List (MultiModal.Formula Ag At),
      (∀ ψ ∈ l, ψ ∈ Γ) ∧ (MultiModal.Formula.conjList l).imp φ ∈ hmsLogic Ag At := by rfl

/-- Syntactic derivability is monotone with respect to premise-set inclusion. -/
theorem HmsDerives.mono {Ag : Type u} {At : Type v} {Γ₁ Γ₂ : Set (MultiModal.Formula Ag At)}
    {φ : MultiModal.Formula Ag At} (hsub : Γ₁ ⊆ Γ₂) (hd : HmsDerives Γ₁ φ) : HmsDerives Γ₂ φ :=
  let ⟨l, hl, himp⟩ := hd; ⟨l, fun ψ hψ ↦ hsub (hl ψ hψ), himp⟩

/-- Syntactic consistency $\Gamma \not\vdash_{\mathrm{HMS}} \bot$ of a premise set $\Gamma$. -/
def HmsConsistent {Ag : Type u} {At : Type v} (Γ : Set (MultiModal.Formula Ag At)) : Prop :=
  ¬ HmsDerives Γ .bot

theorem hmsConsistent_def {Ag : Type u} {At : Type v} (Γ : Set (MultiModal.Formula Ag At)) :
    HmsConsistent Γ = ¬ HmsDerives Γ .bot := by rfl

@[simp, grind =] theorem hmsConsistent_iff {Ag : Type u} {At : Type v}
    {Γ : Set (MultiModal.Formula Ag At)} : HmsConsistent Γ ↔ ¬ HmsDerives Γ .bot := by rfl

/-- Subsets of $\Lambda_{\mathrm{HMS}}$-consistent sets remain consistent. -/
theorem HmsConsistent.mono {Ag : Type u} {At : Type v} {Γ₁ Γ₂ : Set (MultiModal.Formula Ag At)}
    (hsub : Γ₁ ⊆ Γ₂) (hcon : HmsConsistent Γ₂) : HmsConsistent Γ₁ :=
  fun hd ↦ hcon (hd.mono hsub)

/-- Weak three-valued semantic consequence $\Gamma \models_{\mathrm{HMS}} \varphi$ across all
unawareness structures in universe `w`: whenever every premise in $\Gamma$ holds at $s$ and
$\varphi$ is defined at $s$, $\varphi$ holds at $s$. -/
def HmsEntails {Ag : Type u} {At : Type v} (Γ : Set (MultiModal.Formula Ag At))
    (φ : MultiModal.Formula Ag At) : Prop :=
  ∀ (M : Structure.{u, v, w} Ag At) (s : M.World),
    (∀ ψ ∈ Γ, M.Satisfies s ψ) → M.DefinedAt s φ → M.Satisfies s φ

theorem hmsEntails_def {Ag : Type u} {At : Type v} (Γ : Set (MultiModal.Formula Ag At))
    (φ : MultiModal.Formula Ag At) :
    HmsEntails.{u, v, w} Γ φ = ∀ (M : Structure.{u, v, w} Ag At) (s : M.World),
      (∀ ψ ∈ Γ, M.Satisfies s ψ) → M.DefinedAt s φ → M.Satisfies s φ := by rfl

@[simp, grind =] theorem hmsEntails_iff {Ag : Type u} {At : Type v}
    {Γ : Set (MultiModal.Formula Ag At)} {φ : MultiModal.Formula Ag At} :
    HmsEntails.{u, v, w} Γ φ ↔ ∀ (M : Structure.{u, v, w} Ag At) (s : M.World),
      (∀ ψ ∈ Γ, M.Satisfies s ψ) → M.DefinedAt s φ → M.Satisfies s φ := by rfl

section Soundness

open MultiModal

variable {Ag : Type u} {At : Type v}

private lemma satisfies_iff_propEval {M : Structure.{u, v, w} Ag At} {s : M.World}
    {φ : Formula Ag At} (hdef : φ.atoms ⊆ M.definedAtoms (M.spaceOf s : Set M.World)) :
    M.Satisfies s φ ↔ φ.propEval (fun θ ↦ M.Satisfies s θ) := by
  induction φ with
  | bot => simp
  | var _ | box _ _ => rfl
  | neg ψ ih =>
    rw [Formula.atoms_neg] at hdef
    rw [M.satisfies_neg, Formula.propEval_neg, ih hdef]; exact ⟨And.right, fun h ↦ ⟨hdef, h⟩⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rw [Formula.atoms_and, Set.union_subset_iff] at hdef
    rw [M.satisfies_and, Formula.propEval_and, ih₁ hdef.1, ih₂ hdef.2]

private lemma satisfies_imp_iff {M : Structure.{u, v, w} Ag At} {s : M.World}
    {φ ψ : Formula Ag At} (hdef : (φ.imp ψ).atoms ⊆ M.definedAtoms (M.spaceOf s : Set M.World)) :
    M.Satisfies s (φ.imp ψ) ↔ (M.Satisfies s φ → M.Satisfies s ψ) := by
  have hsub : φ.atoms ∪ ψ.atoms ⊆ M.definedAtoms (M.spaceOf s : Set M.World) := by
    rwa [Formula.atoms_imp] at hdef
  rw [satisfies_iff_propEval hdef, Formula.propEval_imp,
    ← satisfies_iff_propEval (Set.subset_union_left.trans hsub),
    ← satisfies_iff_propEval (Set.subset_union_right.trans hsub)]

private lemma satisfies_iff_iff {M : Structure.{u, v, w} Ag At} {s : M.World}
    {φ ψ : Formula Ag At} (hdef : (φ.iff ψ).atoms ⊆ M.definedAtoms (M.spaceOf s : Set M.World)) :
    M.Satisfies s (φ.iff ψ) ↔ (M.Satisfies s φ ↔ M.Satisfies s ψ) := by
  have hsub : φ.atoms ∪ ψ.atoms ⊆ M.definedAtoms (M.spaceOf s : Set M.World) := by
    rwa [Formula.atoms_iff] at hdef
  rw [satisfies_iff_propEval hdef, Formula.propEval_iff,
    ← satisfies_iff_propEval (Set.subset_union_left.trans hsub),
    ← satisfies_iff_propEval (Set.subset_union_right.trans hsub)]

private lemma satisfies_conjList_iff {M : Structure.{u, v, w} Ag At} {s : M.World}
    (l : List (Formula Ag At)) :
    M.Satisfies s (Formula.conjList l) ↔ ∀ ψ ∈ l, M.Satisfies s ψ := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Soundness of $\Lambda_{\mathrm{HMS}}$: every provable formula is valid across all unawareness
structures. -/
theorem hmsLogic_sound {φ : Formula Ag At} (hφ : φ ∈ hmsLogic Ag At) :
    ValidOnAll.{u, v, w} φ := by
  rw [validOnAll_iff]; intro M; induction hφ with
  | tautology htaut =>
    rw [M.validInStructure_iff]; intro s hdef
    exact (satisfies_iff_propEval (M.definedAt_iff_atoms_subset.mp hdef)).mpr
      (htaut fun θ ↦ M.Satisfies s θ)
  | aware_neg _ _ | aware_box _ _ _ =>
    rw [M.validInStructure_iff]; intro s hdef
    rw [satisfies_iff_iff (M.definedAt_iff_atoms_subset.mp hdef)]; simp
  | aware_and _ _ _ =>
    rw [M.validInStructure_iff]; intro s hdef
    rw [satisfies_iff_iff (M.definedAt_iff_atoms_subset.mp hdef)]; simp [Set.union_subset_iff]
  | axiomT a ψ =>
    rw [M.validInStructure_iff]; intro s hdef
    rw [satisfies_imp_iff (M.definedAt_iff_atoms_subset.mp hdef)]; intro hbox
    let w' := M.proj (M.possSpace_le_spaceOf a s) ⟨s, M.mem_spaceOf s⟩
    have hw' : M.Satisfies (w' : M.World) ψ :=
      (M.satisfies_box s a ψ).mp hbox w' (M.mem_poss_proj_self a s)
    have hψ_poss : ψ.atoms ⊆ M.definedAtoms (M.possSpace a s : Set M.World) := by
      simpa [w'] using M.atoms_subset_of_satisfies hw'
    exact (M.satisfies_proj_iff (M.possSpace_le_spaceOf a s) ⟨s, M.mem_spaceOf s⟩ hψ_poss).mp hw'
  | axiomFour a ψ =>
    rw [M.validInStructure_iff]; intro s hdef
    rw [satisfies_imp_iff (M.definedAt_iff_atoms_subset.mp hdef), M.satisfies_box]
    intro hbox; rw [M.satisfies_box]; intro w' hw'; rw [M.satisfies_box]; intro w'' hw''
    exact hbox w'' (M.stationarity a hw' ▸ hw'')
  | @mp ψ χ _ _ ih_imp ih_ψ =>
    rw [M.validInStructure_iff] at ih_imp ih_ψ ⊢; intro s hdef
    have hχ : χ.atoms ⊆ M.definedAtoms (M.spaceOf s : Set M.World) :=
      M.definedAt_iff_atoms_subset.mp hdef
    obtain ⟨u, hu⟩ := M.proj_surjective (le_top : M.spaceOf s ≤ ⊤) ⟨s, M.mem_spaceOf s⟩
    have hu_def : ∀ θ : Formula Ag At,
        θ.atoms ⊆ M.definedAtoms (M.spaceOf (u : M.World) : Set M.World) := fun _ ↦ by simp
    have hsat_ψ := ih_ψ u (M.definedAt_iff_atoms_subset.mpr (hu_def ψ))
    have hsat_imp := ih_imp u (M.definedAt_iff_atoms_subset.mpr (hu_def (ψ.imp χ)))
    have hsat_χ := (satisfies_imp_iff (hu_def (ψ.imp χ))).mp hsat_imp hsat_ψ
    have hproj := (M.satisfies_proj_iff (le_top : M.spaceOf s ≤ ⊤) u hχ).mpr hsat_χ
    rwa [hu] at hproj
  | rk a l ψ hatoms _ ih =>
    rw [M.validInStructure_iff] at ih ⊢; intro s hdef
    rw [satisfies_imp_iff (M.definedAt_iff_atoms_subset.mp hdef), satisfies_conjList_iff,
      M.satisfies_box]; intro hall w' hw'
    have hw'_l : ∀ χ ∈ l, M.Satisfies w' χ := fun χ hχ ↦
      (M.satisfies_box s a χ).mp (hall (.box a χ) (List.mem_map_of_mem hχ)) w' hw'
    have hl_sub : (⋃ χ ∈ l, χ.atoms) ⊆ M.definedAtoms (M.spaceOf w' : Set M.World) :=
      Set.iUnion₂_subset fun χ hχ ↦ M.atoms_subset_of_satisfies (hw'_l χ hχ)
    have himp_sub : ((Formula.conjList l).imp ψ).atoms ⊆
        M.definedAtoms (M.spaceOf w' : Set M.World) := by
      rw [Formula.atoms_imp, Formula.atoms_conjList]
      exact Set.union_subset hl_sub (hatoms.trans hl_sub)
    exact ((satisfies_imp_iff himp_sub).mp (ih w' (M.definedAt_iff_atoms_subset.mpr himp_sub)))
      ((satisfies_conjList_iff l).mpr hw'_l)

/-- Soundness of syntactic derivability with respect to three-valued semantic consequence. -/
theorem hmsDerives_sound {Γ : Set (Formula Ag At)} {φ : Formula Ag At} (h : HmsDerives Γ φ) :
    HmsEntails.{u, v, w} Γ φ := by
  rcases h with ⟨l, hl, himp⟩; intro M s hΓ hdef
  have hl_sub : (Formula.conjList l).atoms ⊆ M.definedAtoms (M.spaceOf s : Set M.World) := by
    rw [Formula.atoms_conjList]
    exact Set.iUnion₂_subset fun ψ hψ ↦ M.atoms_subset_of_satisfies (hΓ ψ (hl ψ hψ))
  have himp_sub : ((Formula.conjList l).imp φ).atoms ⊆
      M.definedAtoms (M.spaceOf s : Set M.World) := by
    rw [Formula.atoms_imp]; exact Set.union_subset hl_sub (M.definedAt_iff_atoms_subset.mp hdef)
  have hsat_imp := (M.validInStructure_iff.mp
    (validOnAll_iff.mp (hmsLogic_sound.{u, v, w} himp) M)) s
    (M.definedAt_iff_atoms_subset.mpr himp_sub)
  exact ((satisfies_imp_iff himp_sub).mp hsat_imp)
    ((satisfies_conjList_iff l).mpr fun ψ hψ ↦ hΓ ψ (hl ψ hψ))

private def trivEval : Formula Ag At → Bool
  | .bot => false | .var _ => true | .neg φ => !trivEval φ
  | .and φ ψ => trivEval φ && trivEval ψ | .box _ φ => trivEval φ

private lemma propEval_trivEval (φ : Formula Ag At) :
    φ.propEval (fun θ ↦ trivEval θ = true) ↔ trivEval φ = true := by
  induction φ with
  | bot => simp [trivEval]
  | var _ | box _ _ => rfl
  | neg _ ih => simp [trivEval, ih]
  | and _ _ ih₁ ih₂ => simp [trivEval, ih₁, ih₂]

private lemma trivEval_conjList_map_box (a : Ag) (l : List (Formula Ag At)) :
    trivEval (Formula.conjList (l.map (.box a))) = trivEval (Formula.conjList l) := by
  induction l with | nil => rfl | cons _ _ ih => simp [Formula.conjList_cons, trivEval, ih]

private lemma trivEval_eq_true_of_mem_hmsLogic {φ : Formula Ag At} (hφ : φ ∈ hmsLogic Ag At) :
    trivEval φ = true := by
  induction hφ with
  | tautology htaut => exact (propEval_trivEval _).mp (htaut _)
  | aware_neg _ _ | aware_box _ _ _ =>
    rw [← propEval_trivEval]; simp [Formula.aware_def, trivEval]
  | aware_and _ ψ₁ ψ₂ =>
    rw [← propEval_trivEval]
    simp only [Formula.propEval_iff, Formula.propEval_and, Formula.aware_def, Formula.propEval_or,
      Formula.propEval_box, trivEval]
    cases trivEval ψ₁ <;> cases trivEval ψ₂ <;> simp
  | axiomT _ _ | axiomFour _ _ => rw [← propEval_trivEval]; simp [trivEval, propEval_trivEval]
  | mp _ _ ih_imp ih_φ =>
    rw [← propEval_trivEval, Formula.propEval_imp, propEval_trivEval, propEval_trivEval] at ih_imp
    exact ih_imp ih_φ
  | rk _ _ _ _ _ ih =>
    rw [← propEval_trivEval, Formula.propEval_imp, propEval_trivEval, propEval_trivEval] at ih ⊢
    rwa [trivEval_conjList_map_box]

/-- Consistency of $\Lambda_{\mathrm{HMS}}$: $\bot \notin \Lambda_{\mathrm{HMS}}$ for all agent
and variable types `Ag` and `At`. -/
theorem bot_notMem_hmsLogic (Ag : Type u) (At : Type v) :
    (Formula.bot : Formula Ag At) ∉ hmsLogic Ag At := fun h ↦ by
  have ht := trivEval_eq_true_of_mem_hmsLogic h; simp [trivEval] at ht

/-- The empty premise set is $\Lambda_{\mathrm{HMS}}$-consistent for all `Ag` and `At`. -/
theorem hmsConsistent_empty (Ag : Type u) (At : Type v) :
    HmsConsistent (∅ : Set (Formula Ag At)) := by
  rintro ⟨l, hl, himp⟩; cases l with
  | nil => exact bot_notMem_hmsLogic Ag At (mp_mem himp top_mem_hmsLogic)
  | cons ψ _ => exact hl ψ List.mem_cons_self

/-- Failure of unrestricted necessitation in $\Lambda_{\mathrm{HMS}}$: although $p \lor \neg p$ is
a theorem of $\Lambda_{\mathrm{HMS}}$, $\Box_a(p \lor \neg p) \notin \Lambda_{\mathrm{HMS}}$. -/
theorem box_em_notMem_hmsLogic (a : Ag) (p : At) :
    Formula.box a ((Formula.var p).or (.neg (.var p))) ∉ hmsLogic Ag At := by
  intro hmem
  obtain ⟨M, _, w₁, _, _, _, _, _, _, _, _, hunw, _, _, _⟩ :=
    exists_twoSpace_unaware_structure.{u, v, 0} a p
  have hunw' := (M.satisfies_unaware w₁ a (.var p)).mp hunw
  rw [Formula.atoms_var] at hunw'
  let θ : Formula Ag At := .box a ((Formula.var p).or (.neg (.var p)))
  have hdef : M.DefinedAt w₁ θ := M.definedAt_iff_atoms_subset.mpr (by simpa [θ] using hunw'.1)
  have hsat := (M.validInStructure_iff.mp (validOnAll_iff.mp (hmsLogic_sound.{u, v, 0} hmem) M))
    w₁ hdef
  obtain ⟨u, hu⟩ := M.poss_nonempty a w₁
  have hu_atoms := M.atoms_subset_of_satisfies ((M.satisfies_box w₁ a _).mp hsat u hu)
  rw [M.spaceOf_eq_iff.mpr (M.poss_subset_possSpace a w₁ hu)] at hu_atoms
  exact hunw'.2 (by simpa using hu_atoms)

end Soundness

/-! ### Restricted Sublanguages and Restricted Maximal Consistent Sets -/

/-- Restricted sublanguage $\mathcal{L}_X := \{\varphi \mid \mathrm{At}(\varphi) \subseteq X\}$ of
formulas whose propositional atoms belong to `X`. -/
def subLang {Ag : Type u} {At : Type v} (X : Set At) : Set (MultiModal.Formula Ag At) :=
  { φ | φ.atoms ⊆ X }

theorem subLang_def {Ag : Type u} {At : Type v} (X : Set At) :
    (subLang X : Set (MultiModal.Formula Ag At)) = { φ | φ.atoms ⊆ X } := by rfl

@[simp, grind =] theorem mem_subLang_iff {Ag : Type u} {At : Type v} {X : Set At}
    {φ : MultiModal.Formula Ag At} : φ ∈ subLang X ↔ φ.atoms ⊆ X := by rfl

/-- Monotonicity of `subLang` with respect to vocabulary inclusion. -/
theorem subLang_mono {Ag : Type u} {At : Type v} {X Y : Set At} (h : X ⊆ Y) :
    (subLang X : Set (MultiModal.Formula Ag At)) ⊆ subLang Y := fun _ hφ ↦ hφ.trans h

/-- Over the full atom set `Set.univ`, `subLang Set.univ` is the entire formula language. -/
@[simp, grind =] theorem subLang_univ (Ag : Type u) (At : Type v) :
    (subLang (Set.univ : Set At) : Set (MultiModal.Formula Ag At)) = Set.univ := by ext φ; simp

/-- A set $\Gamma$ of formulas is a *restricted maximal consistent set* over vocabulary $X$ if
$\Gamma \subseteq \mathcal{L}_X$, $\Gamma$ is $\Lambda_{\mathrm{HMS}}$-consistent, and each
$\varphi \in \mathcal{L}_X$ satisfies $\varphi \in \Gamma$ or $\neg \varphi \in \Gamma$. -/
def IsRestrictedMCS {Ag : Type u} {At : Type v} (X : Set At)
    (Γ : Set (MultiModal.Formula Ag At)) : Prop :=
  Γ ⊆ subLang X ∧ HmsConsistent Γ ∧ ∀ φ ∈ subLang X, φ ∈ Γ ∨ φ.neg ∈ Γ

theorem isRestrictedMCS_def {Ag : Type u} {At : Type v} (X : Set At)
    (Γ : Set (MultiModal.Formula Ag At)) :
    IsRestrictedMCS X Γ =
      (Γ ⊆ subLang X ∧ HmsConsistent Γ ∧ ∀ φ ∈ subLang X, φ ∈ Γ ∨ φ.neg ∈ Γ) := by rfl

@[simp, grind =] theorem isRestrictedMCS_iff {Ag : Type u} {At : Type v} {X : Set At}
    {Γ : Set (MultiModal.Formula Ag At)} :
    IsRestrictedMCS X Γ ↔
      Γ ⊆ subLang X ∧ HmsConsistent Γ ∧ ∀ φ ∈ subLang X, φ ∈ Γ ∨ φ.neg ∈ Γ := by rfl

section RestrictedMCS

open MultiModal

variable {Ag : Type u} {At : Type v}

private lemma hmsDerives_of_mem {Γ : Set (Formula Ag At)} {φ : Formula Ag At} (hφ : φ ∈ Γ) :
    HmsDerives Γ φ :=
  ⟨[φ], fun ψ hψ ↦ (List.mem_singleton.mp hψ) ▸ hφ, taut_mem fun v ↦ by
    simp only [Formula.conjList_cons, Formula.conjList_nil, Formula.propEval_imp,
      Formula.propEval_and]; exact And.left⟩

private lemma hmsDerives_of_mem_hmsLogic (Γ : Set (Formula Ag At)) {φ : Formula Ag At}
    (hφ : φ ∈ hmsLogic Ag At) : HmsDerives Γ φ :=
  ⟨[], by simp, mp_mem (taut_mem fun v ↦ by
    simp only [Formula.conjList_nil, Formula.propEval_imp]; exact fun h _ ↦ h) hφ⟩

private lemma hmsDerives_mp {Γ : Set (Formula Ag At)} {φ ψ : Formula Ag At}
    (himp : HmsDerives Γ (φ.imp ψ)) (hφ : HmsDerives Γ φ) : HmsDerives Γ ψ := by
  rcases himp with ⟨l₁, hl₁, h₁⟩; rcases hφ with ⟨l₂, hl₂, h₂⟩
  refine ⟨l₁ ++ l₂, fun χ hχ ↦ (List.mem_append.mp hχ).elim (hl₁ χ) (hl₂ χ), ?_⟩
  have hcomb : ((Formula.conjList l₁).imp (φ.imp ψ)).imp (((Formula.conjList l₂).imp φ).imp
      (((Formula.conjList (l₁ ++ l₂)).iff
        ((Formula.conjList l₁).and (Formula.conjList l₂))).imp
      ((Formula.conjList (l₁ ++ l₂)).imp ψ))) ∈ hmsLogic Ag At :=
    taut_mem fun v ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_iff, Formula.propEval_and]
      exact fun ha hb hc hd ↦ let ⟨d₁, d₂⟩ := hc.mp hd; ha d₁ (hb d₂)
  exact mp_mem (mp_mem (mp_mem hcomb h₁) h₂) (taut_mem (conjList_append_iff_taut l₁ l₂))

private lemma imp_neg_imp_bot_mem (φ : Formula Ag At) :
    (φ.imp (φ.neg.imp .bot)) ∈ hmsLogic Ag At :=
  taut_mem fun v ↦ by
    simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_bot]
    exact fun h hn ↦ hn h

private lemma exists_partition_union {A B : Set (Formula Ag At)} (l : List (Formula Ag At))
    (hl : ∀ ψ ∈ l, ψ ∈ A ∪ B) :
    ∃ lA lB : List (Formula Ag At), (∀ ψ ∈ lA, ψ ∈ A) ∧ (∀ ψ ∈ lB, ψ ∈ B) ∧
      (((Formula.conjList lA).and (Formula.conjList lB)).imp
        (Formula.conjList l)).IsPropositionalTautology := by
  induction l with
  | nil => exact ⟨[], [], by simp, by simp, fun v ↦ by simp⟩
  | cons x tl ih =>
    obtain ⟨lA, lB, hA, hB, ht⟩ := ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem _ hψ)
    rcases hl x List.mem_cons_self with hxA | hxB
    · refine ⟨x :: lA, lB, fun ψ hψ ↦ (List.mem_cons.mp hψ).elim (· ▸ hxA) (hA ψ), hB, fun v ↦ ?_⟩
      simp only [Formula.conjList_cons, Formula.propEval_imp, Formula.propEval_and]
      exact fun ⟨⟨hx, h₁⟩, h₂⟩ ↦ ⟨hx, (Formula.propEval_imp v _ _).mp (ht v) ⟨h₁, h₂⟩⟩
    · refine ⟨lA, x :: lB, hA, fun ψ hψ ↦ (List.mem_cons.mp hψ).elim (· ▸ hxB) (hB ψ), fun v ↦ ?_⟩
      simp only [Formula.conjList_cons, Formula.propEval_imp, Formula.propEval_and]
      exact fun ⟨h₁, hx, h₂⟩ ↦ ⟨hx, (Formula.propEval_imp v _ _).mp (ht v) ⟨h₁, h₂⟩⟩

private lemma imp_conjList_of_forall_eq (φ : Formula Ag At) (l : List (Formula Ag At))
    (hl : ∀ ψ ∈ l, ψ = φ) : (φ.imp (Formula.conjList l)).IsPropositionalTautology := by
  intro v; induction l with
  | nil => simp
  | cons x tl ih =>
    have hx : x = φ := hl x List.mem_cons_self; subst hx
    simp only [Formula.conjList_cons, Formula.propEval_imp, Formula.propEval_and]
    exact fun hφ ↦ ⟨hφ, (Formula.propEval_imp v _ _).mp
      (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem _ hψ)) hφ⟩

private lemma not_hmsConsistent_insert_iff {Γ : Set (Formula Ag At)} {φ : Formula Ag At} :
    ¬ HmsConsistent (insert φ Γ) ↔ HmsDerives Γ φ.neg := by
  rw [hmsConsistent_iff, not_not]
  refine ⟨fun ⟨l, hl, hbot⟩ ↦ ?_, fun ⟨l, hl, hneg⟩ ↦ ?_⟩
  · obtain ⟨lA, lB, hA, hB, ht⟩ := exists_partition_union (A := {φ}) (B := Γ) l hl
    have hφA := imp_conjList_of_forall_eq φ lA fun ψ hψ ↦ Set.mem_singleton_iff.mp (hA ψ hψ)
    refine ⟨lB, hB, ?_⟩
    have hcomb : ((φ.imp (Formula.conjList lA)).imp
        ((((Formula.conjList lA).and (Formula.conjList lB)).imp (Formula.conjList l)).imp
          (((Formula.conjList l).imp .bot).imp ((Formula.conjList lB).imp φ.neg)))) ∈
        hmsLogic Ag At :=
      taut_mem fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_and, Formula.propEval_neg,
          Formula.propEval_bot]; exact fun h₁ h₂ h₃ hb hφ ↦ h₃ (h₂ ⟨h₁ hφ, hb⟩)
    exact mp_mem (mp_mem (mp_mem hcomb (taut_mem hφA)) (taut_mem ht)) hbot
  · refine ⟨φ :: l, fun ψ hψ ↦ (List.mem_cons.mp hψ).elim
      (fun e ↦ e ▸ Set.mem_insert φ Γ) (fun ht ↦ Set.mem_insert_of_mem φ (hl ψ ht)), ?_⟩
    refine mp_mem (taut_mem fun v ↦ ?_) hneg
    simp only [Formula.conjList_cons, Formula.propEval_imp, Formula.propEval_and,
      Formula.propEval_neg, Formula.propEval_bot]; exact fun hn ⟨hφ, hl'⟩ ↦ hn hl' hφ

namespace IsRestrictedMCS

/-- Vocabulary containment $\Gamma \subseteq \mathcal{L}_X$ of a restricted MCS. -/
theorem subset_subLang {X : Set At} {Γ : Set (Formula Ag At)} (hΓ : IsRestrictedMCS X Γ) :
    Γ ⊆ subLang X := hΓ.1

/-- Consistency of a restricted MCS. -/
theorem hmsConsistent {X : Set At} {Γ : Set (Formula Ag At)} (hΓ : IsRestrictedMCS X Γ) :
    HmsConsistent Γ := hΓ.2.1

/-- Negation-completeness of a restricted MCS within `subLang X`. -/
theorem mem_or_neg_mem {X : Set At} {Γ : Set (Formula Ag At)} (hΓ : IsRestrictedMCS X Γ)
    {φ : Formula Ag At} (hφ : φ ∈ subLang X) : φ ∈ Γ ∨ φ.neg ∈ Γ := hΓ.2.2 φ hφ

/-- Deductive closure of a restricted MCS within `subLang X`. -/
theorem mem_of_hmsDerives {X : Set At} {Γ : Set (Formula Ag At)} (hΓ : IsRestrictedMCS X Γ)
    {φ : Formula Ag At} (hφ : φ ∈ subLang X) (hd : HmsDerives Γ φ) : φ ∈ Γ :=
  (hΓ.mem_or_neg_mem hφ).resolve_right fun hneg ↦ hΓ.hmsConsistent
    (hmsDerives_mp (hmsDerives_mp (hmsDerives_of_mem_hmsLogic Γ (imp_neg_imp_bot_mem φ)) hd)
      (hmsDerives_of_mem hneg))

/-- Every theorem of $\Lambda_{\mathrm{HMS}}$ belonging to `subLang X` lies in $\Gamma$. -/
theorem mem_of_mem_hmsLogic {X : Set At} {Γ : Set (Formula Ag At)} (hΓ : IsRestrictedMCS X Γ)
    {φ : Formula Ag At} (hφ : φ ∈ subLang X) (h : φ ∈ hmsLogic Ag At) : φ ∈ Γ :=
  hΓ.mem_of_hmsDerives hφ (hmsDerives_of_mem_hmsLogic Γ h)

/-- Maximality of a restricted MCS among consistent subsets of `subLang X`. -/
theorem eq_of_consistent_superset {X : Set At} {Γ Δ : Set (Formula Ag At)}
    (hΓ : IsRestrictedMCS X Γ) (hΔ_sub : Δ ⊆ subLang X) (hΔ_con : HmsConsistent Δ) (hΓΔ : Γ ⊆ Δ) :
    Δ = Γ :=
  Set.Subset.antisymm (fun φ hφΔ ↦ (hΓ.mem_or_neg_mem (hΔ_sub hφΔ)).resolve_right fun hneg ↦
    hΔ_con (hmsDerives_mp (hmsDerives_mp (hmsDerives_of_mem_hmsLogic Δ (imp_neg_imp_bot_mem φ))
      (hmsDerives_of_mem hφΔ)) (hmsDerives_of_mem (hΓΔ hneg)))) hΓΔ

/-- Falsum never belongs to a restricted MCS. -/
theorem bot_notMem {X : Set At} {Γ : Set (Formula Ag At)} (hΓ : IsRestrictedMCS X Γ) :
    .bot ∉ Γ := fun h ↦ hΓ.hmsConsistent (hmsDerives_of_mem h)

/-- Verum belongs to every restricted MCS. -/
theorem top_mem {X : Set At} {Γ : Set (Formula Ag At)} (hΓ : IsRestrictedMCS X Γ) : .top ∈ Γ :=
  hΓ.mem_of_mem_hmsLogic (by simp) top_mem_hmsLogic

/-- Negation membership in a restricted MCS: $\neg \varphi \in \Gamma \iff
(\varphi \in \mathcal{L}_X \land \varphi \notin \Gamma)$. -/
theorem neg_mem_iff {X : Set At} {Γ : Set (Formula Ag At)} (hΓ : IsRestrictedMCS X Γ)
    (φ : Formula Ag At) : φ.neg ∈ Γ ↔ φ ∈ subLang X ∧ φ ∉ Γ :=
  ⟨fun hneg ↦ ⟨by simpa using hΓ.subset_subLang hneg, fun hφ ↦ hΓ.hmsConsistent
      (hmsDerives_mp (hmsDerives_mp (hmsDerives_of_mem_hmsLogic Γ (imp_neg_imp_bot_mem φ))
        (hmsDerives_of_mem hφ)) (hmsDerives_of_mem hneg))⟩,
    fun ⟨hφX, hnφ⟩ ↦ (hΓ.mem_or_neg_mem hφX).resolve_left hnφ⟩

/-- Conjunction membership in a restricted MCS: $\varphi \land \psi \in \Gamma \iff
(\varphi \in \Gamma \land \psi \in \Gamma)$. -/
theorem and_mem_iff {X : Set At} {Γ : Set (Formula Ag At)} (hΓ : IsRestrictedMCS X Γ)
    (φ ψ : Formula Ag At) : φ.and ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ := by
  constructor
  · intro hand
    have hsub := hΓ.subset_subLang hand
    rw [mem_subLang_iff, Formula.atoms_and, Set.union_subset_iff] at hsub
    exact ⟨hΓ.mem_of_hmsDerives hsub.1 (hmsDerives_mp
        (hmsDerives_of_mem_hmsLogic Γ (taut_mem fun v ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_and]; exact And.left))
        (hmsDerives_of_mem hand)),
      hΓ.mem_of_hmsDerives hsub.2 (hmsDerives_mp
        (hmsDerives_of_mem_hmsLogic Γ (taut_mem fun v ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_and]; exact And.right))
        (hmsDerives_of_mem hand))⟩
  · rintro ⟨hφ, hψ⟩
    have hsub : φ.and ψ ∈ subLang X := by
      rw [mem_subLang_iff, Formula.atoms_and]
      exact Set.union_subset (hΓ.subset_subLang hφ) (hΓ.subset_subLang hψ)
    refine hΓ.mem_of_hmsDerives hsub (hmsDerives_mp (hmsDerives_mp
      (hmsDerives_of_mem_hmsLogic Γ (taut_mem fun v ↦ ?_))
      (hmsDerives_of_mem hφ)) (hmsDerives_of_mem hψ))
    simp only [Formula.propEval_imp, Formula.propEval_and]; exact And.intro

/-- Disjunction membership in a restricted MCS for formulas in `subLang X`. -/
theorem or_mem_iff {X : Set At} {Γ : Set (Formula Ag At)} (hΓ : IsRestrictedMCS X Γ)
    {φ ψ : Formula Ag At} (hφ : φ ∈ subLang X) (hψ : ψ ∈ subLang X) :
    φ.or ψ ∈ Γ ↔ φ ∈ Γ ∨ ψ ∈ Γ := by
  rw [Formula.or_def, hΓ.neg_mem_iff, hΓ.and_mem_iff, hΓ.neg_mem_iff, hΓ.neg_mem_iff]
  have hand_sub : φ.neg.and ψ.neg ∈ subLang X := by
    rw [mem_subLang_iff, Formula.atoms_and, Formula.atoms_neg, Formula.atoms_neg]
    exact Set.union_subset hφ hψ
  refine ⟨fun ⟨_, hnot⟩ ↦ ?_, fun hor ↦ ⟨hand_sub, fun ⟨⟨_, hnφ⟩, ⟨_, hnψ⟩⟩ ↦ hor.elim hnφ hnψ⟩⟩
  by_contra hnor; push Not at hnor; exact hnot ⟨⟨hφ, hnor.1⟩, ⟨hψ, hnor.2⟩⟩

/-- Modus ponens closure of a restricted MCS. -/
theorem mp {X : Set At} {Γ : Set (Formula Ag At)} (hΓ : IsRestrictedMCS X Γ) {φ ψ : Formula Ag At}
    (himp : φ.imp ψ ∈ Γ) (hφ : φ ∈ Γ) : ψ ∈ Γ := by
  have hsub := hΓ.subset_subLang himp; rw [mem_subLang_iff, Formula.atoms_imp] at hsub
  exact hΓ.mem_of_hmsDerives (Set.subset_union_right.trans hsub)
    (hmsDerives_mp (hmsDerives_of_mem himp) (hmsDerives_of_mem hφ))

/-- Restricting a restricted MCS over $Y$ to a coarser vocabulary $X \subseteq Y$ yields a
restricted MCS over $X$. -/
theorem inter_subLang {X Y : Set At} {Γ : Set (Formula Ag At)} (hXY : X ⊆ Y)
    (hΓ : IsRestrictedMCS Y Γ) : IsRestrictedMCS X (Γ ∩ subLang X) :=
  ⟨Set.inter_subset_right, hΓ.hmsConsistent.mono Set.inter_subset_left, fun φ hφX ↦
    (hΓ.mem_or_neg_mem (subLang_mono hXY hφX)).imp
      (fun h ↦ ⟨h, hφX⟩) (fun h ↦ ⟨h, by simpa using hφX⟩)⟩

end IsRestrictedMCS

private lemma exists_chain_mem_of_list {c : Set (Set (Formula Ag At))} (hc : IsChain (· ⊆ ·) c)
    (hne : c.Nonempty) (l : List (Formula Ag At)) (hl : ∀ ψ ∈ l, ψ ∈ ⋃₀ c) :
    ∃ Δ ∈ c, ∀ ψ ∈ l, ψ ∈ Δ := by
  induction l with
  | nil => obtain ⟨Δ, hΔ⟩ := hne; exact ⟨Δ, hΔ, by simp⟩
  | cons ψ tl ih =>
    obtain ⟨Δ₁, hΔ₁, hψ₁⟩ := Set.mem_sUnion.mp (hl ψ List.mem_cons_self)
    obtain ⟨Δ₂, hΔ₂, htl₂⟩ := ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem _ hχ)
    obtain ⟨Δ, hΔ, h₁, h₂⟩ := hc.directedOn Δ₁ hΔ₁ Δ₂ hΔ₂
    exact ⟨Δ, hΔ, fun χ hχ ↦ (List.mem_cons.mp hχ).elim (fun e ↦ e ▸ h₁ hψ₁)
      (fun hm ↦ h₂ (htl₂ χ hm))⟩

/-- Restricted Lindenbaum Lemma: every $\Lambda_{\mathrm{HMS}}$-consistent subset
$\Gamma_0 \subseteq \mathcal{L}_X$ extends to a restricted maximal consistent set over $X$. -/
theorem exists_isRestrictedMCS_superset {Ag : Type u} {At : Type v} {X : Set At}
    {Γ₀ : Set (Formula Ag At)} (hsub₀ : Γ₀ ⊆ subLang X) (hcon₀ : HmsConsistent Γ₀) :
    ∃ Γ : Set (Formula Ag At), Γ₀ ⊆ Γ ∧ IsRestrictedMCS X Γ := by
  let S : Set (Set (Formula Ag At)) := { Δ | Δ ⊆ subLang X ∧ HmsConsistent Δ }
  obtain ⟨Γ, hΓ₀, hmax⟩ := zorn_subset_nonempty S (fun c hcS hchain hne ↦ by
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun Δ hΔ ↦ (hcS hΔ).1, fun ⟨l, hl, hbot⟩ ↦ ?_⟩,
      fun Δ hΔ ↦ Set.subset_sUnion_of_mem hΔ⟩
    obtain ⟨Δ, hΔ, hΔl⟩ := exists_chain_mem_of_list hchain hne l hl
    exact (hcS hΔ).2 ⟨l, hΔl, hbot⟩) Γ₀ ⟨hsub₀, hcon₀⟩
  refine ⟨Γ, hΓ₀, hmax.prop.1, hmax.prop.2, fun φ hφX ↦ ?_⟩
  by_contra hnor; push Not at hnor
  have hinc₁ : ¬ HmsConsistent (insert φ Γ) := fun hcon₁ ↦ hnor.1 <|
    (hmax.eq_of_subset ⟨Set.insert_subset hφX hmax.prop.1, hcon₁⟩ (Set.subset_insert φ Γ)) ▸
      Set.mem_insert φ Γ
  have hinc₂ : ¬ HmsConsistent (insert φ.neg Γ) := fun hcon₂ ↦ hnor.2 <|
    (hmax.eq_of_subset ⟨Set.insert_subset (by simpa using hφX) hmax.prop.1, hcon₂⟩
      (Set.subset_insert φ.neg Γ)) ▸ Set.mem_insert φ.neg Γ
  exact hmax.prop.2 (hmsDerives_mp (hmsDerives_mp
    (hmsDerives_of_mem_hmsLogic Γ (imp_neg_imp_bot_mem φ.neg))
    (not_hmsConsistent_insert_iff.mp hinc₁)) (not_hmsConsistent_insert_iff.mp hinc₂))

end RestrictedMCS

/-! ### Canonical Unawareness Structure, Truth Lemma, and Strong Completeness -/

/-- Canonical world carrier of $\Lambda_{\mathrm{HMS}}$, consisting of pairs $(\Gamma, X)$ where
$\Gamma$ is a restricted maximal consistent set over vocabulary $X \subseteq \mathrm{At}$. -/
abbrev CanWorld (Ag : Type u) (At : Type v) : Type (max u v) :=
  { p : Set (MultiModal.Formula Ag At) × Set At // IsRestrictedMCS p.2 p.1 }

theorem canWorld_def (Ag : Type u) (At : Type v) :
    CanWorld Ag At = { p : Set (MultiModal.Formula Ag At) × Set At // IsRestrictedMCS p.2 p.1 } :=
  by rfl

/-- Canonical state space $S_X := \{(\Gamma, Y) \in \mathrm{CanWorld} \mid Y = X\}$ for
vocabulary $X \subseteq \mathrm{At}$. -/
def canSpace {Ag : Type u} {At : Type v} (X : Set At) : Set (CanWorld Ag At) := { u | u.val.2 = X }

theorem canSpace_def {Ag : Type u} {At : Type v} (X : Set At) :
    (canSpace X : Set (CanWorld Ag At)) = { u | u.val.2 = X } := by rfl

@[simp, grind =] theorem mem_canSpace_iff {Ag : Type u} {At : Type v} {X : Set At}
    {u : CanWorld Ag At} : u ∈ canSpace X ↔ u.val.2 = X := by rfl

/-- Every canonical state space `canSpace X` is nonempty. -/
theorem canSpace_nonempty {Ag : Type u} {At : Type v} (X : Set At) :
    (canSpace X : Set (CanWorld Ag At)).Nonempty := by
  obtain ⟨Γ, _, hΓ⟩ := exists_isRestrictedMCS_superset (Ag := Ag) (X := X)
    (Set.empty_subset _) (hmsConsistent_empty Ag At)
  exact ⟨⟨(Γ, X), hΓ⟩, rfl⟩

/-- Distinct vocabularies determine distinct canonical state spaces. -/
theorem canSpace_injective (Ag : Type u) (At : Type v) :
    Function.Injective (canSpace (Ag := Ag) (At := At)) := by
  intro X Y hEq; obtain ⟨u, hu⟩ := canSpace_nonempty (Ag := Ag) X
  exact hu.symm.trans (hEq ▸ hu : u ∈ canSpace Y)

/-- Family $\{S_X \mid X \subseteq \mathrm{At}\}$ of canonical state spaces. -/
abbrev canSpaces (Ag : Type u) (At : Type v) : Set (Set (CanWorld Ag At)) :=
  Set.range (canSpace (Ag := Ag) (At := At))

theorem canSpaces_def (Ag : Type u) (At : Type v) :
    canSpaces Ag At = Set.range (canSpace (Ag := Ag) (At := At)) := by rfl

/-- Canonical state-space element corresponding to vocabulary `X`. -/
def canSpaceElem {Ag : Type u} {At : Type v} (X : Set At) : SpaceElem (canSpaces Ag At) :=
  ⟨canSpace X, ⟨X, rfl⟩⟩

theorem canSpaceElem_def {Ag : Type u} {At : Type v} (X : Set At) :
    canSpaceElem (Ag := Ag) X = ⟨canSpace X, ⟨X, rfl⟩⟩ := by rfl

/-- Atom vocabulary associated with a canonical state space `S`. -/
def vocabOf {Ag : Type u} {At : Type v} (S : SpaceElem (canSpaces Ag At)) : Set At :=
  { p : At | ∀ u ∈ (S : Set (CanWorld Ag At)), p ∈ u.val.2 }

theorem vocabOf_def {Ag : Type u} {At : Type v} (S : SpaceElem (canSpaces Ag At)) :
    vocabOf S = { p : At | ∀ u ∈ (S : Set (CanWorld Ag At)), p ∈ u.val.2 } := by rfl

private lemma vocabOf_canSpaceElem {Ag : Type u} {At : Type v} (X : Set At) :
    vocabOf (canSpaceElem (Ag := Ag) X) = X := by
  ext p; simp only [vocabOf_def, canSpaceElem_def, mem_canSpace_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun hp u hu ↦ hu.symm ▸ hp⟩
  obtain ⟨u, hu⟩ := canSpace_nonempty (Ag := Ag) X; exact hu ▸ h u hu

private lemma canSpaceElem_vocabOf {Ag : Type u} {At : Type v}
    (S : SpaceElem (canSpaces Ag At)) : canSpaceElem (vocabOf S) = S := by
  rcases S with ⟨_, ⟨X, rfl⟩⟩; exact SpaceElem.ext (congrArg canSpace (vocabOf_canSpaceElem X))

private lemma mem_spaceElem_iff_vocabOf {Ag : Type u} {At : Type v}
    {S : SpaceElem (canSpaces Ag At)} {u : CanWorld Ag At} :
    u ∈ (S : Set (CanWorld Ag At)) ↔ u.val.2 = vocabOf S := by
  conv_lhs => rw [← canSpaceElem_vocabOf S]
  simp [canSpaceElem_def]

/-- Bijection between canonical state spaces and subsets of propositional atoms. -/
def canSpaceEquiv (Ag : Type u) (At : Type v) : SpaceElem (canSpaces Ag At) ≃ Set At where
  toFun := vocabOf; invFun := canSpaceElem
  left_inv := canSpaceElem_vocabOf; right_inv := vocabOf_canSpaceElem

/-- Complete lattice structure on canonical state spaces induced by vocabulary inclusion. -/
instance instCompleteLatticeCanSpaces {Ag : Type u} {At : Type v} :
    CompleteLattice (SpaceElem (canSpaces Ag At)) :=
  Equiv.completeLattice (canSpaceEquiv Ag At)

private lemma canSpace_le_iff {Ag : Type u} {At : Type v}
    {S₁ S₂ : SpaceElem (canSpaces Ag At)} : S₁ ≤ S₂ ↔ vocabOf S₁ ⊆ vocabOf S₂ := Iff.rfl

/-- Canonical projection $r^S_{S'}(\Gamma, Y) = (\Gamma \cap \mathcal{L}_X, X)$ between canonical
state spaces $S \le S'$. -/
def canProj {Ag : Type u} {At : Type v} {S S' : SpaceElem (canSpaces Ag At)} (h : S ≤ S')
    (u : S') : S :=
  ⟨⟨(u.val.val.1 ∩ subLang (vocabOf S), vocabOf S),
      u.val.property.inter_subLang
          ((mem_spaceElem_iff_vocabOf.mp u.property).symm ▸ canSpace_le_iff.mp h)⟩,
    mem_spaceElem_iff_vocabOf.mpr rfl⟩

theorem canProj_def {Ag : Type u} {At : Type v} {S S' : SpaceElem (canSpaces Ag At)}
    (h : S ≤ S') (u : S') :
    (canProj h u : CanWorld Ag At).val = (u.val.val.1 ∩ subLang (vocabOf S), vocabOf S) := by rfl

/-- Agent $a$'s canonical awareness vocabulary $\{p \in X \mid A_a p \in \Gamma\}$ at world
$w = (\Gamma, X)$. -/
def awareVocab {Ag : Type u} {At : Type v} (a : Ag) (w : CanWorld Ag At) : Set At :=
  { p ∈ w.val.2 | (MultiModal.Formula.var p).aware a ∈ w.val.1 }

theorem awareVocab_def {Ag : Type u} {At : Type v} (a : Ag) (w : CanWorld Ag At) :
    awareVocab a w = { p ∈ w.val.2 | (MultiModal.Formula.var p).aware a ∈ w.val.1 } := by rfl

/-- Canonical possibility correspondence $\Pi_a(\Gamma, X)$ consisting of canonical worlds over
`awareVocab a w` sharing the same $\Box_a$-formulas in `subLang (awareVocab a w)`. -/
def canPoss {Ag : Type u} {At : Type v} (a : Ag) (w : CanWorld Ag At) : Set (CanWorld Ag At) :=
  { u | u.val.2 = awareVocab a w ∧ ∀ φ ∈ subLang (awareVocab a w),
      MultiModal.Formula.box a φ ∈ w.val.1 ↔ MultiModal.Formula.box a φ ∈ u.val.1 }

theorem canPoss_def {Ag : Type u} {At : Type v} (a : Ag) (w : CanWorld Ag At) :
    canPoss a w = { u | u.val.2 = awareVocab a w ∧ ∀ φ ∈ subLang (awareVocab a w),
      MultiModal.Formula.box a φ ∈ w.val.1 ↔ MultiModal.Formula.box a φ ∈ u.val.1 } := by rfl

@[simp, grind =] theorem mem_canPoss_iff {Ag : Type u} {At : Type v} {a : Ag}
    {w u : CanWorld Ag At} :
    u ∈ canPoss a w ↔ u.val.2 = awareVocab a w ∧ ∀ φ ∈ subLang (awareVocab a w),
      MultiModal.Formula.box a φ ∈ w.val.1 ↔ MultiModal.Formula.box a φ ∈ u.val.1 := by rfl

section CanonicalFrameLemmas

open MultiModal

variable {Ag : Type u} {At : Type v}

private lemma canProj_refl (S : SpaceElem (canSpaces Ag At)) : canProj (le_refl S) = id := by
  funext ⟨⟨⟨Γ, X⟩, hΓ⟩, huS⟩
  have hX : X = vocabOf S := mem_spaceElem_iff_vocabOf.mp huS; subst hX
  apply Subtype.ext; apply Subtype.ext
  exact (canProj_def (le_refl S) _).trans
    (Prod.ext (Set.inter_eq_self_of_subset_left hΓ.subset_subLang) rfl)

private lemma canProj_comp {S S' S'' : SpaceElem (canSpaces Ag At)} (h₁ : S ≤ S')
    (h₂ : S' ≤ S'') : canProj (le_trans h₁ h₂) = canProj h₁ ∘ canProj h₂ := by
  funext u; apply Subtype.ext; apply Subtype.ext
  rw [canProj_def, Function.comp_apply, canProj_def, canProj_def]
  refine Prod.ext ?_ rfl
  rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right (subLang_mono (canSpace_le_iff.mp h₁))]

private lemma canProj_surjective {S S' : SpaceElem (canSpaces Ag At)} (h : S ≤ S') :
    Function.Surjective (canProj h) := by
  rintro ⟨⟨⟨Δ, X⟩, hΔ⟩, hvS⟩
  have hX : X = vocabOf S := mem_spaceElem_iff_vocabOf.mp hvS; subst hX
  have hXY : vocabOf S ⊆ vocabOf S' := canSpace_le_iff.mp h
  obtain ⟨Γ, hΔΓ, hΓ⟩ := exists_isRestrictedMCS_superset (X := vocabOf S')
    (hΔ.subset_subLang.trans (subLang_mono hXY)) hΔ.hmsConsistent
  refine ⟨⟨⟨(Γ, vocabOf S'), hΓ⟩, mem_spaceElem_iff_vocabOf.mpr rfl⟩, ?_⟩
  apply Subtype.ext; apply Subtype.ext; rw [canProj_def]
  exact Prod.ext (hΔ.eq_of_consistent_superset Set.inter_subset_right
    (hΓ.inter_subLang hXY).hmsConsistent (Set.subset_inter hΔΓ hΔ.subset_subLang)) rfl

private lemma awareVocab_subset (a : Ag) (w : CanWorld Ag At) : awareVocab a w ⊆ w.val.2 :=
  fun _ hp ↦ (by rw [awareVocab_def] at hp; exact hp.1)

private lemma canSpaceElem_awareVocab_le (a : Ag) (w : CanWorld Ag At) :
    canSpaceElem (Ag := Ag) (awareVocab a w) ≤ canSpaceElem (Ag := Ag) w.val.2 := by
  rw [canSpace_le_iff, vocabOf_canSpaceElem, vocabOf_canSpaceElem]
  exact awareVocab_subset a w

private lemma canPoss_subset_canSpace (a : Ag) (w : CanWorld Ag At) :
    canPoss a w ⊆ canSpace (awareVocab a w) := fun _ hu ↦ (mem_canPoss_iff.mp hu).1

private lemma mem_canPoss_proj_self (a : Ag) (w : CanWorld Ag At) :
    (canProj (canSpaceElem_awareVocab_le a w) ⟨w, by simp [canSpaceElem_def]⟩ : CanWorld Ag At) ∈
      canPoss a w := by
  have hY : vocabOf (canSpaceElem (Ag := Ag) (awareVocab a w)) = awareVocab a w :=
    vocabOf_canSpaceElem _
  rw [mem_canPoss_iff, canProj_def]; refine ⟨hY, fun φ hφ ↦ ?_⟩
  rw [hY, Set.mem_inter_iff]; exact ⟨fun hb ↦ ⟨hb, by simpa using hφ⟩, And.left⟩

private lemma awareVocab_eq_of_mem_canPoss {a : Ag} {w u : CanWorld Ag At}
    (hu : u ∈ canPoss a w) : awareVocab a u = awareVocab a w := by
  have hu' := mem_canPoss_iff.mp hu
  refine Set.Subset.antisymm (hu'.1 ▸ awareVocab_subset a u) fun p hp ↦ ?_
  rw [awareVocab_def] at hp ⊢; refine ⟨hu'.1.symm ▸ hp, ?_⟩
  have hpX : (Formula.var p : Formula Ag At) ∈ subLang w.val.2 := by simp [hp.1]
  have hpY : (Formula.var p : Formula Ag At) ∈ subLang (awareVocab a w) := by
    rw [awareVocab_def]; simp [hp]
  have hpU : (Formula.var p : Formula Ag At) ∈ subLang u.val.2 := hu'.1.symm ▸ hpY
  have haw_mem : (Formula.var p).aware a ∈ w.val.1 := hp.2
  rw [Formula.aware_def] at haw_mem ⊢
  rcases (w.property.or_mem_iff (by simpa using hpX) (by simpa using hpX)).mp haw_mem with hb₁ | hb₂
  · exact (u.property.or_mem_iff (by simpa using hpU) (by simpa using hpU)).mpr
      (Or.inl ((hu'.2 (.var p) hpY).mp hb₁))
  · exact (u.property.or_mem_iff (by simpa using hpU) (by simpa using hpU)).mpr
      (Or.inr ((hu'.2 (.neg (.box a (.var p))) (by simpa using hpY)).mp hb₂))

private lemma canPoss_stationarity (a : Ag) {w u : CanWorld Ag At} (hu : u ∈ canPoss a w) :
    canPoss a u = canPoss a w := by
  have hu' := mem_canPoss_iff.mp hu; have haw := awareVocab_eq_of_mem_canPoss hu
  ext v; simp only [mem_canPoss_iff, haw]
  exact ⟨fun ⟨hv, hiff⟩ ↦ ⟨hv, fun φ hφ ↦ (hu'.2 φ hφ).trans (hiff φ hφ)⟩,
    fun ⟨hv, hiff⟩ ↦ ⟨hv, fun φ hφ ↦ (hu'.2 φ hφ).symm.trans (hiff φ hφ)⟩⟩

private lemma awareVocab_canProj (a : Ag) {S S' : SpaceElem (canSpaces Ag At)}
    (h : S ≤ S') (w : S') : awareVocab a (canProj h w) = awareVocab a w ∩ vocabOf S := by
  ext p
  have hwS' : w.val.val.2 = vocabOf S' := mem_spaceElem_iff_vocabOf.mp w.property
  have hSS' : vocabOf S ⊆ vocabOf S' := canSpace_le_iff.mp h
  simp only [awareVocab_def, canProj_def, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_subLang_iff,
    Formula.atoms_aware, Formula.atoms_var, Set.singleton_subset_iff]
  exact ⟨fun ⟨hpS, haw, _⟩ ↦ ⟨⟨hwS' ▸ hSS' hpS, haw⟩, hpS⟩,
    fun ⟨⟨_, haw⟩, hpS⟩ ↦ ⟨hpS, haw, hpS⟩⟩

private lemma conjList_mem_iff_forall {X : Set At} {Γ : Set (Formula Ag At)}
    (hΓ : IsRestrictedMCS X Γ) (l : List (Formula Ag At)) :
    Formula.conjList l ∈ Γ ↔ ∀ ψ ∈ l, ψ ∈ Γ := by
  induction l with | nil => simp [hΓ.top_mem] | cons _ _ ih => simp [hΓ.and_mem_iff, ih]

private lemma aware_mem_of_subLang_awareVocab (a : Ag) (w : CanWorld Ag At) {φ : Formula Ag At}
    (hφ : φ ∈ subLang (awareVocab a w)) : φ.aware a ∈ w.val.1 := by
  have hφX : φ ∈ subLang w.val.2 := subLang_mono (awareVocab_subset a w) hφ
  have hconj : Formula.conjList (φ.atomsList.map fun p ↦ (Formula.var p).aware a) ∈ w.val.1 :=
    (conjList_mem_iff_forall w.property _).mpr fun ψ hψ ↦ by
      rcases List.mem_map.mp hψ with ⟨p, hp, rfl⟩
      have hpY := hφ (Formula.mem_atomsList_iff.mp hp); rw [awareVocab_def] at hpY; exact hpY.2
  have hiff := w.property.mem_of_mem_hmsLogic
    (by
      rw [mem_subLang_iff, Formula.atoms_imp, Formula.atoms_aware, Formula.atoms_conjList]
      refine Set.union_subset (Set.iUnion₂_subset fun ψ hψ ↦ ?_) hφX
      rcases List.mem_map.mp hψ with ⟨p, hp, rfl⟩
      simp [hφX (Formula.mem_atomsList_iff.mp hp)])
    (iff_right_mem (aware_iff_conjList_aware_var_mem_hmsLogic a φ))
  exact w.property.mp hiff hconj

private def posBoxSet (a : Ag) (w : CanWorld Ag At) : Set (Formula Ag At) :=
  { ψ | ∃ α ∈ subLang (awareVocab a w), Formula.box a α ∈ w.val.1 ∧ ψ = Formula.box a α }

private lemma posBoxSet_subset_subLang (a : Ag) (w : CanWorld Ag At) :
    posBoxSet a w ⊆ subLang (awareVocab a w) := by rintro _ ⟨α, hα, _, rfl⟩; simpa using hα

private lemma mem_canPoss_of_posBoxSet_subset (a : Ag) (w : CanWorld Ag At)
    {Δ : Set (Formula Ag At)} (hΔ : IsRestrictedMCS (awareVocab a w) Δ)
    (hsub : posBoxSet a w ⊆ Δ) : ⟨(Δ, awareVocab a w), hΔ⟩ ∈ canPoss a w := by
  rw [mem_canPoss_iff]
  refine ⟨rfl, fun φ hφ ↦ ⟨fun hb ↦ hsub ⟨φ, hφ, hb, rfl⟩, fun hbΔ ↦ ?_⟩⟩
  by_contra hb_not
  have haw : φ.aware a ∈ w.val.1 := aware_mem_of_subLang_awareVocab a w hφ
  have hφX : φ ∈ subLang w.val.2 := subLang_mono (awareVocab_subset a w) hφ
  rw [Formula.aware_def] at haw
  have hb₂ : Formula.box a (.neg (.box a φ)) ∈ w.val.1 :=
    ((w.property.or_mem_iff (by simpa using hφX) (by simpa using hφX)).mp haw).resolve_left hb_not
  have hb₂Δ : Formula.box a (.neg (.box a φ)) ∈ Δ :=
    hsub ⟨.neg (.box a φ), by simpa using hφ, hb₂, rfl⟩
  have hT := hΔ.mem_of_mem_hmsLogic (by simpa using hφ) (HmsProof.axiomT a (.neg (.box a φ)))
  exact ((hΔ.neg_mem_iff _).mp (hΔ.mp hT hb₂Δ)).2 hbΔ

private lemma box_mem_of_posBoxSet_derives (a : Ag) (w : CanWorld Ag At) {χ : Formula Ag At}
    (hχ : χ ∈ subLang (awareVocab a w)) (hd : HmsDerives (posBoxSet a w) χ) :
    Formula.box a χ ∈ w.val.1 := by
  rcases hd with ⟨l, hl, himp⟩
  let pad : List (Formula Ag At) := χ.atomsList.map fun q ↦ (Formula.var q).or (.neg (.var q))
  let prem : List (Formula Ag At) := l ++ pad
  have hatoms : χ.atoms ⊆ ⋃ ψ ∈ prem, ψ.atoms := fun q hq ↦
    Set.mem_iUnion₂.mpr ⟨_, List.mem_append_right l
      (List.mem_map.mpr ⟨q, Formula.mem_atomsList_iff.mpr hq, rfl⟩), by simp⟩
  have hprem_imp : (Formula.conjList prem).imp χ ∈ hmsLogic Ag At :=
    imp_trans_mem (imp_trans_mem (iff_left_mem (taut_mem (conjList_append_iff_taut l pad)))
      (taut_mem fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_and]; exact And.left)) himp
  have hrk := HmsProof.rk a prem χ hatoms hprem_imp
  have hconj : Formula.conjList (prem.map (.box a)) ∈ w.val.1 := by
    rw [conjList_mem_iff_forall w.property]; intro θ hθ
    rcases List.mem_map.mp hθ with ⟨ψ, hψ, rfl⟩
    rcases List.mem_append.mp hψ with hψl | hψpad
    · rcases hl ψ hψl with ⟨α, hα, hbα, rfl⟩
      have hαX : α ∈ subLang w.val.2 := subLang_mono (awareVocab_subset a w) hα
      exact w.property.mp (w.property.mem_of_mem_hmsLogic (by simpa using hαX)
          (HmsProof.axiomFour a α)) hbα
    · rcases List.mem_map.mp hψpad with ⟨q, hq, rfl⟩
      have hqY : q ∈ awareVocab a w := hχ (Formula.mem_atomsList_iff.mp hq)
      rw [awareVocab_def] at hqY
      exact w.property.mp (w.property.mem_of_mem_hmsLogic (by simp [hqY.1])
        (aware_var_imp_box_em_mem_hmsLogic a q)) hqY.2
  have hrk_mem : (Formula.conjList (prem.map (.box a))).imp (.box a χ) ∈ w.val.1 := by
    refine w.property.mem_of_mem_hmsLogic ?_ hrk
    rw [mem_subLang_iff, Formula.atoms_imp, Formula.atoms_box]
    exact Set.union_subset (w.property.subset_subLang hconj) (subLang_mono
        (awareVocab_subset a w) hχ)
  exact w.property.mp hrk_mem hconj

private lemma canPoss_ppi (a : Ag) {S S' : SpaceElem (canSpaces Ag At)} (h : S ≤ S') (w : S') :
    spaceUpClosure (canSpaces Ag At) canProj (canPoss a w) ⊆
      spaceUpClosure (canSpaces Ag At) canProj (canPoss a (canProj h w)) := by
  intro v hv; rcases mem_spaceUpClosure_iff.mp hv with ⟨S₁, S₁', hle, hvS₁', _, hproj₁⟩
  let u₁ : S₁ := canProj hle ⟨v, hvS₁'⟩
  have hu₁_poss := mem_canPoss_iff.mp (hproj₁ : (u₁ : CanWorld Ag At) ∈ canPoss a w)
  have hS₁_voc : vocabOf S₁ = awareVocab a w :=
    (mem_spaceElem_iff_vocabOf.mp u₁.property).symm.trans hu₁_poss.1
  have haw_proj : awareVocab a (canProj h w) = awareVocab a w ∩ vocabOf S :=
    awareVocab_canProj a h w
  let S₀ : SpaceElem (canSpaces Ag At) := canSpaceElem (awareVocab a (canProj h w))
  have hS₀_voc : vocabOf S₀ = awareVocab a (canProj h w) := vocabOf_canSpaceElem _
  have hle₀ : S₀ ≤ S₁' := by
    rw [canSpace_le_iff, hS₀_voc, haw_proj]
    exact Set.inter_subset_left.trans (hS₁_voc ▸ canSpace_le_iff.mp hle)
  refine mem_spaceUpClosure_iff.mpr ⟨S₀, S₁', hle₀, hvS₁', canPoss_subset_canSpace a _, ?_⟩
  rw [mem_canPoss_iff, canProj_def, canProj_def]; refine ⟨hS₀_voc, fun φ hφ ↦ ?_⟩
  have hφ_S : φ ∈ subLang (vocabOf S) := subLang_mono Set.inter_subset_right (haw_proj ▸ hφ)
  have hφ_Y : φ ∈ subLang (awareVocab a w) := subLang_mono Set.inter_subset_left (haw_proj ▸ hφ)
  have hu₁_iff := hu₁_poss.2 φ hφ_Y
  rw [canProj_def, Set.mem_inter_iff, hS₁_voc] at hu₁_iff
  rw [Set.mem_inter_iff, Set.mem_inter_iff, hS₀_voc]
  exact ⟨fun ⟨hb, _⟩ ↦ ⟨(hu₁_iff.mp hb).1, by simpa using hφ⟩,
    fun ⟨hbv, _⟩ ↦ ⟨hu₁_iff.mpr ⟨hbv, by simpa using hφ_Y⟩, by simpa using hφ_S⟩⟩

private lemma canPoss_ppk (a : Ag) {S S' S'' : SpaceElem (canSpaces Ag At)}
    (h₁ : S ≤ S') (h₂ : S' ≤ S'') (w : S'')
    (hsub : canPoss a w ⊆ (S' : Set (CanWorld Ag At))) :
    Subtype.val '' (canProj h₁ '' {x : S' | (x : CanWorld Ag At) ∈ canPoss a w}) =
      canPoss a (canProj (le_trans h₁ h₂) w) := by
  have hu₀ := mem_canPoss_proj_self a w.val
  have hS'_voc : vocabOf S' = awareVocab a w :=
    (mem_spaceElem_iff_vocabOf.mp (hsub hu₀)).symm.trans (mem_canPoss_iff.mp hu₀).1
  have hZY : vocabOf S ⊆ awareVocab a w := hS'_voc ▸ canSpace_le_iff.mp h₁
  have haw_Z : awareVocab a (canProj (le_trans h₁ h₂) w) = vocabOf S := by
    rw [awareVocab_canProj, Set.inter_eq_self_of_subset_right hZY]
  ext σ; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx' := mem_canPoss_iff.mp hx; rw [mem_canPoss_iff, canProj_def, canProj_def]
    refine ⟨haw_Z.symm, fun φ hφ ↦ ?_⟩; rw [haw_Z] at hφ
    have hφY : φ ∈ subLang (awareVocab a w) := subLang_mono hZY hφ
    rw [Set.mem_inter_iff, Set.mem_inter_iff]
    exact ⟨fun ⟨hb, hbS⟩ ↦ ⟨(hx'.2 φ hφY).mp hb, hbS⟩,
      fun ⟨hb, hbS⟩ ↦ ⟨(hx'.2 φ hφY).mpr hb, hbS⟩⟩
  · intro hσ
    have hσ' := mem_canPoss_iff.mp hσ
    have hσZ : σ.val.2 = vocabOf S := hσ'.1.trans haw_Z
    let sSet : Set (Formula Ag At) := σ.val.1
    have hs : IsRestrictedMCS (vocabOf S) sSet := hσZ ▸ σ.property
    let Θ₀ : Set (Formula Ag At) := sSet ∪ posBoxSet a w.val
    have hΘ₀_sub : Θ₀ ⊆ subLang (awareVocab a w.val) :=
      Set.union_subset (hs.subset_subLang.trans (subLang_mono hZY))
        (posBoxSet_subset_subLang a w.val)
    have hΘ₀_con : HmsConsistent Θ₀ := by
      rintro ⟨l, hl, hbot⟩
      obtain ⟨lS, lP, hlS, hlP, hpart⟩ := exists_partition_union l hl
      let σ₀ := Formula.conjList lS
      have hσ₀_mem : σ₀ ∈ sSet := (conjList_mem_iff_forall hs lS).mpr hlS
      have hd_neg : HmsDerives (posBoxSet a w.val) σ₀.neg := by
        refine ⟨lP, hlP, ?_⟩
        have hcomb : (((σ₀.and (Formula.conjList lP)).imp (Formula.conjList l)).imp
            (((Formula.conjList l).imp .bot).imp ((Formula.conjList lP).imp σ₀.neg))) ∈
            hmsLogic Ag At :=
          taut_mem fun v ↦ by
            simp only [Formula.propEval_imp, Formula.propEval_and, Formula.propEval_neg,
              Formula.propEval_bot]; exact fun ha hb hp hs₀ ↦ hb (ha ⟨hs₀, hp⟩)
        exact mp_mem (mp_mem hcomb (taut_mem hpart)) hbot
      have hσ₀Z : σ₀.neg ∈ subLang (vocabOf S) := by simpa using hs.subset_subLang hσ₀_mem
      have hbox_w : Formula.box a σ₀.neg ∈ w.val.val.1 :=
        box_mem_of_posBoxSet_derives a w.val (subLang_mono hZY hσ₀Z) hd_neg
      have hbox_wZ : Formula.box a σ₀.neg ∈
          (canProj (le_trans h₁ h₂) w : CanWorld Ag At).val.1 := by
        rw [canProj_def]; exact ⟨hbox_w, by simpa using hσ₀Z⟩
      have hbox_s : Formula.box a σ₀.neg ∈ sSet := (hσ'.2 σ₀.neg (haw_Z.symm ▸ hσ₀Z)).mp hbox_wZ
      have hT := hs.mem_of_mem_hmsLogic (by simpa using hσ₀Z) (HmsProof.axiomT a σ₀.neg)
      exact ((hs.neg_mem_iff σ₀).mp (hs.mp hT hbox_s)).2 hσ₀_mem
    obtain ⟨Δ, hΘ₀Δ, hΔ⟩ := exists_isRestrictedMCS_superset hΘ₀_sub hΘ₀_con
    let u : CanWorld Ag At := ⟨(Δ, awareVocab a w.val), hΔ⟩
    have hu_poss : u ∈ canPoss a w.val :=
      mem_canPoss_of_posBoxSet_subset a w.val hΔ (Set.subset_union_right.trans hΘ₀Δ)
    have huS' : u ∈ (S' : Set (CanWorld Ag At)) := mem_spaceElem_iff_vocabOf.mpr hS'_voc.symm
    refine ⟨canProj h₁ ⟨u, huS'⟩, ⟨⟨u, huS'⟩, hu_poss, rfl⟩, ?_⟩
    apply Subtype.ext; rw [canProj_def]
    exact Prod.ext (hs.eq_of_consistent_superset Set.inter_subset_right
      (hΔ.inter_subLang hZY).hmsConsistent
      (Set.subset_inter (Set.subset_union_left.trans hΘ₀Δ) hs.subset_subLang)) hσZ.symm

end CanonicalFrameLemmas

/-- The Heifetz–Meier–Schipper canonical unawareness frame over `CanWorld Ag At`. -/
noncomputable abbrev canonicalFrame (Ag : Type u) (At : Type v) : Frame.{u, max u v} Ag where
  World := CanWorld Ag At
  spaces := canSpaces Ag At
  spaces_nonempty := by rintro ⟨_, ⟨X, rfl⟩⟩; exact canSpace_nonempty X
  spaces_pairwiseDisjoint := by
    rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩ hne; rw [Function.onFun, Set.disjoint_left]
    exact fun _ huX huY ↦ hne (congrArg canSpace (huX.symm.trans huY))
  sUnion_spaces := by
    ext u; simp only [canSpaces_def, Set.mem_sUnion, Set.mem_range, exists_exists_eq_and,
      mem_canSpace_iff, Set.mem_univ, iff_true]; exact ⟨u.val.2, rfl⟩
  card_le_of_le {_ _} h := by exact Cardinal.mk_le_of_surjective (canProj_surjective h)
  proj h := canProj h
  proj_surjective h := by exact canProj_surjective h
  proj_refl := by exact canProj_refl
  proj_comp h₁ h₂ := by exact canProj_comp h₁ h₂
  poss := canPoss
  confinement a {_ w} hw := by
    refine ⟨canSpaceElem (awareVocab a w), ?_, canPoss_subset_canSpace a w⟩
    rw [canSpace_le_iff, vocabOf_canSpaceElem, ← mem_spaceElem_iff_vocabOf.mp hw]
    exact awareVocab_subset a w
  gen_refl a w := by
    exact mem_spaceUpClosure_iff.mpr
      ⟨canSpaceElem (awareVocab a w), canSpaceElem w.val.2, canSpaceElem_awareVocab_le a w,
        by simp [canSpaceElem_def], canPoss_subset_canSpace a w, mem_canPoss_proj_self a w⟩
  stationarity a {_ _} hu := by exact canPoss_stationarity a hu
  proj_preserve_ignorance a {_ _} h w := by exact canPoss_ppi a h w
  proj_preserve_knowledge a {_ _ _} h₁ h₂ w hsub := by exact canPoss_ppk a h₁ h₂ w hsub

/-- Canonical atomic valuation assigning to `p` the upward closure of
`{u ∈ canSpace {p} | var p ∈ u.1.1}` over base space `canSpaceElem {p}`. -/
noncomputable def canVal {Ag : Type u} {At : Type v} (p : At) : Event (canonicalFrame Ag At) :=
  Event.ofSub (canonicalFrame Ag At) (canSpaceElem {p})
    { u : CanWorld Ag At | u ∈ canSpace {p} ∧ MultiModal.Formula.var p ∈ u.val.1 }
    (by intro _ hu; rw [canSpaceElem_def]; exact hu.1)

theorem canVal_def {Ag : Type u} {At : Type v} (p : At) :
    canVal (Ag := Ag) p = Event.ofSub (canonicalFrame Ag At) (canSpaceElem {p})
      { u : CanWorld Ag At | u ∈ canSpace {p} ∧ MultiModal.Formula.var p ∈ u.val.1 }
      (by intro _ hu; rw [canSpaceElem_def]; exact hu.1) := by rfl

/-- The Heifetz–Meier–Schipper canonical unawareness structure for $\Lambda_{\mathrm{HMS}}$. -/
noncomputable abbrev canonicalStructure (Ag : Type u) (At : Type v) :
    Structure.{u, v, max u v} Ag At where
  toFrame := canonicalFrame Ag At
  val := canVal

section Completeness

open MultiModal

variable {Ag : Type u} {At : Type v}

private lemma canonicalStructure_spaceOf (u : (canonicalStructure Ag At).World) :
    (canonicalStructure Ag At).spaceOf u = canSpaceElem u.val.2 :=
  (canonicalStructure Ag At).spaceOf_eq_iff.mpr (by rw [canSpaceElem_def]; exact rfl)

private lemma canonicalStructure_definedAtoms_space (X : Set At) :
    (canonicalStructure Ag At).definedAtoms
      ((canSpaceElem X : (canonicalStructure Ag At).Space) : Set (CanWorld Ag At)) = X := by
  ext p; rw [(canonicalStructure Ag At).mem_definedAtoms_space_iff]
  change (canVal (Ag := Ag) p).space ≤ canSpaceElem X ↔ p ∈ X
  rw [canVal_def, Event.ofSub_space, canSpace_le_iff, vocabOf_canSpaceElem, vocabOf_canSpaceElem,
    Set.singleton_subset_iff]

private lemma canonical_box_iff (w : CanWorld Ag At) (a : Ag) (φ : Formula Ag At) :
    (∀ u ∈ canPoss a w, φ ∈ u.val.1) ↔ Formula.box a φ ∈ w.val.1 := by
  constructor
  · intro hall
    let u₀ : CanWorld Ag At :=
      canProj (canSpaceElem_awareVocab_le a w) ⟨w, by simp [canSpaceElem_def]⟩
    have hu₀ : u₀ ∈ canPoss a w := mem_canPoss_proj_self a w
    have hφY : φ ∈ subLang (awareVocab a w) :=
      (mem_canPoss_iff.mp hu₀).1 ▸ u₀.property.subset_subLang (hall u₀ hu₀)
    by_contra hnot
    have hcon : HmsConsistent (insert φ.neg (posBoxSet a w)) := by
      by_contra hinc
      exact hnot <| box_mem_of_posBoxSet_derives a w hφY <|
        hmsDerives_mp (hmsDerives_of_mem_hmsLogic _ (taut_mem fun v ↦ by
          simp only [Formula.propEval_imp, Formula.propEval_neg]; exact Classical.not_not.mp))
          (not_hmsConsistent_insert_iff.mp hinc)
    obtain ⟨Δ, hsubΔ, hΔ⟩ := exists_isRestrictedMCS_superset
      (Set.insert_subset (by simpa using hφY) (posBoxSet_subset_subLang a w)) hcon
    let u : CanWorld Ag At := ⟨(Δ, awareVocab a w), hΔ⟩
    have hu_poss : u ∈ canPoss a w :=
      mem_canPoss_of_posBoxSet_subset a w hΔ ((Set.subset_insert _ _).trans hsubΔ)
    exact ((hΔ.neg_mem_iff φ).mp (hsubΔ (Set.mem_insert _ _))).2 (hall u hu_poss)
  · intro hbox u hu
    have hu' := mem_canPoss_iff.mp hu
    have hφX : φ ∈ subLang w.val.2 := by simpa using w.property.subset_subLang hbox
    have haw : φ.aware a ∈ w.val.1 :=
        w.property.mp (w.property.mem_of_mem_hmsLogic (by simpa using hφX) (by
      rw [Formula.aware_def]; exact taut_mem fun v ↦ by
        simp only [Formula.propEval_imp, Formula.propEval_or]; exact Or.inl)) hbox
    have hconj : Formula.conjList (φ.atomsList.map fun q ↦ (Formula.var q).aware a) ∈ w.val.1 :=
      w.property.mp (w.property.mem_of_mem_hmsLogic (by
        rw [mem_subLang_iff, Formula.atoms_imp, Formula.atoms_aware, Formula.atoms_conjList]
        refine Set.union_subset hφX (Set.iUnion₂_subset fun ψ hψ ↦ ?_)
        rcases List.mem_map.mp hψ with ⟨q, hq, rfl⟩
        simp [hφX (Formula.mem_atomsList_iff.mp hq)])
        (iff_left_mem (aware_iff_conjList_aware_var_mem_hmsLogic a φ))) haw
    have hφY : φ ∈ subLang (awareVocab a w) := fun p hp ↦ by
      rw [awareVocab_def]; exact ⟨hφX hp, (conjList_mem_iff_forall w.property _).mp hconj _
        (List.mem_map.mpr ⟨p, Formula.mem_atomsList_iff.mpr hp, rfl⟩)⟩
    exact u.property.mp (u.property.mem_of_mem_hmsLogic (hu'.1.symm ▸ by simpa using hφY)
        (HmsProof.axiomT a φ))
      ((hu'.2 φ hφY).mp hbox)

/-- Truth Lemma for the HMS canonical unawareness structure: at every canonical world
$u = (\Gamma, X)$, satisfaction agrees with formula membership in $\Gamma$. -/
theorem canonicalStructure_satisfies_iff (u : (canonicalStructure Ag At).World)
    (φ : Formula Ag At) : (canonicalStructure Ag At).Satisfies u φ ↔ φ ∈ u.val.1 := by
  induction φ generalizing u with
  | bot => simp only [Structure.satisfies_bot, false_iff]; exact u.property.bot_notMem
  | var p =>
    rw [(canonicalStructure Ag At).satisfies_var]
    change u ∈ canVal (Ag := Ag) p ↔ Formula.var p ∈ u.val.1
    rw [canVal_def, Event.mem_ofSub_iff, Frame.upClosure_def, mem_spaceUpClosure_iff]
    refine ⟨fun ⟨S, S', hle, hu, _, hmem⟩ ↦ ?_, fun hp ↦ ?_⟩
    · have hfst := congrArg Prod.fst (canProj_def hle ⟨u, hu⟩)
      have h := hmem.2; rw [hfst] at h; exact h.1
    · have hpX : {p} ⊆ u.val.2 := by simpa using u.property.subset_subLang hp
      have hle : canSpaceElem (Ag := Ag) {p} ≤ canSpaceElem (Ag := Ag) u.val.2 := by
        rw [canSpace_le_iff, vocabOf_canSpaceElem, vocabOf_canSpaceElem]; exact hpX
      have hu : u ∈ (canSpaceElem (Ag := Ag) u.val.2 : Set (CanWorld Ag At)) := by
        rw [canSpaceElem_def]; exact rfl
      refine ⟨canSpaceElem {p}, canSpaceElem u.val.2, hle, hu,
        by intro _ hx; rw [canSpaceElem_def]; exact hx.1, ?_, ?_⟩
      · rw [mem_canSpace_iff]
        exact (congrArg Prod.snd (canProj_def hle ⟨u, hu⟩)).trans (vocabOf_canSpaceElem {p})
      · rw [congrArg Prod.fst (canProj_def hle ⟨u, hu⟩), vocabOf_canSpaceElem, Set.mem_inter_iff]
        exact ⟨hp, by simp⟩
  | neg ψ ih =>
    rw [(canonicalStructure Ag At).satisfies_neg, canonicalStructure_spaceOf,
      canonicalStructure_definedAtoms_space, ← mem_subLang_iff, ih u, u.property.neg_mem_iff]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    rw [(canonicalStructure Ag At).satisfies_and, ih₁ u, ih₂ u, u.property.and_mem_iff]
  | box a ψ ih =>
    rw [(canonicalStructure Ag At).satisfies_box]
    exact (forall₂_congr fun v _ ↦ ih v).trans (canonical_box_iff u a ψ)

/-- Canonical Satisfiability Theorem: every $\Lambda_{\mathrm{HMS}}$-consistent set of formulas is
jointly satisfiable at a world of the canonical unawareness structure. -/
theorem exists_structure_satisfies_of_hmsConsistent {Γ : Set (Formula Ag At)}
    (hΓ : HmsConsistent Γ) :
    ∃ (M : Structure.{u, v, max u v} Ag At) (w : M.World), ∀ φ ∈ Γ, M.Satisfies w φ := by
  have hsub : Γ ⊆ subLang (Set.univ : Set At) := by rw [subLang_univ]; exact Set.subset_univ Γ
  obtain ⟨Δ, hΓΔ, hΔ⟩ := exists_isRestrictedMCS_superset hsub hΓ
  let w : (canonicalStructure Ag At).World := ⟨(Δ, Set.univ), hΔ⟩
  exact ⟨canonicalStructure Ag At, w, fun φ hφ ↦
    (canonicalStructure_satisfies_iff w φ).mpr (hΓΔ hφ)⟩

/-- Strong Completeness of $\Lambda_{\mathrm{HMS}}$: three-valued semantic consequence across
unawareness structures implies finitary syntactic derivability. -/
theorem hmsLogic_stronglyComplete {Γ : Set (Formula Ag At)} {φ : Formula Ag At}
    (h : HmsEntails.{u, v, max u v} Γ φ) : HmsDerives Γ φ := by
  by_contra hnot
  have hcon : HmsConsistent (insert φ.neg Γ) := by
    by_contra hinc
    exact hnot <| hmsDerives_mp (hmsDerives_of_mem_hmsLogic Γ (taut_mem fun v ↦ by
      simp only [Formula.propEval_imp, Formula.propEval_neg]; exact Classical.not_not.mp))
      (not_hmsConsistent_insert_iff.mp hinc)
  have hsub : insert φ.neg Γ ⊆ subLang (Set.univ : Set At) := by
    rw [subLang_univ]; exact Set.subset_univ _
  obtain ⟨Δ, hΔ_sub, hΔ⟩ := exists_isRestrictedMCS_superset hsub hcon
  let w : (canonicalStructure Ag At).World := ⟨(Δ, Set.univ), hΔ⟩
  have hneg_sat : (canonicalStructure Ag At).Satisfies w φ.neg :=
    (canonicalStructure_satisfies_iff w φ.neg).mpr (hΔ_sub (Set.mem_insert _ _))
  have hdef : (canonicalStructure Ag At).DefinedAt w φ :=
    (canonicalStructure Ag At).definedAt_iff_satisfies_or_neg.mpr (Or.inr hneg_sat)
  have hsat : (canonicalStructure Ag At).Satisfies w φ :=
    h (canonicalStructure Ag At) w (fun ψ hψ ↦
      (canonicalStructure_satisfies_iff w ψ).mpr (hΔ_sub (Set.mem_insert_of_mem _ hψ))) hdef
  exact ((hΔ.neg_mem_iff φ).mp (hΔ_sub (Set.mem_insert _ _))).2
    ((canonicalStructure_satisfies_iff w φ).mp hsat)

/-- Equivalence of syntactic derivability and three-valued semantic consequence for
$\Lambda_{\mathrm{HMS}}$. -/
theorem hmsDerives_iff_hmsEntails {Γ : Set (Formula Ag At)} {φ : Formula Ag At} :
    HmsDerives Γ φ ↔ HmsEntails.{u, v, max u v} Γ φ :=
  ⟨hmsDerives_sound, hmsLogic_stronglyComplete⟩

/-- Soundness and Completeness Theorem for $\Lambda_{\mathrm{HMS}}$: a multimodal formula is
provable in $\Lambda_{\mathrm{HMS}}$ if and only if it is valid across all unawareness
structures. -/
theorem mem_hmsLogic_iff_validOnAll (φ : Formula Ag At) :
    φ ∈ hmsLogic Ag At ↔ ValidOnAll.{u, v, max u v} φ := by
  refine ⟨hmsLogic_sound, fun hval ↦ ?_⟩
  have hent : HmsEntails.{u, v, max u v} ∅ φ := fun M s _ hdef ↦
    (M.validInStructure_iff.mp (validOnAll_iff.mp hval M)) s hdef
  obtain ⟨l, hl, himp⟩ := hmsLogic_stronglyComplete hent
  cases l with
  | nil => exact mp_mem himp top_mem_hmsLogic
  | cons ψ _ => exact False.elim (hl ψ List.mem_cons_self)

end Completeness

end Unawareness
