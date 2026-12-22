module

public import PaperLib.ModelTheory.Decidability.ProofSystem
public import PaperLib.ModelTheory.Interpretation.SyntacticInterpretation

import TauCeti.ModelTheory.LanguageMap
import TauCeti.ModelTheory.Semantics
import TauCeti.ModelTheory.Syntax

/-!
# Definitional Extensions, Equivalence, and Induced Model Translations

This module formalizes definitional extensions
(`PaperLib.FirstOrder.Language.Theory.IsDefinitionalExtension`) and definitional equivalence
(`PaperLib.FirstOrder.Language.Theory.AreDefinitionallyEquivalent`) of
first-order theories across arbitrary signature universes, together with canonical symbol-graph
formulas, parameter-free universal closures, existence--uniqueness sentences, proof-theoretic
conservativity, induced `SyntacticInterpretation`s, formula/sentence translations, and
carrier-preserving model translations with exact round-trip recovery.

## Main definitions

- `PaperLib.FirstOrder.Language.funGraphFormula`, `PaperLib.FirstOrder.Language.relDefFormula`,
  `PaperLib.FirstOrder.Language.univCloseFin`, `PaperLib.FirstOrder.Language.univCloseFinAddOne`,
  `PaperLib.FirstOrder.Language.existsUniqueSentence`: canonical graph formulas, universal
  closures, and existence--uniqueness sentences.
- `PaperLib.FirstOrder.Language.Theory.IsDefinitionalExtension`,
  `PaperLib.FirstOrder.Language.Theory.AreDefinitionallyEquivalent`: definitional extensions and
  de Bouvère definitional equivalence (synonymy) via common definitional extensions.
- `PaperLib.FirstOrder.Language.Theory.mkDefinitionalInterp`,
  `PaperLib.FirstOrder.Language.Theory.definitionalInterp`,
  `PaperLib.FirstOrder.Language.Theory.translatedFormula`,
  `PaperLib.FirstOrder.Language.Theory.translatedSentence`,
  `PaperLib.FirstOrder.Language.Theory.translatedStructure`: induced syntactic interpretations,
  formula/sentence translations, and carrier-preserving translated structures.

## Main results

- `PaperLib.FirstOrder.Language.Theory.IsDefinitionalExtension.refl`,
  `PaperLib.FirstOrder.Language.Theory.IsDefinitionalExtension.models_onSentence_iff`,
  `PaperLib.FirstOrder.Language.Theory.IsDefinitionalExtension.provable_onSentence_iff`:
  reflexivity and semantic/proof-theoretic conservativity of definitional extensions.
- `PaperLib.FirstOrder.Language.Theory.AreDefinitionallyEquivalent.refl`,
  `PaperLib.FirstOrder.Language.Theory.AreDefinitionallyEquivalent.symm`: reflexivity and symmetry
  of definitional equivalence.
- `PaperLib.FirstOrder.Language.Theory.models_translatedSentence_iff`,
  `PaperLib.FirstOrder.Language.Theory.definitionalInterp_interprets`,
  `PaperLib.FirstOrder.Language.Theory.realize_translatedFormula_iff`,
  `PaperLib.FirstOrder.Language.Theory.translatedStructure_models`,
  `PaperLib.FirstOrder.Language.Theory.translatedStructure_roundTrip`: entailment preservation,
  satisfaction preservation, model translation, and exact round-trip recovery.

## References

- K. L. de Bouvère (1965), *Logical Synonymity*, Indagationes Mathematicae 27, pp. 622--629,
  `doi:10.1016/s1385-7258(65)50063-9`.
- Charles C. Pinter (1978), *Properties Preserved under Definitional Equivalence and
  Interpretations*, Zeitschrift für mathematische Logik und Grundlagen der Mathematik 24,
  pp. 481--488, `doi:10.1002/malq.19780243102`.
- Wilfrid Hodges (1993), *Model Theory*, Encyclopedia of Mathematics and its Applications 42,
  Cambridge University Press, `doi:10.1017/cbo9780511551574`.
- Herbert B. Enderton (2001), *A Mathematical Introduction to Logic*, 2nd ed., Academic Press,
  `doi:10.1016/c2009-0-22107-6`.
* Patrick Lutz, James Walsh, *A theory satisfying a strong version of Tennenbaum's theorem*,
  arXiv:2309.11598 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u u₁ u₂ u₃ v v₁ v₂ v₃ w

open FirstOrder
open FirstOrder.Language
open FirstOrder.Language.BoundedFormula

namespace PaperLib.FirstOrder.Language

/-! ### 1. Symbol-Graph Formulas, Universal Closures, and Existence--Uniqueness Sentences -/

section SyntaxHelpers

private lemma lhom_onBoundedFormula_castLE {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    (ι : L →ᴸ L') {α : Type*} {m n : ℕ} (h : m ≤ n) (φ : L.BoundedFormula α m) :
    ι.onBoundedFormula (φ.castLE h) = (ι.onBoundedFormula φ).castLE h := by
  induction φ generalizing n with
  | falsum => rfl
  | equal t₁ t₂ => simp [BoundedFormula.castLE, Term.bdEqual, LHom.onTerm_relabel]
  | rel R ts =>
    simp only [BoundedFormula.castLE, Relations.boundedFormula, LHom.onBoundedFormula,
      BoundedFormula.rel.injEq, heq_eq_eq, true_and]
    ext i; exact LHom.onTerm_relabel ι _ (ts i)
  | imp φ₁ φ₂ ih₁ ih₂ => simp [BoundedFormula.castLE, ih₁, ih₂]
  | all φ ih => exact congrArg BoundedFormula.all (ih (Nat.succ_le_succ h))

private lemma lhom_onBoundedFormula_relabel {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    (ι : L →ᴸ L') {α β : Type*} {n k : ℕ} (g : α → β ⊕ Fin n) (φ : L.BoundedFormula α k) :
    ι.onBoundedFormula (φ.relabel g) = (ι.onBoundedFormula φ).relabel g := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp [BoundedFormula.relabel, BoundedFormula.mapTermRel, Term.bdEqual]
  | rel R ts =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, Relations.boundedFormula,
      LHom.onBoundedFormula, BoundedFormula.rel.injEq, heq_eq_eq, true_and]
    exact ⟨rfl, funext fun i ↦ LHom.onTerm_relabel ι _ (ts i)⟩
  | imp φ₁ φ₂ ih₁ ih₂ => exact congrArg₂ BoundedFormula.imp ih₁ ih₂
  | all φ ih =>
    change (ι.onBoundedFormula ((φ.relabel g).castLE _)).all =
      (((ι.onBoundedFormula φ).relabel g).castLE _).all
    rw [lhom_onBoundedFormula_castLE, ih]

private lemma lhom_onBoundedFormula_relabelVars {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    (ι : L →ᴸ L') {δ α : Type*} {k : ℕ} (g : δ → α ⊕ Fin k) (φ : L.BoundedFormula δ 0) :
    ι.onBoundedFormula (relabelVars g φ) = relabelVars g (ι.onFormula φ) := by
  rw [relabelVars_def, lhom_onBoundedFormula_castLE, lhom_onBoundedFormula_relabel,
    ← relabelVars_def]; rfl

private lemma lhom_onBoundedFormula_alls {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    (ι : L →ᴸ L') {α : Type*} : ∀ {n : ℕ} (φ : L.BoundedFormula α n),
    ι.onFormula φ.alls = (ι.onBoundedFormula φ).alls
  | 0, _ => rfl
  | _ + 1, φ => lhom_onBoundedFormula_alls ι φ.all

private lemma lhom_onBoundedFormula_inf {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    (ι : L →ᴸ L') {α : Type*} {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    ι.onBoundedFormula (φ ⊓ ψ) = ι.onBoundedFormula φ ⊓ ι.onBoundedFormula ψ := rfl

private lemma lhom_onBoundedFormula_ex {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    (ι : L →ᴸ L') {α : Type*} {n : ℕ} (φ : L.BoundedFormula α (n + 1)) :
    ι.onBoundedFormula φ.ex = (ι.onBoundedFormula φ).ex := rfl

/-- The canonical `L`-formula `f(x₀, …, x_{n-1}) = y` with free variables `Fin n ⊕ Fin 1`,
representing the graph of an `n`-ary function symbol `f : L.Functions n`. -/
def funGraphFormula {L : Language.{u, v}} {n : ℕ} (f : L.Functions n) :
    L.Formula (Fin n ⊕ Fin 1) :=
  (Term.func f (fun i ↦ Term.var (Sum.inl i))).equal (Term.var (Sum.inr 0))

/-- Definitional unfolding of `funGraphFormula`. -/
lemma funGraphFormula_def {L : Language.{u, v}} {n : ℕ} (f : L.Functions n) :
    funGraphFormula f =
      (Term.func f (fun i ↦ Term.var (Sum.inl i))).equal (Term.var (Sum.inr 0)) := by
  unfold funGraphFormula; rfl

/-- Realization of `funGraphFormula f` at `v : Fin n ⊕ Fin 1 → M`. -/
@[simp, grind =]
theorem realize_funGraphFormula_apply {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    (f : L.Functions n) (v : Fin n ⊕ Fin 1 → M) :
    (funGraphFormula f).Realize v ↔ Structure.funMap f (v ∘ Sum.inl) = v (Sum.inr 0) := by
  simp [funGraphFormula, Term.realize]; rfl

/-- Realization of `funGraphFormula f` under `Sum.elim x (fun _ ↦ y)` coincides with
`Structure.funMap f x = y`. -/
theorem realize_funGraphFormula {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    (f : L.Functions n) (x : Fin n → M) (y : M) :
    (funGraphFormula f).Realize (Sum.elim x (fun _ ↦ y)) ↔ Structure.funMap f x = y := by
  simp [funGraphFormula, Term.realize]

/-- Pushing `funGraphFormula f` forward along a language homomorphism `ι` yields
`funGraphFormula (ι.onFunction f)`. -/
@[simp, grind =]
theorem onFormula_funGraphFormula {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    (ι : L →ᴸ L') {n : ℕ} (f : L.Functions n) :
    ι.onFormula (funGraphFormula f) = funGraphFormula (ι.onFunction f) := by
  simp [funGraphFormula, LHom.onFormula, Term.equal, Term.bdEqual, Term.relabel]

/-- The canonical `L`-formula `R(x₀, …, x_{n-1})` with free variables `Fin n`, representing an
`n`-ary relation symbol `R : L.Relations n`. -/
def relDefFormula {L : Language.{u, v}} {n : ℕ} (R : L.Relations n) : L.Formula (Fin n) :=
  R.formula Term.var

/-- Definitional unfolding of `relDefFormula`. -/
lemma relDefFormula_def {L : Language.{u, v}} {n : ℕ} (R : L.Relations n) :
    relDefFormula R = R.formula Term.var := by
  unfold relDefFormula; rfl

/-- Realization of `relDefFormula R` at `x : Fin n → M` coincides with `Structure.RelMap R x`. -/
@[simp, grind =]
theorem realize_relDefFormula {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    (R : L.Relations n) (x : Fin n → M) :
    (relDefFormula R).Realize x ↔ Structure.RelMap R x := by
  simp [relDefFormula, Formula.realize_rel, Term.realize]

/-- Pushing `relDefFormula R` forward along a language homomorphism `ι` yields
`relDefFormula (ι.onRelation R)`. -/
@[simp, grind =]
theorem onFormula_relDefFormula {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    (ι : L →ᴸ L') {n : ℕ} (R : L.Relations n) :
    ι.onFormula (relDefFormula R) = relDefFormula (ι.onRelation R) := by
  simp [relDefFormula, LHom.onFormula, Relations.formula, Relations.boundedFormula,
    Term.relabel, Function.comp_def]

/-- Universal closure of an `L`-formula with `n` free variables `Fin n`, formed without choice by
moving free variables into bound variables and wrapping with `BoundedFormula.alls`. -/
def univCloseFin {L : Language.{u, v}} {n : ℕ} (φ : L.Formula (Fin n)) : L.Sentence :=
  (relabelVars Sum.inr φ).alls

/-- Definitional unfolding of `univCloseFin`. -/
lemma univCloseFin_def {L : Language.{u, v}} {n : ℕ} (φ : L.Formula (Fin n)) :
    univCloseFin φ = (relabelVars Sum.inr φ).alls := by
  unfold univCloseFin; rfl

/-- Satisfaction of `univCloseFin φ` in `M` holds iff `φ` holds at all `x : Fin n → M`. -/
@[simp, grind =]
theorem realize_univCloseFin {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    (φ : L.Formula (Fin n)) : M ⊨ univCloseFin φ ↔ ∀ x : Fin n → M, φ.Realize x := by
  rw [univCloseFin_def, Sentence.realize_alls]
  refine forall_congr' fun x ↦ ?_
  rw [realize_relabelVars]; rfl

/-- Language homomorphisms commute with `univCloseFin`. -/
@[simp, grind =]
theorem onSentence_univCloseFin {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    (ι : L →ᴸ L') {n : ℕ} (φ : L.Formula (Fin n)) :
    ι.onSentence (univCloseFin φ) = univCloseFin (ι.onFormula φ) := by
  rw [univCloseFin_def, LHom.onSentence, lhom_onBoundedFormula_alls,
    lhom_onBoundedFormula_relabelVars]; rfl

/-- Universal closure of an `L`-formula with free variables `Fin n ⊕ Fin 1`, asserting
`∀ x y, φ(x, y)`. -/
def univCloseFinAddOne {L : Language.{u, v}} {n : ℕ} (φ : L.Formula (Fin n ⊕ Fin 1)) :
    L.Sentence :=
  univCloseFin (Formula.relabel finSumFinEquiv φ)

/-- Definitional unfolding of `univCloseFinAddOne`. -/
lemma univCloseFinAddOne_def {L : Language.{u, v}} {n : ℕ} (φ : L.Formula (Fin n ⊕ Fin 1)) :
    univCloseFinAddOne φ = univCloseFin (Formula.relabel finSumFinEquiv φ) := by
  unfold univCloseFinAddOne; rfl

/-- Satisfaction of `univCloseFinAddOne φ` in `M` holds iff `φ.Realize (Sum.elim x (fun _ ↦ y))`
for all `x : Fin n → M` and `y : M`. -/
@[simp, grind =]
theorem realize_univCloseFinAddOne {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    (φ : L.Formula (Fin n ⊕ Fin 1)) :
    M ⊨ univCloseFinAddOne φ ↔
      ∀ (x : Fin n → M) (y : M), φ.Realize (Sum.elim x (fun _ ↦ y)) := by
  rw [univCloseFinAddOne_def, realize_univCloseFin]
  constructor
  · intro h x y
    have hz := h (Sum.elim x (fun _ ↦ y) ∘ finSumFinEquiv.symm)
    rw [Formula.realize_relabel] at hz
    have hcomp : ((Sum.elim x (fun _ : Fin 1 ↦ y) ∘ ⇑finSumFinEquiv.symm) ∘ ⇑finSumFinEquiv) =
        Sum.elim x (fun _ ↦ y) := by ext u; simp
    rwa [hcomp] at hz
  · intro h z
    rw [Formula.realize_relabel]
    have hsub : z ∘ finSumFinEquiv =
        Sum.elim (fun i ↦ z (finSumFinEquiv (.inl i)))
          (fun _ ↦ z (finSumFinEquiv (.inr 0))) := by
      ext u; rcases u with i | j
      · rfl
      · rw [Fin.eq_zero j]; rfl
    rw [hsub]; exact h _ _

/-- Language homomorphisms commute with `univCloseFinAddOne`. -/
@[simp, grind =]
theorem onSentence_univCloseFinAddOne {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    (ι : L →ᴸ L') {n : ℕ} (φ : L.Formula (Fin n ⊕ Fin 1)) :
    ι.onSentence (univCloseFinAddOne φ) = univCloseFinAddOne (ι.onFormula φ) := by
  rw [univCloseFinAddOne_def, onSentence_univCloseFin, univCloseFinAddOne_def]
  exact congrArg univCloseFin (lhom_onBoundedFormula_relabel ι (Sum.inl ∘ finSumFinEquiv) φ)

/-- Sentence `∀ x : Fin n, ∃! y, φ(x, y)` asserting existence and uniqueness of a functional
witness defined by `φ : L.Formula (Fin n ⊕ Fin 1)`. -/
def existsUniqueSentence {L : Language.{u, v}} {n : ℕ} (φ : L.Formula (Fin n ⊕ Fin 1)) :
    L.Sentence :=
  let φ₁ : L.BoundedFormula Empty (n + 1) :=
    relabelVars (Sum.elim (fun i : Fin n ↦ Sum.inr i.castSucc) (fun _ ↦ Sum.inr (Fin.last n))) φ
  let φ₂ : L.BoundedFormula Empty (n + 2) :=
    relabelVars (Sum.elim (fun i : Fin n ↦ Sum.inr i.castSucc.castSucc)
      (fun _ ↦ Sum.inr (Fin.last n).castSucc)) φ
  let φ₃ : L.BoundedFormula Empty (n + 2) :=
    relabelVars (Sum.elim (fun i : Fin n ↦ Sum.inr i.castSucc.castSucc)
      (fun _ ↦ Sum.inr (Fin.last (n + 1)))) φ
  let uniq : L.BoundedFormula Empty (n + 2) :=
    (φ₂ ⊓ φ₃) ⟹
      ((&((Fin.last n).castSucc) : L.Term (Empty ⊕ Fin (n + 2))).bdEqual (&(Fin.last (n + 1))))
  (φ₁.ex ⊓ uniq.all.all).alls

/-- Satisfaction of `existsUniqueSentence φ` in `M` is equivalent to
`∀ x : Fin n → M, ∃! y : M, φ.Realize (Sum.elim x (fun _ ↦ y))`. -/
@[simp, grind =]
theorem realize_existsUniqueSentence {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    (φ : L.Formula (Fin n ⊕ Fin 1)) :
    M ⊨ existsUniqueSentence φ ↔
      ∀ x : Fin n → M, ∃! y : M, φ.Realize (Sum.elim x (fun _ ↦ y)) := by
  rw [existsUniqueSentence, Sentence.realize_alls]
  refine forall_congr' fun x ↦ ?_
  simp only [realize_inf, realize_ex, realize_all, realize_imp, realize_bdEqual,
    realize_relabelVars, Function.comp_apply, Term.realize_var, Sum.elim_inr]
  have h1 : ∀ y : M,
      (Sum.elim Empty.elim (Fin.snoc x y) ∘
        Sum.elim (fun i : Fin n ↦ Sum.inr i.castSucc)
          (fun _ : Fin 1 ↦ Sum.inr (Fin.last n))) =
        Sum.elim x (fun _ : Fin 1 ↦ y) := fun y ↦ by ext u; rcases u with i | _ <;> simp
  have h2 : ∀ y₁ y₂ : M,
      (Sum.elim Empty.elim (Fin.snoc (Fin.snoc x y₁) y₂) ∘
        Sum.elim (fun i : Fin n ↦ Sum.inr i.castSucc.castSucc)
          (fun _ : Fin 1 ↦ Sum.inr (Fin.last n).castSucc)) =
        Sum.elim x (fun _ : Fin 1 ↦ y₁) := fun y₁ y₂ ↦ by ext u; rcases u with i | _ <;> simp
  have h3 : ∀ y₁ y₂ : M,
      (Sum.elim Empty.elim (Fin.snoc (Fin.snoc x y₁) y₂) ∘
        Sum.elim (fun i : Fin n ↦ Sum.inr i.castSucc.castSucc)
          (fun _ : Fin 1 ↦ Sum.inr (Fin.last (n + 1)))) =
        Sum.elim x (fun _ : Fin 1 ↦ y₂) := fun y₁ y₂ ↦ by ext u; rcases u with i | _ <;> simp
  simp only [h1, h2, h3, Fin.snoc_castSucc, Fin.snoc_last]
  exact ⟨fun ⟨⟨y, hy⟩, hu⟩ ↦ ⟨y, hy, fun y' hy' ↦ (hu y y' ⟨hy, hy'⟩).symm⟩,
    fun ⟨y, hy, hu⟩ ↦ ⟨⟨y, hy⟩, fun y₁ y₂ ⟨hy₁, hy₂⟩ ↦ (hu y₁ hy₁).trans (hu y₂ hy₂).symm⟩⟩

/-- Language homomorphisms commute with `existsUniqueSentence`. -/
@[simp, grind =]
theorem onSentence_existsUniqueSentence {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    (ι : L →ᴸ L') {n : ℕ} (φ : L.Formula (Fin n ⊕ Fin 1)) :
    ι.onSentence (existsUniqueSentence φ) = existsUniqueSentence (ι.onFormula φ) := by
  unfold existsUniqueSentence
  rw [LHom.onSentence, lhom_onBoundedFormula_alls, lhom_onBoundedFormula_inf,
    lhom_onBoundedFormula_ex]
  simp only [LHom.onBoundedFormula, lhom_onBoundedFormula_inf,
    lhom_onBoundedFormula_relabelVars, Term.bdEqual, Function.comp_apply, LHom.onTerm]

end SyntaxHelpers

/-! ### 2. Definitional Extensions and Definitional Equivalence -/

namespace Theory

open _root_.FirstOrder.Language.Theory

section DefinitionalExtension

variable {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}

/-- A language homomorphism `ι : L →ᴸ L'` makes `T' : L'.Theory` a *definitional extension* of
`T : L.Theory` if `ι` is symbol-wise injective, `ι.onTheory T ⊆ T'`, `T'` is conservative over `T`,
and every function and relation symbol of `L'` is explicitly definable in `L` modulo `T'`. -/
@[expose] def IsDefinitionalExtension (ι : L →ᴸ L') (T : L.Theory) (T' : L'.Theory) : Prop :=
  ι.Injective ∧
    ι.onTheory T ⊆ T' ∧
    (∀ σ : L.Sentence, T' ⊨ᵇ ι.onSentence σ ↔ T ⊨ᵇ σ) ∧
    (∀ {n : ℕ} (f : L'.Functions n),
      ∃ φ : L.Formula (Fin n ⊕ Fin 1), T' ⊨ᵇ (funGraphFormula f).iff (ι.onFormula φ)) ∧
    (∀ {n : ℕ} (R : L'.Relations n),
      ∃ ψ : L.Formula (Fin n), T' ⊨ᵇ (relDefFormula R).iff (ι.onFormula ψ))

/-- Definitional unfolding of `Theory.IsDefinitionalExtension`. -/
lemma isDefinitionalExtension_def (ι : L →ᴸ L') (T : L.Theory) (T' : L'.Theory) :
    IsDefinitionalExtension ι T T' =
      (ι.Injective ∧
        ι.onTheory T ⊆ T' ∧
        (∀ σ : L.Sentence, T' ⊨ᵇ ι.onSentence σ ↔ T ⊨ᵇ σ) ∧
        (∀ {n : ℕ} (f : L'.Functions n),
          ∃ φ : L.Formula (Fin n ⊕ Fin 1), T' ⊨ᵇ (funGraphFormula f).iff (ι.onFormula φ)) ∧
        (∀ {n : ℕ} (R : L'.Relations n),
          ∃ ψ : L.Formula (Fin n), T' ⊨ᵇ (relDefFormula R).iff (ι.onFormula ψ))) := rfl

/-- Characterization of `Theory.IsDefinitionalExtension`. -/
@[grind =]
lemma isDefinitionalExtension_iff (ι : L →ᴸ L') (T : L.Theory) (T' : L'.Theory) :
    IsDefinitionalExtension ι T T' ↔
      ι.Injective ∧
        ι.onTheory T ⊆ T' ∧
        (∀ σ : L.Sentence, T' ⊨ᵇ ι.onSentence σ ↔ T ⊨ᵇ σ) ∧
        (∀ {n : ℕ} (f : L'.Functions n),
          ∃ φ : L.Formula (Fin n ⊕ Fin 1), T' ⊨ᵇ (funGraphFormula f).iff (ι.onFormula φ)) ∧
        (∀ {n : ℕ} (R : L'.Relations n),
          ∃ ψ : L.Formula (Fin n), T' ⊨ᵇ (relDefFormula R).iff (ι.onFormula ψ)) := Iff.rfl

/-- Symbol-wise injectivity of a definitional extension. -/
theorem IsDefinitionalExtension.injective {ι : L →ᴸ L'} {T : L.Theory} {T' : L'.Theory}
    (h : IsDefinitionalExtension ι T T') : ι.Injective := h.1

/-- Axiom inclusion `ι.onTheory T ⊆ T'` of a definitional extension. -/
theorem IsDefinitionalExtension.onTheory_subset {ι : L →ᴸ L'} {T : L.Theory} {T' : L'.Theory}
    (h : IsDefinitionalExtension ι T T') : ι.onTheory T ⊆ T' := h.2.1

/-- Semantic conservativity `T' ⊨ᵇ ι.onSentence σ ↔ T ⊨ᵇ σ` of a definitional extension. -/
theorem IsDefinitionalExtension.models_onSentence_iff {ι : L →ᴸ L'} {T : L.Theory}
    {T' : L'.Theory} (h : IsDefinitionalExtension ι T T') (σ : L.Sentence) :
    T' ⊨ᵇ ι.onSentence σ ↔ T ⊨ᵇ σ := h.2.2.1 σ

/-- Proof-theoretic conservativity `Provable T' (ι.onSentence σ) ↔ Provable T σ` via Gödel's
completeness theorem. -/
theorem IsDefinitionalExtension.provable_onSentence_iff {ι : L →ᴸ L'} {T : L.Theory}
    {T' : L'.Theory} (h : IsDefinitionalExtension ι T T') (σ : L.Sentence) :
    Provable T' (ι.onSentence σ) ↔ Provable T σ :=
  (provable_iff_models T' (ι.onSentence σ)).trans
    ((h.models_onSentence_iff σ).trans (provable_iff_models T σ).symm)

/-- Explicit `L`-definition of any function symbol `f : L'.Functions n` modulo `T'`. -/
theorem IsDefinitionalExtension.exists_fun_def {ι : L →ᴸ L'} {T : L.Theory} {T' : L'.Theory}
    (h : IsDefinitionalExtension ι T T') {n : ℕ} (f : L'.Functions n) :
    ∃ φ : L.Formula (Fin n ⊕ Fin 1), T' ⊨ᵇ (funGraphFormula f).iff (ι.onFormula φ) := h.2.2.2.1 f

/-- Explicit `L`-definition of any relation symbol `R : L'.Relations n` modulo `T'`. -/
theorem IsDefinitionalExtension.exists_rel_def {ι : L →ᴸ L'} {T : L.Theory} {T' : L'.Theory}
    (h : IsDefinitionalExtension ι T T') {n : ℕ} (R : L'.Relations n) :
    ∃ ψ : L.Formula (Fin n), T' ⊨ᵇ (relDefFormula R).iff (ι.onFormula ψ) := h.2.2.2.2 R

private lemma id_onFormula_eq {L : Language.{u, v}} {α : Type*} (φ : L.Formula α) :
    (LHom.id L).onFormula φ = φ := by
  change ((LHom.id L).onBoundedFormula : L.BoundedFormula α 0 → L.BoundedFormula α 0) φ = φ
  rw [LHom.id_onBoundedFormula]; rfl

private lemma id_onSentence_eq {L : Language.{u, v}} (σ : L.Sentence) :
    (LHom.id L).onSentence σ = σ :=
  id_onFormula_eq σ

/-- Every theory `T` is a definitional extension of itself along `LHom.id L`. -/
theorem IsDefinitionalExtension.refl (T : L.Theory) :
    IsDefinitionalExtension (LHom.id L) T T := by
  refine ⟨⟨fun h ↦ h, fun h ↦ h⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨σ₀, hσ₀, rfl⟩; rwa [id_onSentence_eq]
  · intro σ; rw [id_onSentence_eq]
  · intro n f
    refine ⟨funGraphFormula f, models_formula_iff.2 fun M v ↦ ?_⟩
    rw [id_onFormula_eq, Formula.realize_iff]
  · intro n R
    refine ⟨relDefFormula R, models_formula_iff.2 fun M v ↦ ?_⟩
    rw [id_onFormula_eq, Formula.realize_iff]

end DefinitionalExtension

section DefinitionalEquivalenceDef

/-- Two first-order theories `T₁ : L₁.Theory` and `T₂ : L₂.Theory` are *definitionally
equivalent* (`Theory.AreDefinitionallyEquivalent T₁ T₂`) if they admit a common definitional
extension `T'' : L''.Theory` in a language `L'' : Language.{max u₁ u₂, max v₁ v₂}` along language
maps `ι₁ : L₁ →ᴸ L''` and `ι₂ : L₂ →ᴸ L''`. -/
@[expose] def AreDefinitionallyEquivalent {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  ∃ (L'' : Language.{max u₁ u₂, max v₁ v₂}) (ι₁ : L₁ →ᴸ L'') (ι₂ : L₂ →ᴸ L'')
    (T'' : L''.Theory),
    IsDefinitionalExtension ι₁ T₁ T'' ∧ IsDefinitionalExtension ι₂ T₂ T''

/-- Definitional unfolding of `Theory.AreDefinitionallyEquivalent`. -/
lemma areDefinitionallyEquivalent_def {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (T₁ : L₁.Theory) (T₂ : L₂.Theory) :
    AreDefinitionallyEquivalent T₁ T₂ =
      (∃ (L'' : Language.{max u₁ u₂, max v₁ v₂}) (ι₁ : L₁ →ᴸ L'') (ι₂ : L₂ →ᴸ L'')
        (T'' : L''.Theory),
        IsDefinitionalExtension ι₁ T₁ T'' ∧ IsDefinitionalExtension ι₂ T₂ T'') := rfl

/-- Characterization of `Theory.AreDefinitionallyEquivalent`. -/
@[grind =]
lemma areDefinitionallyEquivalent_iff {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (T₁ : L₁.Theory) (T₂ : L₂.Theory) :
    AreDefinitionallyEquivalent T₁ T₂ ↔
      ∃ (L'' : Language.{max u₁ u₂, max v₁ v₂}) (ι₁ : L₁ →ᴸ L'') (ι₂ : L₂ →ᴸ L'')
        (T'' : L''.Theory),
        IsDefinitionalExtension ι₁ T₁ T'' ∧ IsDefinitionalExtension ι₂ T₂ T'' := Iff.rfl

/-- Reflexivity of `Theory.AreDefinitionallyEquivalent`. -/
@[refl]
theorem AreDefinitionallyEquivalent.refl {L : Language.{u, v}} (T : L.Theory) :
    AreDefinitionallyEquivalent T T :=
  ⟨L, LHom.id L, LHom.id L, T, IsDefinitionalExtension.refl T, IsDefinitionalExtension.refl T⟩

/-- Symmetry of `Theory.AreDefinitionallyEquivalent`. -/
@[symm]
theorem AreDefinitionallyEquivalent.symm {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (h : AreDefinitionallyEquivalent T₁ T₂) :
    AreDefinitionallyEquivalent T₂ T₁ := by
  obtain ⟨L'', ι₁, ι₂, T'', h₁, h₂⟩ := h
  exact ⟨L'', ι₂, ι₁, T'', h₂, h₁⟩

end DefinitionalEquivalenceDef

/-! ### 3. Induced Syntactic Interpretations, Model Translations, and Round-Trip Compatibility -/

section Translations

lemma models_fun_def_existsUnique {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {L'' : Language.{u₃, v₃}} {ι₁ : L₁ →ᴸ L''} {ι₂ : L₂ →ᴸ L''}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} {T'' : L''.Theory}
    (_h₁ : IsDefinitionalExtension ι₁ T₁ T'') (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    {n : ℕ} (f : L₁.Functions n) :
    ∃ φ : L₂.Formula (Fin n ⊕ Fin 1),
      (T'' ⊨ᵇ (funGraphFormula (ι₁.onFunction f)).iff (ι₂.onFormula φ)) ∧
      (T₂ ⊨ᵇ existsUniqueSentence φ) := by
  obtain ⟨φ, hφ⟩ := h₂.exists_fun_def (ι₁.onFunction f)
  refine ⟨φ, hφ, (h₂.models_onSentence_iff (existsUniqueSentence φ)).1 ?_⟩
  rw [onSentence_existsUniqueSentence, models_sentence_iff]
  intro M''
  rw [realize_existsUniqueSentence]
  intro x
  let y₀ := Structure.funMap (ι₁.onFunction f) x
  refine ⟨y₀, ?_, fun y hy ↦ ?_⟩
  · have hM := hφ.realize_formula (M := M'') (v := Sum.elim x (fun _ ↦ y₀))
    rw [Formula.realize_iff, realize_funGraphFormula] at hM
    exact hM.1 rfl
  · have hM := hφ.realize_formula (M := M'') (v := Sum.elim x (fun _ ↦ y))
    rw [Formula.realize_iff, realize_funGraphFormula] at hM
    exact (hM.2 hy).symm

/-- Builds a full-domain identity-equality `SyntacticInterpretation L₂ L₁` from explicit
function and relation defining formulas `funDef` and `relDef`. -/
def mkDefinitionalInterp {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (funDef : ∀ {n : ℕ}, L₁.Functions n → L₂.Formula (Fin n ⊕ Fin 1))
    (relDef : ∀ {n : ℕ}, L₁.Relations n → L₂.Formula (Fin n)) :
    L₂.SyntacticInterpretation L₁ where
  domFormula := ⊤
  eqFormula := Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)
  funFormula := funDef
  relFormula := relDef

@[simp]
lemma mkDefinitionalInterp_domFormula {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (funDef : ∀ {n : ℕ}, L₁.Functions n → L₂.Formula (Fin n ⊕ Fin 1))
    (relDef : ∀ {n : ℕ}, L₁.Relations n → L₂.Formula (Fin n)) :
    (mkDefinitionalInterp funDef relDef).domFormula = ⊤ := by
  unfold mkDefinitionalInterp; rfl

@[simp]
lemma mkDefinitionalInterp_eqFormula {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (funDef : ∀ {n : ℕ}, L₁.Functions n → L₂.Formula (Fin n ⊕ Fin 1))
    (relDef : ∀ {n : ℕ}, L₁.Relations n → L₂.Formula (Fin n)) :
    (mkDefinitionalInterp funDef relDef).eqFormula =
      Term.var (Sum.inl 0) =' Term.var (Sum.inl 1) := by
  unfold mkDefinitionalInterp; rfl

@[simp]
lemma mkDefinitionalInterp_funFormula {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (funDef : ∀ {n : ℕ}, L₁.Functions n → L₂.Formula (Fin n ⊕ Fin 1))
    (relDef : ∀ {n : ℕ}, L₁.Relations n → L₂.Formula (Fin n))
    {n : ℕ} (f : L₁.Functions n) :
    (mkDefinitionalInterp funDef relDef).funFormula f = funDef f := by
  unfold mkDefinitionalInterp; rfl

@[simp]
lemma mkDefinitionalInterp_relFormula {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (funDef : ∀ {n : ℕ}, L₁.Functions n → L₂.Formula (Fin n ⊕ Fin 1))
    (relDef : ∀ {n : ℕ}, L₁.Relations n → L₂.Formula (Fin n))
    {n : ℕ} (R : L₁.Relations n) :
    (mkDefinitionalInterp funDef relDef).relFormula R = relDef R := by
  unfold mkDefinitionalInterp; rfl

/-- The domain `I.domSet M` of any `mkDefinitionalInterp` is `Set.univ`. -/
@[simp, grind =]
lemma domSet_mkDefinitionalInterp {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (funDef : ∀ {n : ℕ}, L₁.Functions n → L₂.Formula (Fin n ⊕ Fin 1))
    (relDef : ∀ {n : ℕ}, L₁.Relations n → L₂.Formula (Fin n))
    (M : Type w) [L₂.Structure M] :
    (mkDefinitionalInterp funDef relDef).domSet M = Set.univ := by
  ext a; simp only [SyntacticInterpretation.mem_domSet_iff, mkDefinitionalInterp_domFormula,
    BoundedFormula.realize_top, Set.mem_univ]

/-- Any `mkDefinitionalInterp` whose defining formulas hold in `ι₁.reduct M''` and `ι₂.reduct M''`
interprets `ι₁.reduct M''` inside `ι₂.reduct M''` along `_root_.id`. -/
lemma mkDefinitionalInterp_interprets_reducts {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {L'' : Language.{u₃, v₃}} {ι₁ : L₁ →ᴸ L''} {ι₂ : L₂ →ᴸ L''} {T'' : L''.Theory}
    (funDef : ∀ {n : ℕ}, L₁.Functions n → L₂.Formula (Fin n ⊕ Fin 1))
    (relDef : ∀ {n : ℕ}, L₁.Relations n → L₂.Formula (Fin n))
    (hfun : ∀ {n : ℕ} (f : L₁.Functions n),
      T'' ⊨ᵇ (funGraphFormula (ι₁.onFunction f)).iff (ι₂.onFormula (funDef f)))
    (hrel : ∀ {n : ℕ} (R : L₁.Relations n),
      T'' ⊨ᵇ (relDefFormula (ι₁.onRelation R)).iff (ι₂.onFormula (relDef R)))
    (M'' : Type w) [L''.Structure M''] [M'' ⊨ T''] [Nonempty M''] :
    @SyntacticInterpretation.Interprets L₂ L₁ (mkDefinitionalInterp funDef relDef)
      M'' (ι₂.reduct M'') M'' (ι₁.reduct M'') _root_.id := by
  let _ : L₂.Structure M'' := ι₂.reduct M''
  let _ : L₁.Structure M'' := ι₁.reduct M''
  refine ⟨fun b ↦ ⟨b, by simp, rfl⟩, fun {a₁ a₂} _ _ ↦ ?_,
    fun {n} f zs y _ _ ↦ ?_, fun {n} R zs _ ↦ ?_⟩
  · have h1 : (Fin.cases a₁ (fun _ : Fin 1 ↦ a₂) (1 : Fin 2) : M'') = a₂ := rfl
    simp [Term.realize, h1]
  · have hM := (hfun f).realize_formula (M := M'') (v := Sum.elim zs (fun _ ↦ y))
    rw [Formula.realize_iff, realize_funGraphFormula, LHom.realize_onFormula] at hM
    exact hM.symm
  · have hM := (hrel R).realize_formula (M := M'') (v := zs)
    rw [Formula.realize_iff, realize_relDefFormula, LHom.realize_onFormula] at hM
    exact hM.symm

section PairDefs

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L'' : Language.{u₃, v₃}}
variable {ι₁ : L₁ →ᴸ L''} {ι₂ : L₂ →ᴸ L''} {T₁ : L₁.Theory} {T₂ : L₂.Theory} {T'' : L''.Theory}

/-- Chosen `L₂`-formula defining `f : L₁.Functions n` modulo `T''` and `T₂`. -/
noncomputable def chosenFunDef (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'') {n : ℕ} (f : L₁.Functions n) :
    L₂.Formula (Fin n ⊕ Fin 1) :=
  (models_fun_def_existsUnique h₁ h₂ f).choose

lemma chosenFunDef_spec (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'') {n : ℕ} (f : L₁.Functions n) :
    (T'' ⊨ᵇ (funGraphFormula (ι₁.onFunction f)).iff
        (ι₂.onFormula (chosenFunDef h₁ h₂ f))) ∧
      (T₂ ⊨ᵇ existsUniqueSentence (chosenFunDef h₁ h₂ f)) :=
  (models_fun_def_existsUnique h₁ h₂ f).choose_spec

/-- Chosen `L₂`-formula defining `R : L₁.Relations n` modulo `T''`. -/
noncomputable def chosenRelDef (_h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'') {n : ℕ} (R : L₁.Relations n) :
    L₂.Formula (Fin n) :=
  (h₂.exists_rel_def (ι₁.onRelation R)).choose

lemma chosenRelDef_spec (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'') {n : ℕ} (R : L₁.Relations n) :
    T'' ⊨ᵇ (relDefFormula (ι₁.onRelation R)).iff (ι₂.onFormula (chosenRelDef h₁ h₂ R)) :=
  (h₂.exists_rel_def (ι₁.onRelation R)).choose_spec

/-- The canonical `SyntacticInterpretation L₂ L₁` induced by a pair of definitional extensions
`h₁ : IsDefinitionalExtension ι₁ T₁ T''` and `h₂ : IsDefinitionalExtension ι₂ T₂ T''`, with
full-universe domain `⊤` and equality `v₀ =' v₁`. -/
noncomputable def definitionalInterp (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'') : L₂.SyntacticInterpretation L₁ :=
  mkDefinitionalInterp (chosenFunDef h₁ h₂) (chosenRelDef h₁ h₂)

/-- Definitional unfolding of `definitionalInterp`. -/
lemma definitionalInterp_def (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'') :
    definitionalInterp h₁ h₂ = mkDefinitionalInterp (chosenFunDef h₁ h₂) (chosenRelDef h₁ h₂) := by
  unfold definitionalInterp; rfl

/-- Domain formula of `definitionalInterp h₁ h₂` is `⊤`. -/
@[simp, grind =]
lemma definitionalInterp_domFormula (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'') :
    (definitionalInterp h₁ h₂).domFormula = ⊤ := by
  unfold definitionalInterp mkDefinitionalInterp; rfl

/-- Equality formula of `definitionalInterp h₁ h₂` is
`Term.var (Sum.inl 0) =' Term.var (Sum.inl 1)`. -/
@[simp, grind =]
lemma definitionalInterp_eqFormula (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'') :
    (definitionalInterp h₁ h₂).eqFormula = Term.var (Sum.inl 0) =' Term.var (Sum.inl 1) := by
  unfold definitionalInterp mkDefinitionalInterp; rfl

/-- Every function symbol `f : L₁.Functions n` satisfies existence and uniqueness of its
`L₂`-definition in `T₂`. -/
theorem models_existsUnique_funFormula (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'') {n : ℕ} (f : L₁.Functions n) :
    T₂ ⊨ᵇ existsUniqueSentence ((definitionalInterp h₁ h₂).funFormula f) :=
  (chosenFunDef_spec h₁ h₂ f).2

/-- Syntactic translation of an `L₁`-bounded formula along `definitionalInterp h₁ h₂`. -/
noncomputable def translatedFormula (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'') {α : Type*} {k : ℕ}
    (φ : L₁.BoundedFormula α k) : L₂.BoundedFormula α k :=
  (definitionalInterp h₁ h₂).translateFormula false φ

/-- Definitional unfolding of `translatedFormula`. -/
lemma translatedFormula_def (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'') {α : Type*} {k : ℕ}
    (φ : L₁.BoundedFormula α k) :
    translatedFormula h₁ h₂ φ = (definitionalInterp h₁ h₂).translateFormula false φ := by
  unfold translatedFormula; rfl

/-- Syntactic translation of an `L₁`-sentence along `definitionalInterp h₁ h₂`. -/
noncomputable def translatedSentence (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'') (σ : L₁.Sentence) : L₂.Sentence :=
  (definitionalInterp h₁ h₂).translateSentence σ

/-- Definitional unfolding of `translatedSentence`. -/
lemma translatedSentence_def (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'') (σ : L₁.Sentence) :
    translatedSentence h₁ h₂ σ = (definitionalInterp h₁ h₂).translateSentence σ := by
  unfold translatedSentence; rfl

/-- In any model `M''` of `T''`, `definitionalInterp h₁ h₂` interprets `ι₁.reduct M''` inside
`ι₂.reduct M''` along `_root_.id`. -/
theorem definitionalInterp_interprets_reducts (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M'' : Type w) [L''.Structure M''] [M'' ⊨ T''] [Nonempty M''] :
    @SyntacticInterpretation.Interprets L₂ L₁ (definitionalInterp h₁ h₂)
      M'' (ι₂.reduct M'') M'' (ι₁.reduct M'') _root_.id :=
  mkDefinitionalInterp_interprets_reducts (chosenFunDef h₁ h₂) (chosenRelDef h₁ h₂)
    (fun f ↦ (chosenFunDef_spec h₁ h₂ f).1) (chosenRelDef_spec h₁ h₂) M''

/-- In any model `M''` of `T''`, a bounded formula `φ` and its translation
`(definitionalInterp h₁ h₂).translateFormula b φ` agree identically along `ι₁` and `ι₂`. -/
theorem realize_onBoundedFormula_translateFormula_iff
    (h₁ : IsDefinitionalExtension ι₁ T₁ T'') (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M'' : Type w) [L''.Structure M''] [M'' ⊨ T''] [Nonempty M'']
    (b : Bool) {α : Type*} {k : ℕ} (φ : L₁.BoundedFormula α k) (v : α → M'') (xs : Fin k → M'') :
    (ι₂.onBoundedFormula ((definitionalInterp h₁ h₂).translateFormula b φ)).Realize v xs ↔
      (ι₁.onBoundedFormula φ).Realize v xs := by
  let _ : L₂.Structure M'' := ι₂.reduct M''
  let _ : L₁.Structure M'' := ι₁.reduct M''
  have hI := definitionalInterp_interprets_reducts h₁ h₂ M''
  have htr := (definitionalInterp h₁ h₂).realize_translateFormula_iff hI φ b
    (v := v) (fun _ ↦ by simp) (xs := xs) (fun _ ↦ by simp)
  simpa only [Function.id_comp, LHom.realize_onBoundedFormula] using htr

/-- The translated sentence `translatedSentence h₁ h₂ σ` is entailed by `T₂` iff `σ` is entailed
by `T₁`. -/
theorem models_translatedSentence_iff (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'') (σ : L₁.Sentence) :
    T₂ ⊨ᵇ translatedSentence h₁ h₂ σ ↔ T₁ ⊨ᵇ σ := by
  rw [← h₂.models_onSentence_iff, ← h₁.models_onSentence_iff,
    models_sentence_iff, models_sentence_iff]
  refine forall_congr' fun M'' ↦ ?_
  change (ι₂.onBoundedFormula ((definitionalInterp h₁ h₂).translateFormula false σ)).Realize
      default default ↔ (ι₁.onBoundedFormula σ).Realize default default
  exact realize_onBoundedFormula_translateFormula_iff h₁ h₂ M'' false σ default default

private lemma existsUnique_funDef_witness (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M : Type w) [L₂.Structure M] [M ⊨ T₂] [Nonempty M] {n : ℕ} (f : L₁.Functions n)
    (x : Fin n → M) :
    ∃! y : M, ((definitionalInterp h₁ h₂).funFormula f).Realize
      (Sum.elim x (fun _ ↦ y)) default := by
  have hex := (models_existsUnique_funFormula h₁ h₂ f).realize_sentence M
  rw [realize_existsUniqueSentence] at hex
  exact hex x

/-- Given any nonempty `L₂`-model `M` of `T₂`, the translated `L₁`-structure `M^{L₂ → L₁}` on the
same carrier `M`. -/
@[instance_reducible]
noncomputable def translatedStructure (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M : Type w) [L₂.Structure M] [M ⊨ T₂] [Nonempty M] : L₁.Structure M where
  funMap {_n} f x := Classical.choose (existsUnique_funDef_witness h₁ h₂ M f x).exists
  RelMap {_n} R x := ((definitionalInterp h₁ h₂).relFormula R).Realize x default

private lemma translatedStructure_funMap_iff (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M : Type w) [L₂.Structure M] [M ⊨ T₂] [Nonempty M] {n : ℕ} (f : L₁.Functions n)
    (x : Fin n → M) (y : M) :
    @Structure.funMap L₁ M (translatedStructure h₁ h₂ M) n f x = y ↔
      ((definitionalInterp h₁ h₂).funFormula f).Realize (Sum.elim x (fun _ ↦ y)) default := by
  have hex := existsUnique_funDef_witness h₁ h₂ M f x
  let hspec := Classical.choose_spec hex.exists
  change Classical.choose hex.exists = y ↔ _
  exact ⟨fun h ↦ h ▸ hspec, fun hy ↦ hex.unique hspec hy⟩

/-- `definitionalInterp h₁ h₂` interprets `translatedStructure h₁ h₂ M` inside `M` along
`_root_.id`. -/
theorem definitionalInterp_interprets (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M : Type w) [L₂.Structure M] [M ⊨ T₂] [Nonempty M] :
    @SyntacticInterpretation.Interprets L₂ L₁ (definitionalInterp h₁ h₂)
      M _ M (translatedStructure h₁ h₂ M) _root_.id := by
  let _ : L₁.Structure M := translatedStructure h₁ h₂ M
  refine ⟨fun b ↦ ⟨b, by simp, rfl⟩, fun {a₁ a₂} _ _ ↦ ?_,
    fun {n} f zs y _ _ ↦ ?_, fun {n} R zs _ ↦ ?_⟩
  · have h1 : (Fin.cases a₁ (fun _ : Fin 1 ↦ a₂) (1 : Fin 2) : M) = a₂ := rfl
    simp [Term.realize, h1]
  · exact (translatedStructure_funMap_iff h₁ h₂ M f zs y).symm
  · rfl

/-- Satisfaction of any `L₁`-bounded formula `φ` in `translatedStructure h₁ h₂ M` coincides with
satisfaction of `translatedFormula h₁ h₂ φ` in `M`. -/
@[simp, grind =]
theorem realize_translatedFormula_iff (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M : Type w) [L₂.Structure M] [M ⊨ T₂] [Nonempty M]
    {α : Type*} {k : ℕ} (φ : L₁.BoundedFormula α k) (v : α → M) (xs : Fin k → M) :
    (translatedFormula h₁ h₂ φ).Realize v xs ↔
      @BoundedFormula.Realize L₁ M (translatedStructure h₁ h₂ M) α k φ v xs := by
  let _ : L₁.Structure M := translatedStructure h₁ h₂ M
  have hI := definitionalInterp_interprets h₁ h₂ M
  have htr := (definitionalInterp h₁ h₂).realize_translateFormula_iff hI φ false
    (v := v) (fun _ ↦ by simp) (xs := xs) (fun _ ↦ by simp)
  rw [translatedFormula_def]
  simpa only [Function.id_comp] using htr

/-- Satisfaction of any `L₁`-sentence `σ` in `translatedStructure h₁ h₂ M` coincides with
satisfaction of `translatedSentence h₁ h₂ σ` in `M`. -/
@[simp, grind =]
theorem realize_translatedSentence_iff (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M : Type w) [L₂.Structure M] [M ⊨ T₂] [Nonempty M] (σ : L₁.Sentence) :
    M ⊨ translatedSentence h₁ h₂ σ ↔ @Sentence.Realize L₁ M (translatedStructure h₁ h₂ M) σ := by
  let _ : L₁.Structure M := translatedStructure h₁ h₂ M
  exact (definitionalInterp h₁ h₂).realize_translateSentence_iff
    (definitionalInterp_interprets h₁ h₂ M) σ

/-- The translated `L₁`-structure `translatedStructure h₁ h₂ M` is a model of `T₁`. -/
theorem translatedStructure_models (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M : Type w) [L₂.Structure M] [M ⊨ T₂] [Nonempty M] :
    @Theory.Model L₁ M (translatedStructure h₁ h₂ M) T₁ := by
  let _ : L₁.Structure M := translatedStructure h₁ h₂ M
  rw [Theory.model_iff]
  intro σ hσ
  have hmod : T₂ ⊨ᵇ translatedSentence h₁ h₂ σ :=
    (models_translatedSentence_iff h₁ h₂ σ).2 (Theory.models_sentence_of_mem hσ)
  exact (realize_translatedSentence_iff h₁ h₂ M σ).1 (hmod.realize_sentence M)

lemma models_formula_of_models_univCloseFinAddOne {L : Language.{u, v}} {T : L.Theory}
    {n : ℕ} {φ : L.Formula (Fin n ⊕ Fin 1)} (h : T ⊨ᵇ univCloseFinAddOne φ) : T ⊨ᵇ φ := by
  rw [models_formula_iff]
  intro M v
  have hv := h.realize_sentence M
  rw [realize_univCloseFinAddOne] at hv
  have hsub : v = Sum.elim (fun i ↦ v (.inl i)) (fun _ ↦ v (.inr 0)) := by
    ext u; rcases u with i | j
    · rfl
    · rw [Fin.eq_zero j]; rfl
  rw [hsub]; exact hv _ _

lemma models_formula_of_models_univCloseFin {L : Language.{u, v}} {T : L.Theory}
    {n : ℕ} {ψ : L.Formula (Fin n)} (h : T ⊨ᵇ univCloseFin ψ) : T ⊨ᵇ ψ := by
  rw [models_formula_iff]
  intro M v
  have hv := h.realize_sentence M
  rw [realize_univCloseFin] at hv
  exact hv v

/-- Round-trip graph equivalence in `T₂` for every function symbol `g : L₂.Functions n`. -/
theorem roundTrip_funGraph_models_formula (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'') {n : ℕ} (g : L₂.Functions n) :
    T₂ ⊨ᵇ (funGraphFormula g).iff
      ((definitionalInterp h₁ h₂).translateFormula false
        ((definitionalInterp h₂ h₁).funFormula g)) := by
  apply models_formula_of_models_univCloseFinAddOne
  rw [← h₂.models_onSentence_iff, onSentence_univCloseFinAddOne, models_sentence_iff]
  intro M''
  let _ : L₂.Structure M'' := ι₂.reduct M''
  let _ : L₁.Structure M'' := ι₁.reduct M''
  rw [realize_univCloseFinAddOne]
  intro x y
  rw [LHom.realize_onFormula, Formula.realize_iff, realize_funGraphFormula]
  have hdef := (chosenFunDef_spec h₂ h₁ g).1.realize_formula (M := M'')
    (v := Sum.elim x (fun _ ↦ y))
  rw [Formula.realize_iff, realize_funGraphFormula, LHom.realize_onFormula,
    LHom.map_onFunction] at hdef
  have hrt := realize_onBoundedFormula_translateFormula_iff h₁ h₂ M'' false
    ((definitionalInterp h₂ h₁).funFormula g) (Sum.elim x (fun _ ↦ y)) default
  rw [LHom.realize_onBoundedFormula, LHom.realize_onBoundedFormula] at hrt
  rw [hdef]
  exact hrt.symm

/-- Round-trip relation equivalence in `T₂` for every relation symbol `S : L₂.Relations n`. -/
theorem roundTrip_relDef_models_formula (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'') {n : ℕ} (S : L₂.Relations n) :
    T₂ ⊨ᵇ (relDefFormula S).iff
      ((definitionalInterp h₁ h₂).translateFormula false
        ((definitionalInterp h₂ h₁).relFormula S)) := by
  apply models_formula_of_models_univCloseFin
  rw [← h₂.models_onSentence_iff, onSentence_univCloseFin, models_sentence_iff]
  intro M''
  let _ : L₂.Structure M'' := ι₂.reduct M''
  let _ : L₁.Structure M'' := ι₁.reduct M''
  rw [realize_univCloseFin]
  intro x
  rw [LHom.realize_onFormula, Formula.realize_iff, realize_relDefFormula]
  have hdef := (chosenRelDef_spec h₂ h₁ S).realize_formula (M := M'') (v := x)
  rw [Formula.realize_iff, realize_relDefFormula, LHom.realize_onFormula,
    LHom.map_onRelation] at hdef
  have hrt := realize_onBoundedFormula_translateFormula_iff h₁ h₂ M'' false
    ((definitionalInterp h₂ h₁).relFormula S) x default
  rw [LHom.realize_onBoundedFormula, LHom.realize_onBoundedFormula] at hrt
  rw [hdef]
  exact hrt.symm

/-- Round-trip compatibility for function symbols: translating an `L₂`-structure `M ⊨ T₂` to
`L₁` via `(h₁, h₂)` and back to `L₂` via `(h₂, h₁)` recovers the exact same `funMap`. -/
theorem translatedStructure_roundTrip_funMap (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M : Type w) [instM : L₂.Structure M] [M ⊨ T₂] [Nonempty M]
    {n : ℕ} (g : L₂.Functions n) (x : Fin n → M) :
    let _ : L₁.Structure M := translatedStructure h₁ h₂ M
    have _ : @Theory.Model L₁ M (translatedStructure h₁ h₂ M) T₁ :=
      translatedStructure_models h₁ h₂ M
    @Structure.funMap L₂ M (translatedStructure h₂ h₁ M) n g x =
      @Structure.funMap L₂ M instM n g x := by
  let _ : L₁.Structure M := translatedStructure h₁ h₂ M
  have _ : @Theory.Model L₁ M (translatedStructure h₁ h₂ M) T₁ :=
    translatedStructure_models h₁ h₂ M
  rw [translatedStructure_funMap_iff]
  rw [← realize_translatedFormula_iff h₁ h₂ M ((definitionalInterp h₂ h₁).funFormula g)
    (Sum.elim x (fun _ ↦ @Structure.funMap L₂ M instM n g x)) default]
  have hrt := (roundTrip_funGraph_models_formula h₁ h₂ g).realize_formula (M := M)
    (v := Sum.elim x (fun _ ↦ @Structure.funMap L₂ M instM n g x))
  rw [Formula.realize_iff, realize_funGraphFormula] at hrt
  exact hrt.1 rfl

/-- Round-trip compatibility for relation symbols: translating an `L₂`-structure `M ⊨ T₂` to
`L₁` via `(h₁, h₂)` and back to `L₂` via `(h₂, h₁)` recovers the exact same `RelMap`. -/
theorem translatedStructure_roundTrip_relMap (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M : Type w) [instM : L₂.Structure M] [M ⊨ T₂] [Nonempty M]
    {n : ℕ} (S : L₂.Relations n) (x : Fin n → M) :
    let _ : L₁.Structure M := translatedStructure h₁ h₂ M
    have _ : @Theory.Model L₁ M (translatedStructure h₁ h₂ M) T₁ :=
      translatedStructure_models h₁ h₂ M
    @Structure.RelMap L₂ M (translatedStructure h₂ h₁ M) n S x ↔
      @Structure.RelMap L₂ M instM n S x := by
  let _ : L₁.Structure M := translatedStructure h₁ h₂ M
  have _ : @Theory.Model L₁ M (translatedStructure h₁ h₂ M) T₁ :=
    translatedStructure_models h₁ h₂ M
  have htr := realize_translatedFormula_iff h₁ h₂ M ((definitionalInterp h₂ h₁).relFormula S) x
    default
  rw [translatedFormula_def] at htr
  change ((definitionalInterp h₂ h₁).relFormula S).Realize x default ↔ _
  rw [← htr]
  have hrt := (roundTrip_relDef_models_formula h₁ h₂ S).realize_formula (M := M) (v := x)
  rw [Formula.realize_iff, realize_relDefFormula] at hrt
  exact hrt.symm

/-- Full structure-level round-trip compatibility: translating `M ⊨ T₂` to `L₁` via `(h₁, h₂)` and
back to `L₂` via `(h₂, h₁)` produces the exact original `L₂.Structure M`. -/
theorem translatedStructure_roundTrip (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M : Type w) [instM : L₂.Structure M] [M ⊨ T₂] [Nonempty M] :
    let _ : L₁.Structure M := translatedStructure h₁ h₂ M
    have _ : @Theory.Model L₁ M (translatedStructure h₁ h₂ M) T₁ :=
      translatedStructure_models h₁ h₂ M
    translatedStructure h₂ h₁ M = instM := by
  refine Structure.ext (funext fun n ↦ funext fun g ↦ funext fun x ↦ ?_)
    (funext fun n ↦ funext fun S ↦ funext fun x ↦ ?_)
  · exact translatedStructure_roundTrip_funMap h₁ h₂ M g x
  · exact propext (translatedStructure_roundTrip_relMap h₁ h₂ M S x)

/-- Reverse interpretation property: `definitionalInterp h₁ h₂` interprets `M₁ ⊨ T₁` inside its
translated `L₂`-structure `translatedStructure h₂ h₁ M₁` along `_root_.id`. -/
theorem definitionalInterp_interprets_rev (h₁ : IsDefinitionalExtension ι₁ T₁ T'')
    (h₂ : IsDefinitionalExtension ι₂ T₂ T'')
    (M : Type w) [instM : L₁.Structure M] [M ⊨ T₁] [Nonempty M] :
    @SyntacticInterpretation.Interprets L₂ L₁ (definitionalInterp h₁ h₂)
      M (translatedStructure h₂ h₁ M) M instM _root_.id := by
  let S₂ : L₂.Structure M := translatedStructure h₂ h₁ M
  have hMT₂ : @Theory.Model L₂ M S₂ T₂ := translatedStructure_models h₂ h₁ M
  have hrt : translatedStructure h₁ h₂ M = instM := translatedStructure_roundTrip h₂ h₁ M
  have hI := definitionalInterp_interprets h₁ h₂ M
  rw [hrt] at hI
  exact hI

end PairDefs

end Translations

end Theory

end PaperLib.FirstOrder.Language
