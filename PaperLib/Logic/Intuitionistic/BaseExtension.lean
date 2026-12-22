module

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Basic

import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.EquivFin

/-!
# Base-Extension Semantics for Intuitionistic Propositional Logic

Sandqvist's inferentialist Base-Extension Semantics (B-eS) for Intuitionistic Propositional Logic
(IPL) over an arbitrary universe-polymorphic propositional variable carrier `α : Type u`:

1. **Atomic Rules, Bases, and Atomic Derivability (`IntFormula.AtomicRule`,
   `IntFormula.AtomicBase`, `IntFormula.BaseDerives`)**: natural-deduction atomic rules
   `⟨concl, premises⟩` pairing a conclusion atom `p : α` with discharged premise pairs
   `(P_i, p_i) : Set α × α`, zero-premise axioms `IntFormula.AtomicRule.axiom`, general rules
   `IntFormula.AtomicRule.rule`, atomic bases `IntFormula.AtomicBase α := Set (AtomicRule α)`,
   inductive base derivability `IntFormula.BaseDerives B P p` (`P ⊢_B p`), monotonicity in
   assumptions and bases, atomic cut (`IntFormula.BaseDerives.cut`), and the axiom-adjunction
   equivalence `IntFormula.BaseDerives.union_axiom_iff`.
2. **Support and Base-Extension Entailment (`IntFormula.BaseSupports`,
   `IntFormula.BaseSupportsCtx`, `IntFormula.BaseEntailsIn`, `IntFormula.BaseEntails`)**:
   inductive support clauses on `IntFormula α` with atomic derivability on variables, universal
   atomic derivability on `⊥`, conjunction, higher-order atomic elimination on `∨`, and
   extension-quantified implication; monotonicity along base extensions
   (`IntFormula.BaseSupports.mono_base`); and general elimination rules for arbitrary conclusion
   formulas (`IntFormula.BaseSupports.elim_bot`, `IntFormula.BaseSupports.elim_or`).
3. **Sandqvist's Soundness and Completeness Theorems (`IntProvable.baseEntails`,
   `IntFormula.BaseEntails.intProvable`, `IntFormula.intProvable_iff_baseEntails`)**:
   soundness of `IntProvable` with respect to `IntFormula.BaseEntails`, completeness over finite
   contexts `Γ : Finset (IntFormula α)` when `[Infinite α]` via Sandqvist's canonical simulating
   base, and a `Fin 1` separation counterexample (`IntFormula.not_intProvable_empty_jankov_fin1`
   vs `IntFormula.baseEntails_empty_jankov_fin1`) demonstrating sharpness of `[Infinite α]`.

## Main declarations

- `IntFormula.AtomicRule`, `IntFormula.AtomicRule.axiom`, `IntFormula.AtomicRule.rule`,
  `IntFormula.AtomicBase`, `IntFormula.BaseDerives`, `IntFormula.BaseDerives.mono_left`,
  `IntFormula.BaseDerives.mono_base`, `IntFormula.BaseDerives.cut`,
  `IntFormula.BaseDerives.union_axiom_iff`.
- `IntFormula.BaseSupports`, `IntFormula.BaseSupports.mono_base`,
  `IntFormula.BaseSupports.elim_bot`, `IntFormula.BaseSupports.elim_or`,
  `IntFormula.BaseSupports.intro_or_left`, `IntFormula.BaseSupports.intro_or_right`,
  `IntFormula.BaseSupportsCtx`, `IntFormula.BaseEntailsIn`, `IntFormula.BaseEntails`.
- `IntProvable.baseEntails`, `IntFormula.BaseEntails.intProvable`,
  `IntFormula.intProvable_iff_baseEntails`.
- `IntFormula.not_intProvable_empty_jankov_fin1`, `IntFormula.baseEntails_empty_jankov_fin1`.

## Source correspondence

- Gentzen, *Untersuchungen über das logische Schließen*, Math. Z. 39, 1935 (*Collected Papers*,
  North-Holland, 1969).
- Sandqvist, *Base-extension Semantics for Intuitionistic Sentential Logic*, Logic Journal of the
  IGPL 23(5):719–731, 2015.
- Sandqvist, *Hypothesis-discharging Rules in Atomic Bases*, in *Dag Prawitz on Proofs and
  Meaning*, pp. 313–328, Springer, 2015.

## References

* Alexander V. Gheorghiu, Tao Gu, David J. Pym, *Inferentialist Resource Semantics*,
  arXiv:2402.09217 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace IntFormula

/-! ### Atomic Rules, Bases, and Atomic Derivability -/

section AtomicBase

/-- An atomic natural-deduction rule over an atom type `α : Type u`, consisting of a conclusion
atom `concl : α` and a list `premises` of pairs `(P_i, p_i)` where `P_i : Set α` is a set of
discharged atomic hypotheses and `p_i : α` is the corresponding premise atom. -/
@[ext]
structure AtomicRule (α : Type u) where
  /-- Conclusion atom of the atomic rule. -/
  concl : α
  /-- Premise pairs `(P_i, p_i)` with discharged hypothesis set `P_i` and conclusion `p_i`. -/
  premises : List (Set α × α)

/-- Zero-premise atomic rule concluding `p : α`. -/
def AtomicRule.axiom {α : Type u} (p : α) : AtomicRule α := ⟨p, []⟩

/-- Definitional unfolding of `IntFormula.AtomicRule.axiom`. -/
lemma AtomicRule.axiom_def {α : Type u} (p : α) : AtomicRule.axiom p = ⟨p, []⟩ := rfl

/-- General atomic natural-deduction rule concluding `p : α` from `premises`. -/
def AtomicRule.rule {α : Type u} (p : α) (premises : List (Set α × α)) : AtomicRule α :=
  ⟨p, premises⟩

/-- Definitional unfolding of `IntFormula.AtomicRule.rule`. -/
lemma AtomicRule.rule_def {α : Type u} (p : α) (premises : List (Set α × α)) :
    AtomicRule.rule p premises = ⟨p, premises⟩ := rfl

/-- Conclusion atom of `AtomicRule.axiom p` is `p`. -/
@[simp, grind =] lemma AtomicRule.concl_axiom {α : Type u} (p : α) :
    (AtomicRule.axiom p).concl = p := rfl

/-- Premise list of `AtomicRule.axiom p` is `[]`. -/
@[simp, grind =] lemma AtomicRule.premises_axiom {α : Type u} (p : α) :
    (AtomicRule.axiom p).premises = [] := rfl

/-- Conclusion atom of `AtomicRule.rule p premises` is `p`. -/
@[simp, grind =] lemma AtomicRule.concl_rule {α : Type u} (p : α)
    (premises : List (Set α × α)) : (AtomicRule.rule p premises).concl = p := rfl

/-- Premise list of `AtomicRule.rule p premises` is `premises`. -/
@[simp, grind =] lemma AtomicRule.premises_rule {α : Type u} (p : α)
    (premises : List (Set α × α)) : (AtomicRule.rule p premises).premises = premises := rfl

/-- An atomic rule with empty premise list equals `AtomicRule.axiom p`. -/
@[simp, grind =] lemma AtomicRule.rule_nil {α : Type u} (p : α) :
    AtomicRule.rule p [] = AtomicRule.axiom p := rfl

/-- Injectivity of `AtomicRule.axiom`. -/
@[simp, grind =] lemma AtomicRule.axiom_inj {α : Type u} {p q : α} :
    AtomicRule.axiom p = AtomicRule.axiom q ↔ p = q :=
  ⟨fun h ↦ congrArg AtomicRule.concl h, congrArg AtomicRule.axiom⟩

/-- Injectivity of `AtomicRule.rule`. -/
@[simp, grind =] lemma AtomicRule.rule_inj {α : Type u} {p q : α}
    {ps qs : List (Set α × α)} :
    AtomicRule.rule p ps = AtomicRule.rule q qs ↔ p = q ∧ ps = qs :=
  ⟨fun h ↦ ⟨congrArg AtomicRule.concl h, congrArg AtomicRule.premises h⟩,
    fun ⟨hp, hps⟩ ↦ by subst hp hps; rfl⟩

/-- Equality characterization between `AtomicRule.axiom p` and `AtomicRule.rule q ps`. -/
@[simp, grind =] lemma AtomicRule.axiom_eq_rule_iff {α : Type u} {p q : α}
    {ps : List (Set α × α)} :
    AtomicRule.axiom p = AtomicRule.rule q ps ↔ p = q ∧ ps = [] :=
  ⟨fun h ↦ ⟨congrArg AtomicRule.concl h, (congrArg AtomicRule.premises h).symm⟩,
    fun ⟨hp, hps⟩ ↦ by subst hp hps; rfl⟩

/-- Equality characterization between `AtomicRule.rule p ps` and `AtomicRule.axiom q`. -/
@[simp, grind =] lemma AtomicRule.rule_eq_axiom_iff {α : Type u} {p q : α}
    {ps : List (Set α × α)} :
    AtomicRule.rule p ps = AtomicRule.axiom q ↔ p = q ∧ ps = [] :=
  ⟨fun h ↦ ⟨congrArg AtomicRule.concl h, congrArg AtomicRule.premises h⟩,
    fun ⟨hp, hps⟩ ↦ by subst hp hps; rfl⟩

/-- An atomic base over `α : Type u` is a set of atomic natural-deduction rules. -/
abbrev AtomicBase (α : Type u) := Set (AtomicRule α)

/-- Atomic derivability `BaseDerives B P p` (`P ⊢_B p`) of an atom `p : α` from a set of atomic
assumptions `P : Set α` in an atomic base `B : AtomicBase α`. -/
inductive BaseDerives {α : Type u} (B : AtomicBase α) : Set α → α → Prop where
  /-- Assumption rule: `p ∈ P` implies `BaseDerives B P p`. -/
  | ref {P : Set α} {p : α} (h : p ∈ P) : BaseDerives B P p
  /-- Zero-premise rule application: `AtomicRule.axiom p ∈ B` implies `BaseDerives B P p`. -/
  | axiomApp {P : Set α} {p : α} (h : AtomicRule.axiom p ∈ B) : BaseDerives B P p
  /-- General rule application: if `AtomicRule.rule p premises ∈ B` and every `(P_i, p_i)` in
  `premises` satisfies `BaseDerives B (P ∪ P_i) p_i`, then `BaseDerives B P p`. -/
  | ruleApp {P : Set α} {p : α} {premises : List (Set α × α)}
      (h : AtomicRule.rule p premises ∈ B)
      (hpre : ∀ pr ∈ premises, BaseDerives B (P ∪ pr.1) pr.2) : BaseDerives B P p

namespace BaseDerives

variable {α : Type u}

/-- Weakening of atomic assumptions: if `P ⊆ Q` and `BaseDerives B P p`, then
`BaseDerives B Q p`. -/
theorem mono_left {B : AtomicBase α} {P Q : Set α} {p : α}
    (hPQ : P ⊆ Q) (h : BaseDerives B P p) : BaseDerives B Q p := by
  induction h generalizing Q with
  | ref hp => exact .ref (hPQ hp)
  | axiomApp hb => exact .axiomApp hb
  | ruleApp hb _ ih =>
    exact .ruleApp hb fun pr hpr ↦ ih pr hpr (Set.union_subset_union_left pr.1 hPQ)

/-- Monotonicity of atomic derivability under base extensions: if `B ⊆ C` and `BaseDerives B P p`,
then `BaseDerives C P p`. -/
theorem mono_base {B C : AtomicBase α} {P : Set α} {p : α}
    (hBC : B ⊆ C) (h : BaseDerives B P p) : BaseDerives C P p := by
  induction h with
  | ref hp => exact .ref hp
  | axiomApp hb => exact .axiomApp (hBC hb)
  | ruleApp hb _ ih => exact .ruleApp (hBC hb) ih

private lemma cut_set_aux {B : AtomicBase α} {R : Set α} {p : α} (hp : BaseDerives B R p) :
    ∀ {P Q : Set α}, R ⊆ P ∪ Q → (∀ q ∈ P, BaseDerives B Q q) → BaseDerives B Q p := by
  induction hp with
  | ref hr =>
    intro P Q hsub hP
    rcases hsub hr with hmemP | hmemQ
    · exact hP _ hmemP
    · exact .ref hmemQ
  | axiomApp hb =>
    intro _ _ _ _
    exact .axiomApp hb
  | ruleApp hb _ ih =>
    intro P Q hsub hP
    refine .ruleApp hb fun pr hpr ↦
      ih pr hpr ?_ fun q hq ↦ (hP q hq).mono_left Set.subset_union_left
    rw [← Set.union_assoc]
    exact Set.union_subset_union_left pr.1 hsub

/-- Set-cut admissibility for `BaseDerives`: if every `q ∈ P` is derivable from `Q` in `B`, and
`p` is derivable from `P ∪ Q` in `B`, then `p` is derivable from `Q` in `B`. -/
theorem cut_set {B : AtomicBase α} {P Q : Set α} {p : α}
    (hP : ∀ q ∈ P, BaseDerives B Q q) (hp : BaseDerives B (P ∪ Q) p) :
    BaseDerives B Q p :=
  cut_set_aux hp Set.Subset.rfl hP

/-- Single-atom cut admissibility for `BaseDerives`: if `BaseDerives B P q` and
`BaseDerives B (insert q P) p`, then `BaseDerives B P p`. -/
theorem cut {B : AtomicBase α} {P : Set α} {q p : α}
    (hq : BaseDerives B P q) (hp : BaseDerives B (insert q P) p) :
    BaseDerives B P p := by
  rw [← Set.singleton_union] at hp
  exact cut_set (fun r hr ↦ by rw [Set.mem_singleton_iff.mp hr]; exact hq) hp

private lemma union_axiom_mp_aux {B : AtomicBase α} {P R : Set α} {p : α}
    (h : BaseDerives (B ∪ AtomicRule.axiom '' P) R p) :
    P ⊆ R → BaseDerives B R p := by
  induction h with
  | ref hr =>
    intro _
    exact .ref hr
  | axiomApp hb =>
    intro hPR
    rcases hb with hbB | ⟨q, hqP, hqp⟩
    · exact .axiomApp hbB
    · rw [← AtomicRule.axiom_inj.mp hqp]
      exact .ref (hPR hqP)
  | ruleApp hb _ ih =>
    intro hPR
    rcases hb with hbB | ⟨q, hqP, hqr⟩
    · exact .ruleApp hbB fun pr hpr ↦ ih pr hpr (hPR.trans Set.subset_union_left)
    · rw [← (AtomicRule.axiom_eq_rule_iff.mp hqr).1]
      exact .ref (hPR hqP)

/-- Equivalence between deriving `p` from `Q` in `B` extended with zero-premise rules for `P` and
deriving `p` from `P ∪ Q` in `B`. -/
theorem union_axiom_iff {B : AtomicBase α} {P Q : Set α} {p : α} :
    BaseDerives (B ∪ AtomicRule.axiom '' P) Q p ↔ BaseDerives B (P ∪ Q) p := by
  refine ⟨fun h ↦ union_axiom_mp_aux (h.mono_left Set.subset_union_right) Set.subset_union_left,
    fun h ↦ ?_⟩
  refine cut_set (P := P) (fun q hq ↦ .axiomApp (Set.mem_union_right _ (Set.mem_image_of_mem _ hq)))
    (h.mono_base Set.subset_union_left)

/-- Singleton specialization of `BaseDerives.union_axiom_iff`. -/
theorem union_singleton_axiom_iff {B : AtomicBase α} {q : α} {Q : Set α} {p : α} :
    BaseDerives (B ∪ {AtomicRule.axiom q}) Q p ↔ BaseDerives B (insert q Q) p := by
  rw [← Set.image_singleton, union_axiom_iff, Set.singleton_union]

/-- `insert`-normal-form specialization of `BaseDerives.union_axiom_iff`. -/
@[simp, grind =] theorem insert_axiom_iff {B : AtomicBase α} {q : α} {Q : Set α} {p : α} :
    BaseDerives (insert (AtomicRule.axiom q) B) Q p ↔ BaseDerives B (insert q Q) p := by
  rw [← Set.union_singleton, union_singleton_axiom_iff]

end BaseDerives

end AtomicBase

/-! ### Sandqvist Support Relation and Base-Extension Entailment -/

section Support

variable {α : Type u}

/-- Sandqvist's base-extension support relation `BaseSupports B φ` (`⊩_B φ`) for an intuitionistic
formula `φ : IntFormula α` in an atomic base `B : AtomicBase α`. -/
def BaseSupports (B : AtomicBase α) : IntFormula α → Prop
  | var p => BaseDerives B ∅ p
  | bot => ∀ p : α, BaseDerives B ∅ p
  | and φ ψ => BaseSupports B φ ∧ BaseSupports B ψ
  | or φ ψ => ∀ C : AtomicBase α, B ⊆ C → ∀ p : α,
      (∀ D : AtomicBase α, C ⊆ D → BaseSupports D φ → BaseDerives D ∅ p) →
      (∀ D : AtomicBase α, C ⊆ D → BaseSupports D ψ → BaseDerives D ∅ p) →
      BaseDerives C ∅ p
  | imp φ ψ => ∀ C : AtomicBase α, B ⊆ C → BaseSupports C φ → BaseSupports C ψ

/-- Definitional unfolding of `IntFormula.BaseSupports`. -/
lemma baseSupports_def (B : AtomicBase α) (φ : IntFormula α) :
    BaseSupports B φ =
      match φ with
      | var p => BaseDerives B ∅ p
      | bot => ∀ p : α, BaseDerives B ∅ p
      | and φ ψ => BaseSupports B φ ∧ BaseSupports B ψ
      | or φ ψ => ∀ C : AtomicBase α, B ⊆ C → ∀ p : α,
          (∀ D : AtomicBase α, C ⊆ D → BaseSupports D φ → BaseSupports D (var p)) →
          (∀ D : AtomicBase α, C ⊆ D → BaseSupports D ψ → BaseSupports D (var p)) →
          BaseSupports C (var p)
      | imp φ ψ => ∀ C : AtomicBase α, B ⊆ C → BaseSupports C φ → BaseSupports C ψ := by
  cases φ <;> rfl

/-- Support of an atomic variable `var p` in `B` is atomic derivability `BaseDerives B ∅ p`. -/
@[simp, grind =] lemma baseSupports_var (B : AtomicBase α) (p : α) :
    BaseSupports B (var p) ↔ BaseDerives B ∅ p := Iff.rfl

/-- Support of falsum `bot` in `B` is atomic derivability `BaseDerives B ∅ p` for all `p : α`. -/
@[simp, grind =] lemma baseSupports_bot (B : AtomicBase α) :
    BaseSupports B bot ↔ ∀ p : α, BaseDerives B ∅ p := Iff.rfl

/-- Support of a conjunction `φ.and ψ` in `B` is support of both `φ` and `ψ` in `B`. -/
@[simp, grind =] lemma baseSupports_and (B : AtomicBase α) (φ ψ : IntFormula α) :
    BaseSupports B (φ.and ψ) ↔ BaseSupports B φ ∧ BaseSupports B ψ := Iff.rfl

/-- Support of a disjunction `φ.or ψ` in `B`. -/
@[simp, grind =] lemma baseSupports_or (B : AtomicBase α) (φ ψ : IntFormula α) :
    BaseSupports B (φ.or ψ) ↔
      ∀ C : AtomicBase α, B ⊆ C → ∀ p : α,
        (∀ D : AtomicBase α, C ⊆ D → BaseSupports D φ → BaseSupports D (var p)) →
        (∀ D : AtomicBase α, C ⊆ D → BaseSupports D ψ → BaseSupports D (var p)) →
        BaseSupports C (var p) := Iff.rfl

/-- Support of an implication `φ.imp ψ` in `B`. -/
@[simp, grind =] lemma baseSupports_imp (B : AtomicBase α) (φ ψ : IntFormula α) :
    BaseSupports B (φ.imp ψ) ↔
      ∀ C : AtomicBase α, B ⊆ C → BaseSupports C φ → BaseSupports C ψ := Iff.rfl

/-- Syntactic verum `top` is supported in every atomic base `B`. -/
@[simp] theorem baseSupports_top (B : AtomicBase α) :
    BaseSupports B top := fun _ _ h ↦ h

/-- Support characterization for syntactic negation `φ.neg`. -/
@[simp, grind =] theorem baseSupports_neg (B : AtomicBase α) (φ : IntFormula α) :
    BaseSupports B φ.neg ↔
      ∀ C : AtomicBase α, B ⊆ C → BaseSupports C φ → BaseSupports C bot := Iff.rfl

/-- Support characterization for syntactic bi-implication `φ.biimp ψ`. -/
@[simp, grind =] theorem baseSupports_biimp (B : AtomicBase α) (φ ψ : IntFormula α) :
    BaseSupports B (φ.biimp ψ) ↔ BaseSupports B (φ.imp ψ) ∧ BaseSupports B (ψ.imp φ) := Iff.rfl

/-- Monotonicity (persistence) of `BaseSupports` along base extensions `B ⊆ C`. -/
theorem BaseSupports.mono_base {B C : AtomicBase α} (hBC : B ⊆ C) {φ : IntFormula α}
    (h : BaseSupports B φ) : BaseSupports C φ := by
  induction φ with
  | var p =>
    rw [baseSupports_var] at h ⊢
    exact BaseDerives.mono_base hBC h
  | bot =>
    rw [baseSupports_bot] at h ⊢
    exact fun p ↦ BaseDerives.mono_base hBC (h p)
  | and _ _ ih₁ ih₂ =>
    rw [baseSupports_and] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ _ _ =>
    rw [baseSupports_or] at h ⊢
    exact fun E hCE p h₁ h₂ ↦ h E (hBC.trans hCE) p h₁ h₂
  | imp _ _ _ _ =>
    rw [baseSupports_imp] at h ⊢
    exact fun E hCE hφ ↦ h E (hBC.trans hCE) hφ

/-- Ex falso quodlibet for `BaseSupports`: if `BaseSupports B bot`, then `BaseSupports B χ` for
every formula `χ : IntFormula α`. -/
theorem BaseSupports.elim_bot {B : AtomicBase α} (hbot : BaseSupports B bot)
    (χ : IntFormula α) : BaseSupports B χ := by
  induction χ generalizing B with
  | var p =>
    rw [baseSupports_var]
    exact (baseSupports_bot B).mp hbot p
  | bot => exact hbot
  | and _ _ ih₁ ih₂ =>
    rw [baseSupports_and]
    exact ⟨ih₁ hbot, ih₂ hbot⟩
  | or _ _ _ _ =>
    rw [baseSupports_or]
    exact fun C hBC p _ _ ↦ (baseSupports_bot C).mp (hbot.mono_base hBC) p
  | imp _ _ _ ih₂ =>
    rw [baseSupports_imp]
    exact fun C hBC _ ↦ ih₂ (hbot.mono_base hBC)

/-- Generalized disjunction elimination for `BaseSupports`: from `BaseSupports B (φ.or ψ)` and
derivations of an arbitrary conclusion formula `χ : IntFormula α` from `φ` and from `ψ` across
all base extensions `C ⊇ B`, conclude `BaseSupports B χ`. -/
theorem BaseSupports.elim_or {B : AtomicBase α} {φ ψ : IntFormula α}
    (hor : BaseSupports B (φ.or ψ)) (χ : IntFormula α)
    (hφ : ∀ C : AtomicBase α, B ⊆ C → BaseSupports C φ → BaseSupports C χ)
    (hψ : ∀ C : AtomicBase α, B ⊆ C → BaseSupports C ψ → BaseSupports C χ) :
    BaseSupports B χ := by
  induction χ generalizing B with
  | var p => exact (baseSupports_or B φ ψ).mp hor B Set.Subset.rfl p hφ hψ
  | bot =>
    rw [baseSupports_bot]
    intro p
    exact (baseSupports_or B φ ψ).mp hor B Set.Subset.rfl p
      (fun C hBC hCφ ↦ (baseSupports_bot C).mp (hφ C hBC hCφ) p)
      (fun C hBC hCψ ↦ (baseSupports_bot C).mp (hψ C hBC hCψ) p)
  | and _ _ ih₁ ih₂ =>
    rw [baseSupports_and]
    exact ⟨ih₁ hor (fun C hBC hCφ ↦ (hφ C hBC hCφ).1) (fun C hBC hCψ ↦ (hψ C hBC hCψ).1),
      ih₂ hor (fun C hBC hCφ ↦ (hφ C hBC hCφ).2) (fun C hBC hCψ ↦ (hψ C hBC hCψ).2)⟩
  | or χ₁ χ₂ _ _ =>
    rw [baseSupports_or]
    intro C hBC p hχ₁ hχ₂
    refine (baseSupports_or B φ ψ).mp hor C hBC p ?_ ?_
    · intro D hCD hDφ
      exact (baseSupports_or D χ₁ χ₂).mp (hφ D (hBC.trans hCD) hDφ) D Set.Subset.rfl p
        (fun E hDE ↦ hχ₁ E (hCD.trans hDE)) (fun E hDE ↦ hχ₂ E (hCD.trans hDE))
    · intro D hCD hDψ
      exact (baseSupports_or D χ₁ χ₂).mp (hψ D (hBC.trans hCD) hDψ) D Set.Subset.rfl p
        (fun E hDE ↦ hχ₁ E (hCD.trans hDE)) (fun E hDE ↦ hχ₂ E (hCD.trans hDE))
  | imp χ₁ χ₂ _ ih₂ =>
    rw [baseSupports_imp]
    intro C hBC hCχ₁
    refine ih₂ (hor.mono_base hBC) ?_ ?_
    · intro D hCD hDφ
      exact (baseSupports_imp D χ₁ χ₂).mp (hφ D (hBC.trans hCD) hDφ)
        D Set.Subset.rfl (hCχ₁.mono_base hCD)
    · intro D hCD hDψ
      exact (baseSupports_imp D χ₁ χ₂).mp (hψ D (hBC.trans hCD) hDψ)
        D Set.Subset.rfl (hCχ₁.mono_base hCD)

/-- Left disjunction introduction for `BaseSupports`. -/
theorem BaseSupports.intro_or_left {B : AtomicBase α} {φ ψ : IntFormula α}
    (h : BaseSupports B φ) : BaseSupports B (φ.or ψ) := by
  rw [baseSupports_or]
  exact fun C hBC p h₁ _ ↦ h₁ C Set.Subset.rfl (h.mono_base hBC)

/-- Right disjunction introduction for `BaseSupports`. -/
theorem BaseSupports.intro_or_right {B : AtomicBase α} {φ ψ : IntFormula α}
    (h : BaseSupports B ψ) : BaseSupports B (φ.or ψ) := by
  rw [baseSupports_or]
  exact fun C hBC p _ h₂ ↦ h₂ C Set.Subset.rfl (h.mono_base hBC)

/-- Context support `BaseSupportsCtx B Γ`: every formula `γ ∈ Γ` is supported in `B`. -/
def BaseSupportsCtx (B : AtomicBase α) (Γ : Set (IntFormula α)) : Prop :=
  ∀ γ ∈ Γ, BaseSupports B γ

/-- Definitional unfolding of `IntFormula.BaseSupportsCtx`. -/
lemma baseSupportsCtx_def (B : AtomicBase α) (Γ : Set (IntFormula α)) :
    BaseSupportsCtx B Γ = ∀ γ ∈ Γ, BaseSupports B γ := rfl

/-- Characterization of `IntFormula.BaseSupportsCtx B Γ`. -/
@[grind =] theorem baseSupportsCtx_iff {B : AtomicBase α} {Γ : Set (IntFormula α)} :
    BaseSupportsCtx B Γ ↔ ∀ γ ∈ Γ, BaseSupports B γ := Iff.rfl

/-- Every atomic base supports the empty context `∅`. -/
@[simp, grind .] theorem baseSupportsCtx_empty (B : AtomicBase α) :
    BaseSupportsCtx B ∅ := fun _ h ↦ h.elim

/-- Context support on `insert φ Γ` splits into `BaseSupports B φ` and `BaseSupportsCtx B Γ`. -/
@[simp, grind =] theorem baseSupportsCtx_insert {B : AtomicBase α} {φ : IntFormula α}
    {Γ : Set (IntFormula α)} :
    BaseSupportsCtx B (insert φ Γ) ↔ BaseSupports B φ ∧ BaseSupportsCtx B Γ := by
  simp [BaseSupportsCtx]

/-- Context support on a singleton `{φ}` reduces to `BaseSupports B φ`. -/
@[simp, grind =] theorem baseSupportsCtx_singleton {B : AtomicBase α} {φ : IntFormula α} :
    BaseSupportsCtx B {φ} ↔ BaseSupports B φ := by
  simp [BaseSupportsCtx]

/-- Context support on `Γ ∪ Δ` splits into `BaseSupportsCtx B Γ` and `BaseSupportsCtx B Δ`. -/
@[simp, grind =] theorem baseSupportsCtx_union {B : AtomicBase α}
    {Γ Δ : Set (IntFormula α)} :
    BaseSupportsCtx B (Γ ∪ Δ) ↔ BaseSupportsCtx B Γ ∧ BaseSupportsCtx B Δ := by
  simp [BaseSupportsCtx, or_imp, forall_and]

/-- Monotonicity of `BaseSupportsCtx` along base extensions `B ⊆ C`. -/
theorem BaseSupportsCtx.mono_base {B C : AtomicBase α} (hBC : B ⊆ C)
    {Γ : Set (IntFormula α)} (h : BaseSupportsCtx B Γ) : BaseSupportsCtx C Γ :=
  fun γ hγ ↦ (h γ hγ).mono_base hBC

/-- Antitonicity of `BaseSupportsCtx` in the context `Γ ⊆ Δ`. -/
theorem BaseSupportsCtx.mono_left {B : AtomicBase α} {Γ Δ : Set (IntFormula α)}
    (hΓΔ : Γ ⊆ Δ) (h : BaseSupportsCtx B Δ) : BaseSupportsCtx B Γ :=
  fun γ hγ ↦ h γ (hΓΔ hγ)

/-- Local base-extension entailment `BaseEntailsIn B Γ φ` (`Γ ⊩_B φ`): every base extension
`C ⊇ B` supporting `Γ` also supports `φ`. -/
def BaseEntailsIn (B : AtomicBase α) (Γ : Set (IntFormula α)) (φ : IntFormula α) : Prop :=
  ∀ C : AtomicBase α, B ⊆ C → BaseSupportsCtx C Γ → BaseSupports C φ

/-- Definitional unfolding of `IntFormula.BaseEntailsIn`. -/
lemma baseEntailsIn_def (B : AtomicBase α) (Γ : Set (IntFormula α)) (φ : IntFormula α) :
    BaseEntailsIn B Γ φ =
      ∀ C : AtomicBase α, B ⊆ C → BaseSupportsCtx C Γ → BaseSupports C φ := rfl

/-- Characterization of `IntFormula.BaseEntailsIn B Γ φ`. -/
@[grind =] theorem baseEntailsIn_iff {B : AtomicBase α} {Γ : Set (IntFormula α)}
    {φ : IntFormula α} :
    BaseEntailsIn B Γ φ ↔
      ∀ C : AtomicBase α, B ⊆ C → BaseSupportsCtx C Γ → BaseSupports C φ := Iff.rfl

/-- Local entailment from `∅` in `B` reduces to `BaseSupports B φ`. -/
@[simp, grind =] theorem baseEntailsIn_empty {B : AtomicBase α} {φ : IntFormula α} :
    BaseEntailsIn B ∅ φ ↔ BaseSupports B φ :=
  ⟨fun h ↦ h B Set.Subset.rfl (baseSupportsCtx_empty B), fun h _ hBC _ ↦ h.mono_base hBC⟩

/-- Monotonicity of `BaseEntailsIn` along base extensions `B ⊆ C`. -/
theorem BaseEntailsIn.mono_base {B C : AtomicBase α} (hBC : B ⊆ C)
    {Γ : Set (IntFormula α)} {φ : IntFormula α} (h : BaseEntailsIn B Γ φ) :
    BaseEntailsIn C Γ φ :=
  fun D hCD hΓ ↦ h D (hBC.trans hCD) hΓ

/-- Semantic deduction theorem in a fixed base `B`. -/
theorem baseEntailsIn_insert_iff {B : AtomicBase α} {φ ψ : IntFormula α}
    {Γ : Set (IntFormula α)} :
    BaseEntailsIn B (insert φ Γ) ψ ↔ BaseEntailsIn B Γ (φ.imp ψ) := by
  refine ⟨fun h C hBC hΓ ↦ ?_, fun h C hBC hΓ ↦ ?_⟩
  · rw [baseSupports_imp]
    intro D hCD hφ
    exact h D (hBC.trans hCD) (baseSupportsCtx_insert.mpr ⟨hφ, hΓ.mono_base hCD⟩)
  · rcases baseSupportsCtx_insert.mp hΓ with ⟨hφ, hΓ'⟩
    exact (baseSupports_imp C φ ψ).mp (h C hBC hΓ') C Set.Subset.rfl hφ

/-- Global base-extension entailment `BaseEntails Γ φ` (`Γ ⊩ φ`): `BaseEntailsIn B Γ φ` holds
for every atomic base `B : AtomicBase α`. -/
def BaseEntails (Γ : Set (IntFormula α)) (φ : IntFormula α) : Prop :=
  ∀ B : AtomicBase α, BaseEntailsIn B Γ φ

/-- Definitional unfolding of `IntFormula.BaseEntails`. -/
lemma baseEntails_def (Γ : Set (IntFormula α)) (φ : IntFormula α) :
    BaseEntails Γ φ = ∀ B : AtomicBase α, BaseEntailsIn B Γ φ := rfl

/-- Characterization of `IntFormula.BaseEntails Γ φ`. -/
@[grind =] theorem baseEntails_iff {Γ : Set (IntFormula α)} {φ : IntFormula α} :
    BaseEntails Γ φ ↔ ∀ B : AtomicBase α, BaseEntailsIn B Γ φ := Iff.rfl

/-- Global base-extension entailment from `∅` holds iff every base supports `φ`. -/
@[simp, grind =] theorem baseEntails_empty_iff {φ : IntFormula α} :
    BaseEntails ∅ φ ↔ ∀ B : AtomicBase α, BaseSupports B φ := by
  simp only [baseEntails_iff, baseEntailsIn_empty]

/-- Semantic deduction theorem for `BaseEntails`. -/
theorem baseEntails_insert_iff {φ ψ : IntFormula α} {Γ : Set (IntFormula α)} :
    BaseEntails (insert φ Γ) ψ ↔ BaseEntails Γ (φ.imp ψ) := by
  simp only [baseEntails_iff, baseEntailsIn_insert_iff]

/-- Monotonicity (weakening) of `BaseEntails` under context inclusion `Γ ⊆ Δ`. -/
theorem BaseEntails.mono {Γ Δ : Set (IntFormula α)} (hΓΔ : Γ ⊆ Δ) {φ : IntFormula α}
    (h : BaseEntails Γ φ) : BaseEntails Δ φ :=
  fun B C hBC hΔ ↦ h B C hBC (hΔ.mono_left hΓΔ)

/-- Hypothesis rule for `BaseEntails`. -/
theorem BaseEntails.hyp {Γ : Set (IntFormula α)} {φ : IntFormula α} (h : φ ∈ Γ) :
    BaseEntails Γ φ :=
  fun _ _ _ hΓ ↦ hΓ φ h

/-- Modus ponens for `BaseEntails`. -/
theorem BaseEntails.mp {Γ : Set (IntFormula α)} {φ ψ : IntFormula α}
    (h₁ : BaseEntails Γ (φ.imp ψ)) (h₂ : BaseEntails Γ φ) : BaseEntails Γ ψ :=
  fun B C hBC hΓ ↦ (baseSupports_imp C φ ψ).mp (h₁ B C hBC hΓ) C Set.Subset.rfl (h₂ B C hBC hΓ)

end Support

/-! ### Sandqvist's Soundness Theorem -/

/-- Sandqvist's Soundness Theorem: intuitionistic Hilbert provability `IntProvable Γ φ` implies
base-extension entailment `IntFormula.BaseEntails Γ φ`. -/
theorem _root_.IntProvable.baseEntails {α : Type u} {Γ : Set (IntFormula α)}
    {φ : IntFormula α} (h : IntProvable Γ φ) : IntFormula.BaseEntails Γ φ := by
  induction h with
  | hyp hmem => exact BaseEntails.hyp hmem
  | mp _ _ ih₁ ih₂ => exact BaseEntails.mp ih₁ ih₂
  | axI1 a b =>
    simp only [baseEntails_iff, baseEntailsIn_iff, baseSupports_imp]
    exact fun _ _ _ _ _ _ ha _ hDE _ ↦ ha.mono_base hDE
  | axI2 a b c =>
    simp only [baseEntails_iff, baseEntailsIn_iff, baseSupports_imp]
    exact fun _ _ _ _ _ _ habc _ hDE hab _ hEF ha ↦
      habc _ (hDE.trans hEF) ha _ Set.Subset.rfl (hab _ hEF ha)
  | axC1 a b =>
    simp only [baseEntails_iff, baseEntailsIn_iff, baseSupports_imp, baseSupports_and]
    exact fun _ _ _ _ _ _ hab ↦ hab.1
  | axC2 a b =>
    simp only [baseEntails_iff, baseEntailsIn_iff, baseSupports_imp, baseSupports_and]
    exact fun _ _ _ _ _ _ hab ↦ hab.2
  | axC3 a b =>
    simp only [baseEntails_iff, baseEntailsIn_iff, baseSupports_imp, baseSupports_and]
    exact fun _ _ _ _ _ _ ha _ hDE hb ↦ ⟨ha.mono_base hDE, hb⟩
  | axD1 a b =>
    simp only [baseEntails_iff, baseEntailsIn_iff, baseSupports_imp, baseSupports_or]
    exact fun _ _ _ _ _ _ ha _ hDE _ h₁ _ ↦ h₁ _ Set.Subset.rfl (ha.mono_base hDE)
  | axD2 a b =>
    simp only [baseEntails_iff, baseEntailsIn_iff, baseSupports_imp, baseSupports_or]
    exact fun _ _ _ _ _ _ hb _ hDE _ _ h₂ ↦ h₂ _ Set.Subset.rfl (hb.mono_base hDE)
  | axD3 a b c =>
    simp only [baseEntails_iff, baseEntailsIn_iff, baseSupports_imp]
    exact fun _ _ _ _ _ _ hac _ hDE hbc _ hEF hab ↦
      hab.elim_or c (fun G hFG ha ↦ hac G ((hDE.trans hEF).trans hFG) ha)
        (fun G hFG hb ↦ hbc G (hEF.trans hFG) hb)
  | axEFQ a =>
    simp only [baseEntails_iff, baseEntailsIn_iff, baseSupports_imp]
    exact fun _ _ _ _ _ _ hbot ↦ hbot.elim_bot a

/-! ### Sandqvist's Canonical Base and Completeness Theorem -/

section Completeness

private def varFinset {α : Type u} [DecidableEq α] : IntFormula α → Finset α
  | var p => {p}
  | bot => ∅
  | and φ ψ | or φ ψ | imp φ ψ => φ.varFinset ∪ ψ.varFinset

private def subformulaFinset {α : Type u} [DecidableEq α] : IntFormula α → Finset (IntFormula α)
  | var p => {var p}
  | bot => {bot}
  | and φ ψ => insert (and φ ψ) (φ.subformulaFinset ∪ ψ.subformulaFinset)
  | or φ ψ => insert (or φ ψ) (φ.subformulaFinset ∪ ψ.subformulaFinset)
  | imp φ ψ => insert (imp φ ψ) (φ.subformulaFinset ∪ ψ.subformulaFinset)

private lemma self_mem_subformulaFinset {α : Type u} [DecidableEq α] (φ : IntFormula α) :
    φ ∈ φ.subformulaFinset := by cases φ <;> simp [subformulaFinset]

private lemma varFinset_subset_of_mem_subformulaFinset {α : Type u} [DecidableEq α]
    {χ φ : IntFormula α} (h : χ ∈ φ.subformulaFinset) : χ.varFinset ⊆ φ.varFinset := by
  induction φ with
  | var _ | bot => rw [subformulaFinset, Finset.mem_singleton] at h; rw [h]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    rw [subformulaFinset, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · exact Finset.Subset.rfl
    · exact (ih₁ h₁).trans Finset.subset_union_left
    · exact (ih₂ h₂).trans Finset.subset_union_right

private lemma subformulaFinset_subset_of_mem {α : Type u} [DecidableEq α]
    {χ φ : IntFormula α} (h : χ ∈ φ.subformulaFinset) :
    χ.subformulaFinset ⊆ φ.subformulaFinset := by
  induction φ with
  | var _ | bot => rw [subformulaFinset, Finset.mem_singleton] at h; rw [h]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    rw [subformulaFinset, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · exact Finset.Subset.rfl
    · exact (ih₁ h₁).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h₂).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

private noncomputable def freshAtomSeq {α : Type u} [Infinite α] [DecidableEq α]
    (U : Finset α) (n : ℕ) : α :=
  Classical.choose (Infinite.exists_notMem_finset
    (U ∪ Finset.univ.image (fun i : Fin n ↦ freshAtomSeq U i.val)))
termination_by n
decreasing_by all_goals exact i.isLt

private lemma freshAtomSeq_spec {α : Type u} [Infinite α] [DecidableEq α]
    (U : Finset α) (n : ℕ) :
    freshAtomSeq U n ∉ U ∪ Finset.univ.image (fun i : Fin n ↦ freshAtomSeq U i.val) := by
  rw [freshAtomSeq]
  exact Classical.choose_spec (Infinite.exists_notMem_finset
    (U ∪ Finset.univ.image (fun i : Fin n ↦ freshAtomSeq U i.val)))

private lemma freshAtomSeq_notMem {α : Type u} [Infinite α] [DecidableEq α]
    (U : Finset α) (n : ℕ) : freshAtomSeq U n ∉ U :=
  fun hmem ↦ freshAtomSeq_spec U n (Finset.mem_union_left _ hmem)

private lemma freshAtomSeq_lt_ne {α : Type u} [Infinite α] [DecidableEq α]
    (U : Finset α) {m n : ℕ} (hmn : m < n) : freshAtomSeq U m ≠ freshAtomSeq U n := by
  have hmem : freshAtomSeq U m ∈
      U ∪ Finset.univ.image (fun i : Fin n ↦ freshAtomSeq U i.val) :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨m, hmn⟩ : Fin n)))
  intro heq; rw [heq] at hmem; exact freshAtomSeq_spec U n hmem

private lemma freshAtomSeq_injective {α : Type u} [Infinite α] [DecidableEq α]
    (U : Finset α) : Function.Injective (freshAtomSeq U) := by
  intro m n heq
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd heq (freshAtomSeq_lt_ne U hlt)
  · rfl
  · exact absurd heq.symm (freshAtomSeq_lt_ne U hgt)

private noncomputable def atomOf {α : Type u} [Infinite α] [DecidableEq α]
    (S : Finset (IntFormula α)) (U : Finset α) : IntFormula α → α
  | var p => p
  | ψ => if h : ψ ∈ S then freshAtomSeq U (S.equivFin ⟨ψ, h⟩).val else freshAtomSeq U 0

private lemma atomOf_ne_var {α : Type u} [Infinite α] [DecidableEq α]
    {S : Finset (IntFormula α)} {U : Finset α} (hU : ∀ ψ ∈ S, ψ.varFinset ⊆ U)
    {p : α} (hp : var p ∈ S) {χ : IntFormula α} (hχ : χ ∈ S)
    (hnot : ∀ q, χ ≠ var q) : atomOf S U (var p) ≠ atomOf S U χ := by
  have hpU : p ∈ U := hU (var p) hp (Finset.mem_singleton_self p)
  cases χ with
  | var q => exact absurd rfl (hnot q)
  | bot | and _ _ | or _ _ | imp _ _ =>
    simp only [atomOf, hχ, ↓reduceDIte]
    exact fun heq ↦ freshAtomSeq_notMem U _ (heq ▸ hpU)

private lemma atomOf_injOn {α : Type u} [Infinite α] [DecidableEq α]
    {S : Finset (IntFormula α)} {U : Finset α} (hU : ∀ ψ ∈ S, ψ.varFinset ⊆ U) :
    Set.InjOn (atomOf S U) (S : Set (IntFormula α)) := by
  intro ψ₁ h₁ ψ₂ h₂ heq
  by_cases hv₁ : ∃ p₁, ψ₁ = var p₁ <;> by_cases hv₂ : ∃ p₂, ψ₂ = var p₂
  · rcases hv₁ with ⟨p₁, rfl⟩; rcases hv₂ with ⟨p₂, rfl⟩; exact congrArg var heq
  · rcases hv₁ with ⟨p₁, rfl⟩; exact absurd heq (atomOf_ne_var hU h₁ h₂ fun q hq ↦ hv₂ ⟨q, hq⟩)
  · rcases hv₂ with ⟨p₂, rfl⟩
    exact absurd heq.symm (atomOf_ne_var hU h₂ h₁ fun q hq ↦ hv₁ ⟨q, hq⟩)
  · have hval : ∀ {χ : IntFormula α} (hχ : χ ∈ S), (∀ q, χ ≠ var q) →
        ∃ n, atomOf S U χ = freshAtomSeq U n ∧ n = (S.equivFin ⟨χ, hχ⟩).val := by
      intro χ hχ hnq
      cases χ with
      | var q => exact absurd rfl (hnq q)
      | bot | and _ _ | or _ _ | imp _ _ => exact ⟨_, by simp [atomOf, hχ], rfl⟩
    obtain ⟨n₁, hn₁, rfl⟩ := hval h₁ fun q hq ↦ hv₁ ⟨q, hq⟩
    obtain ⟨n₂, hn₂, rfl⟩ := hval h₂ fun q hq ↦ hv₂ ⟨q, hq⟩
    rw [hn₁, hn₂] at heq
    exact congrArg Subtype.val (S.equivFin.injective (Fin.ext (freshAtomSeq_injective U heq)))

private noncomputable def formOf {α : Type u} [Infinite α] [DecidableEq α]
    (S : Finset (IntFormula α)) (U : Finset α) (x : α) : IntFormula α :=
  if h : ∃ ψ ∈ S, atomOf S U ψ = x then Classical.choose h else var x

private lemma formOf_atomOf {α : Type u} [Infinite α] [DecidableEq α]
    {S : Finset (IntFormula α)} {U : Finset α} (hU : ∀ ψ ∈ S, ψ.varFinset ⊆ U)
    {ψ : IntFormula α} (hψ : ψ ∈ S) : formOf S U (atomOf S U ψ) = ψ := by
  have hex : ∃ χ ∈ S, atomOf S U χ = atomOf S U ψ := ⟨ψ, hψ, rfl⟩
  simp only [formOf, hex, ↓reduceDIte]
  exact atomOf_injOn hU (Classical.choose_spec hex).1 hψ (Classical.choose_spec hex).2

private inductive IsCanonicalRule {α : Type u} (S : Finset (IntFormula α))
    (a : IntFormula α → α) : AtomicRule α → Prop where
  | botElim (h : bot ∈ S) {q : α} :
      IsCanonicalRule S a (AtomicRule.rule q [(∅, a bot)])
  | andIntro {χ₁ χ₂ : IntFormula α} (h : χ₁.and χ₂ ∈ S) :
      IsCanonicalRule S a (AtomicRule.rule (a (χ₁.and χ₂)) [(∅, a χ₁), (∅, a χ₂)])
  | andElimLeft {χ₁ χ₂ : IntFormula α} (h : χ₁.and χ₂ ∈ S) :
      IsCanonicalRule S a (AtomicRule.rule (a χ₁) [(∅, a (χ₁.and χ₂))])
  | andElimRight {χ₁ χ₂ : IntFormula α} (h : χ₁.and χ₂ ∈ S) :
      IsCanonicalRule S a (AtomicRule.rule (a χ₂) [(∅, a (χ₁.and χ₂))])
  | orIntroLeft {χ₁ χ₂ : IntFormula α} (h : χ₁.or χ₂ ∈ S) :
      IsCanonicalRule S a (AtomicRule.rule (a (χ₁.or χ₂)) [(∅, a χ₁)])
  | orIntroRight {χ₁ χ₂ : IntFormula α} (h : χ₁.or χ₂ ∈ S) :
      IsCanonicalRule S a (AtomicRule.rule (a (χ₁.or χ₂)) [(∅, a χ₂)])
  | orElim {χ₁ χ₂ : IntFormula α} (h : χ₁.or χ₂ ∈ S) {q : α} :
      IsCanonicalRule S a
        (AtomicRule.rule q [(∅, a (χ₁.or χ₂)), ({a χ₁}, q), ({a χ₂}, q)])
  | impIntro {χ₁ χ₂ : IntFormula α} (h : χ₁.imp χ₂ ∈ S) :
      IsCanonicalRule S a (AtomicRule.rule (a (χ₁.imp χ₂)) [({a χ₁}, a χ₂)])
  | impElim {χ₁ χ₂ : IntFormula α} (h : χ₁.imp χ₂ ∈ S) :
      IsCanonicalRule S a (AtomicRule.rule (a χ₂) [(∅, a (χ₁.imp χ₂)), (∅, a χ₁)])

private def canonicalBase {α : Type u} (S : Finset (IntFormula α))
    (a : IntFormula α → α) : AtomicBase α :=
  {r | IsCanonicalRule S a r}

private lemma forall_mem_singleton {β : Type*} {p : β → Prop} {x : β} (hx : p x) :
    ∀ y ∈ [x], p y := by simp [hx]

private lemma forall_mem_pair {β : Type*} {p : β → Prop} {x y : β} (hx : p x) (hy : p y) :
    ∀ z ∈ [x, y], p z := by simp [hx, hy]

private lemma forall_mem_triple {β : Type*} {p : β → Prop} {x y z : β}
    (hx : p x) (hy : p y) (hz : p z) : ∀ w ∈ [x, y, z], p w := by simp [hx, hy, hz]

private lemma subformula_mem_left {α : Type u} [DecidableEq α] {S : Finset (IntFormula α)}
    (hS : ∀ ψ ∈ S, ψ.subformulaFinset ⊆ S) {ψ χ₁ χ₂ : IntFormula α} (hψ : ψ ∈ S)
    (hsub : χ₁.subformulaFinset ∪ χ₂.subformulaFinset ⊆ ψ.subformulaFinset :=
      by exact Finset.subset_insert _ _) : χ₁ ∈ S :=
  hS ψ hψ (hsub (Finset.mem_union_left _ (self_mem_subformulaFinset χ₁)))

private lemma subformula_mem_right {α : Type u} [DecidableEq α] {S : Finset (IntFormula α)}
    (hS : ∀ ψ ∈ S, ψ.subformulaFinset ⊆ S) {ψ χ₁ χ₂ : IntFormula α} (hψ : ψ ∈ S)
    (hsub : χ₁.subformulaFinset ∪ χ₂.subformulaFinset ⊆ ψ.subformulaFinset :=
      by exact Finset.subset_insert _ _) : χ₂ ∈ S :=
  hS ψ hψ (hsub (Finset.mem_union_right _ (self_mem_subformulaFinset χ₂)))

private lemma canonicalBase_supports_iff {α : Type u} [DecidableEq α]
    {S : Finset (IntFormula α)} (hS : ∀ ψ ∈ S, ψ.subformulaFinset ⊆ S)
    {a : IntFormula α → α} (ha_var : ∀ p : α, a (var p) = p)
    (ψ : IntFormula α) (hψ : ψ ∈ S) :
    ∀ {C : AtomicBase α}, canonicalBase S a ⊆ C →
      (BaseSupports C ψ ↔ BaseDerives C ∅ (a ψ)) := by
  induction ψ with
  | var p =>
    intro C _
    rw [ha_var p, baseSupports_var]
  | bot =>
    intro C hBC
    rw [baseSupports_bot]
    exact ⟨fun h ↦ h (a bot),
      fun h q ↦ .ruleApp (hBC (.botElim hψ)) (forall_mem_singleton (by simpa using h))⟩
  | and χ₁ χ₂ ih₁ ih₂ =>
    intro C hBC
    have hχ₁ := subformula_mem_left hS hψ
    have hχ₂ := subformula_mem_right hS hψ
    rw [baseSupports_and]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ .ruleApp (hBC (.andIntro hψ)) (forall_mem_pair
      (by simpa using (ih₁ hχ₁ hBC).mp h₁) (by simpa using (ih₂ hχ₂ hBC).mp h₂)), fun h ↦ ?_⟩
    exact ⟨(ih₁ hχ₁ hBC).mpr (.ruleApp (hBC (.andElimLeft hψ))
        (forall_mem_singleton (by simpa using h))),
      (ih₂ hχ₂ hBC).mpr (.ruleApp (hBC (.andElimRight hψ))
        (forall_mem_singleton (by simpa using h)))⟩
  | or χ₁ χ₂ ih₁ ih₂ =>
    intro C hBC
    have hχ₁ := subformula_mem_left hS hψ
    have hχ₂ := subformula_mem_right hS hψ
    rw [baseSupports_or]
    refine ⟨fun hor ↦ ?_, fun h D hCD q hq₁ hq₂ ↦ ?_⟩
    · rw [← baseSupports_var]
      refine hor C Set.Subset.rfl (a (χ₁.or χ₂)) ?_ ?_
      · intro D hCD hDχ₁
        rw [baseSupports_var]
        exact .ruleApp (hBC.trans hCD (.orIntroLeft hψ))
          (forall_mem_singleton (by simpa using (ih₁ hχ₁ (hBC.trans hCD)).mp hDχ₁))
      · intro D hCD hDχ₂
        rw [baseSupports_var]
        exact .ruleApp (hBC.trans hCD (.orIntroRight hψ))
          (forall_mem_singleton (by simpa using (ih₂ hχ₂ (hBC.trans hCD)).mp hDχ₂))
    · rw [baseSupports_var]
      refine .ruleApp (hBC.trans hCD (.orElim hψ)) (forall_mem_triple
        (by simpa using h.mono_base hCD) ?_ ?_)
      · dsimp only
        rw [Set.empty_union, Set.singleton_def,
          ← BaseDerives.union_singleton_axiom_iff, ← baseSupports_var]
        refine hq₁ (D ∪ {AtomicRule.axiom (a χ₁)}) Set.subset_union_left ?_
        exact (ih₁ hχ₁ ((hBC.trans hCD).trans Set.subset_union_left)).mpr
          (.axiomApp (Set.mem_union_right _ rfl))
      · dsimp only
        rw [Set.empty_union, Set.singleton_def,
          ← BaseDerives.union_singleton_axiom_iff, ← baseSupports_var]
        refine hq₂ (D ∪ {AtomicRule.axiom (a χ₂)}) Set.subset_union_left ?_
        exact (ih₂ hχ₂ ((hBC.trans hCD).trans Set.subset_union_left)).mpr
          (.axiomApp (Set.mem_union_right _ rfl))
  | imp χ₁ χ₂ ih₁ ih₂ =>
    intro C hBC
    have hχ₁ := subformula_mem_left hS hψ
    have hχ₂ := subformula_mem_right hS hψ
    rw [baseSupports_imp]
    refine ⟨fun himp ↦ .ruleApp (hBC (.impIntro hψ)) (forall_mem_singleton ?_),
      fun h D hCD hDχ₁ ↦ ?_⟩
    · dsimp only
      rw [Set.empty_union, Set.singleton_def, ← BaseDerives.union_singleton_axiom_iff]
      have hsubC : canonicalBase S a ⊆ C ∪ {AtomicRule.axiom (a χ₁)} :=
        hBC.trans Set.subset_union_left
      refine (ih₂ hχ₂ hsubC).mp (himp (C ∪ {AtomicRule.axiom (a χ₁)}) Set.subset_union_left ?_)
      exact (ih₁ hχ₁ hsubC).mpr (.axiomApp (Set.mem_union_right _ rfl))
    · exact (ih₂ hχ₂ (hBC.trans hCD)).mpr (.ruleApp (hBC.trans hCD (.impElim hψ))
        (forall_mem_pair (by simpa using h.mono_base hCD)
          (by simpa using (ih₁ hχ₁ (hBC.trans hCD)).mp hDχ₁)))

private lemma intProvable_of_mem_empty {α : Type u} {f : α → IntFormula α} {P : Set α}
    {premises : List (Set α × α)} (ih : ∀ pr ∈ premises, IntProvable (f '' (P ∪ pr.1)) (f pr.2))
    {x : α} (hx : (∅, x) ∈ premises) {χ : IntFormula α} (hfx : f x = χ) :
    IntProvable (f '' P) χ := by
  have h := ih (∅, x) hx
  rwa [Set.union_empty, hfx] at h

private lemma intProvable_of_mem_singleton {α : Type u} {f : α → IntFormula α} {P : Set α}
    {premises : List (Set α × α)} (ih : ∀ pr ∈ premises, IntProvable (f '' (P ∪ pr.1)) (f pr.2))
    {x y : α} (hxy : ({x}, y) ∈ premises) {χ : IntFormula α} (hfx : f x = χ) :
    IntProvable (f '' P) (χ.imp (f y)) := by
  have h := ih ({x}, y) hxy
  rw [Set.union_singleton, Set.image_insert_eq, hfx] at h
  exact IntProvable.insert_iff.mp h

private lemma canonicalBase_derives_imp_intProvable {α : Type u} [DecidableEq α]
    {S : Finset (IntFormula α)} (hS : ∀ ψ ∈ S, ψ.subformulaFinset ⊆ S)
    {a : IntFormula α → α} {f : α → IntFormula α} (hfa : ∀ ψ ∈ S, f (a ψ) = ψ)
    {P : Set α} {p : α} (h : BaseDerives (canonicalBase S a) P p) :
    IntProvable (f '' P) (f p) := by
  induction h with
  | ref hp => exact .hyp (Set.mem_image_of_mem f hp)
  | axiomApp hb => cases hb
  | @ruleApp P p premises hb _ ih =>
    cases hb with
    | botElim hbot =>
      exact .mp (.axEFQ (f p)) (intProvable_of_mem_empty ih (by simp) (hfa bot hbot))
    | @andIntro χ₁ χ₂ hand =>
      rw [hfa (χ₁.and χ₂) hand]
      exact .and_intro
        (intProvable_of_mem_empty ih (by simp) (hfa χ₁ (subformula_mem_left hS hand)))
        (intProvable_of_mem_empty ih (by simp) (hfa χ₂ (subformula_mem_right hS hand)))
    | @andElimLeft χ₁ χ₂ hand =>
      rw [hfa χ₁ (subformula_mem_left hS hand)]
      exact .and_elim_left (intProvable_of_mem_empty ih (by simp) (hfa (χ₁.and χ₂) hand))
    | @andElimRight χ₁ χ₂ hand =>
      rw [hfa χ₂ (subformula_mem_right hS hand)]
      exact .and_elim_right (intProvable_of_mem_empty ih (by simp) (hfa (χ₁.and χ₂) hand))
    | @orIntroLeft χ₁ χ₂ hor =>
      rw [hfa (χ₁.or χ₂) hor]
      exact .mp (.axD1 χ₁ χ₂)
        (intProvable_of_mem_empty ih (by simp) (hfa χ₁ (subformula_mem_left hS hor)))
    | @orIntroRight χ₁ χ₂ hor =>
      rw [hfa (χ₁.or χ₂) hor]
      exact .mp (.axD2 χ₁ χ₂)
        (intProvable_of_mem_empty ih (by simp) (hfa χ₂ (subformula_mem_right hS hor)))
    | @orElim χ₁ χ₂ hor =>
      exact .or_elim
        (intProvable_of_mem_singleton ih (by simp) (hfa χ₁ (subformula_mem_left hS hor)))
        (intProvable_of_mem_singleton ih (by simp) (hfa χ₂ (subformula_mem_right hS hor)))
        (intProvable_of_mem_empty ih (by simp) (hfa (χ₁.or χ₂) hor))
    | @impIntro χ₁ χ₂ himp =>
      rw [hfa (χ₁.imp χ₂) himp, ← hfa χ₂ (subformula_mem_right hS himp)]
      exact intProvable_of_mem_singleton ih (by simp) (hfa χ₁ (subformula_mem_left hS himp))
    | @impElim χ₁ χ₂ himp =>
      rw [hfa χ₂ (subformula_mem_right hS himp)]
      exact .mp (intProvable_of_mem_empty ih (by simp) (hfa (χ₁.imp χ₂) himp))
        (intProvable_of_mem_empty ih (by simp) (hfa χ₁ (subformula_mem_left hS himp)))

private lemma baseEntails_derives_canonical {α : Type u} [DecidableEq α]
    {S : Finset (IntFormula α)} (hS : ∀ ψ ∈ S, ψ.subformulaFinset ⊆ S)
    {a : IntFormula α → α} (ha_var : ∀ p : α, a (var p) = p)
    {Γ : Finset (IntFormula α)} (hΓS : ∀ γ ∈ Γ, γ ∈ S)
    {φ : IntFormula α} (hφS : φ ∈ S) (h : BaseEntails (↑Γ) φ) :
    BaseDerives (canonicalBase S a) (a '' (↑Γ : Set (IntFormula α))) (a φ) := by
  let B : AtomicBase α := canonicalBase S a
  have hsupp_φ : BaseSupports (B ∪ AtomicRule.axiom '' (a '' (↑Γ : Set (IntFormula α)))) φ := by
    refine h B (B ∪ AtomicRule.axiom '' (a '' (↑Γ : Set (IntFormula α))))
      Set.subset_union_left fun γ hγ ↦ ?_
    refine (canonicalBase_supports_iff hS ha_var γ (hΓS γ hγ) Set.subset_union_left).mpr ?_
    exact .axiomApp (Set.mem_union_right _ (Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hγ)))
  have hder0 := (canonicalBase_supports_iff hS ha_var φ hφS Set.subset_union_left).mp hsupp_φ
  rwa [BaseDerives.union_axiom_iff, Set.union_empty] at hder0

/-- Sandqvist's Completeness Theorem: over any infinite atom type `α` and finite context
`Γ : Finset (IntFormula α)`, base-extension entailment `BaseEntails (↑Γ) φ` implies intuitionistic
Hilbert provability `IntProvable (↑Γ) φ`. -/
theorem BaseEntails.intProvable {α : Type u} [Infinite α] {Γ : Finset (IntFormula α)}
    {φ : IntFormula α} (h : BaseEntails (↑Γ) φ) : IntProvable (↑Γ) φ := by
  classical
  let S : Finset (IntFormula α) := (insert φ Γ).biUnion subformulaFinset
  let U : Finset α := (insert φ Γ).biUnion varFinset
  have hφS : φ ∈ S :=
    Finset.mem_biUnion.mpr ⟨φ, Finset.mem_insert_self φ Γ, self_mem_subformulaFinset φ⟩
  have hΓS : ∀ γ ∈ Γ, γ ∈ S :=
    fun γ hγ ↦ Finset.mem_biUnion.mpr ⟨γ, Finset.mem_insert_of_mem hγ, self_mem_subformulaFinset γ⟩
  have hS_closed : ∀ ψ ∈ S, ψ.subformulaFinset ⊆ S := by
    intro ψ hψ χ hχ
    rcases Finset.mem_biUnion.mp hψ with ⟨θ, hθ, hψθ⟩
    exact Finset.mem_biUnion.mpr ⟨θ, hθ, subformulaFinset_subset_of_mem hψθ hχ⟩
  have hU : ∀ ψ ∈ S, ψ.varFinset ⊆ U := by
    intro ψ hψ p hp
    rcases Finset.mem_biUnion.mp hψ with ⟨θ, hθ, hψθ⟩
    exact Finset.mem_biUnion.mpr ⟨θ, hθ, varFinset_subset_of_mem_subformulaFinset hψθ hp⟩
  let a : IntFormula α → α := atomOf S U
  let f : α → IntFormula α := formOf S U
  have hfa : ∀ ψ ∈ S, f (a ψ) = ψ := fun ψ hψ ↦ formOf_atomOf hU hψ
  have hder := baseEntails_derives_canonical hS_closed (a := a) (fun _ ↦ rfl) hΓS hφS h
  have hprov := canonicalBase_derives_imp_intProvable hS_closed hfa hder
  have himg : f '' (a '' (↑Γ : Set (IntFormula α))) = (↑Γ : Set (IntFormula α)) := by
    ext ψ
    simp only [Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and]
    exact ⟨fun ⟨γ, hγ, hψ⟩ ↦ hψ ▸ (hfa γ (hΓS γ hγ)).symm ▸ hγ,
      fun hψ ↦ ⟨ψ, hψ, hfa ψ (hΓS ψ hψ)⟩⟩
  rwa [himg, hfa φ hφS] at hprov

/-- Sandqvist's Soundness and Completeness equivalence over any infinite atom type `α` and finite
context `Γ : Finset (IntFormula α)`. -/
theorem intProvable_iff_baseEntails {α : Type u} [Infinite α] {Γ : Finset (IntFormula α)}
    {φ : IntFormula α} : IntProvable (↑Γ) φ ↔ BaseEntails (↑Γ) φ :=
  ⟨IntProvable.baseEntails, BaseEntails.intProvable⟩

end Completeness

/-! ### Sharpness of `[Infinite α]`: `Fin 1` Jankov Counterexample -/

section FinOneCounterexample

private def IsFiveHeyting (x : ℕ × ℕ) : Prop :=
  (x.1 ≤ 1 ∧ x.2 ≤ 1) ∨ (x.1 = 2 ∧ x.2 = 1)

private abbrev FiveHeyting : Type :=
  {x : ℕ × ℕ // IsFiveHeyting x}

private def fiveHImpAux (x1 x2 y1 y2 : ℕ) : ℕ × ℕ :=
  if x1 ≤ y1 then if x2 ≤ y2 then (2, 1) else (1, 0)
  else if x2 ≤ y2 then (y1, 1) else (y1, 0)

private lemma isFiveHeyting_fiveHImpAux {x1 x2 y1 y2 : ℕ}
    (hx : IsFiveHeyting (x1, x2)) (hy : IsFiveHeyting (y1, y2)) :
    IsFiveHeyting (fiveHImpAux x1 x2 y1 y2) := by
  dsimp only [IsFiveHeyting, fiveHImpAux] at hx hy ⊢
  rcases hx with ⟨hx1, hx2⟩ | ⟨rfl, rfl⟩ <;>
    rcases hy with ⟨hy1, hy2⟩ | ⟨rfl, rfl⟩ <;>
    split_ifs <;> dsimp only <;> omega

private lemma fiveHImpAux_le {z1 z2 x1 x2 y1 y2 : ℕ}
    (hz : IsFiveHeyting (z1, z2)) (hx : IsFiveHeyting (x1, x2))
    (hy : IsFiveHeyting (y1, y2)) :
    (z1 ≤ (fiveHImpAux x1 x2 y1 y2).1 ∧ z2 ≤ (fiveHImpAux x1 x2 y1 y2).2) ↔
      (min z1 x1 ≤ y1 ∧ min z2 x2 ≤ y2) := by
  dsimp only [IsFiveHeyting, fiveHImpAux] at hz hx hy ⊢
  rcases hz with ⟨hz1, hz2⟩ | ⟨rfl, rfl⟩ <;>
    rcases hx with ⟨hx1, hx2⟩ | ⟨rfl, rfl⟩ <;>
    rcases hy with ⟨hy1, hy2⟩ | ⟨rfl, rfl⟩ <;>
    split_ifs <;> dsimp only <;> omega

private instance : Lattice FiveHeyting where
  sup x y := ⟨(max x.val.1 y.val.1, max x.val.2 y.val.2), by
    rcases x with ⟨⟨x1, x2⟩, hx⟩; rcases y with ⟨⟨y1, y2⟩, hy⟩
    dsimp only [IsFiveHeyting] at hx hy ⊢
    rcases hx with ⟨hx1, hx2⟩ | ⟨rfl, rfl⟩ <;> rcases hy with ⟨hy1, hy2⟩ | ⟨rfl, rfl⟩ <;> omega⟩
  le_sup_left _ _ := Subtype.coe_le_coe.mp le_sup_left
  le_sup_right _ _ := Subtype.coe_le_coe.mp le_sup_right
  sup_le _ _ _ hxz hyz := Subtype.coe_le_coe.mp (sup_le hxz hyz)
  inf x y := ⟨(min x.val.1 y.val.1, min x.val.2 y.val.2), by
    rcases x with ⟨⟨x1, x2⟩, hx⟩; rcases y with ⟨⟨y1, y2⟩, hy⟩
    dsimp only [IsFiveHeyting] at hx hy ⊢
    rcases hx with ⟨hx1, hx2⟩ | ⟨rfl, rfl⟩ <;> rcases hy with ⟨hy1, hy2⟩ | ⟨rfl, rfl⟩ <;> omega⟩
  inf_le_left _ _ := Subtype.coe_le_coe.mp inf_le_left
  inf_le_right _ _ := Subtype.coe_le_coe.mp inf_le_right
  le_inf _ _ _ hzx hzy := Subtype.coe_le_coe.mp (le_inf hzx hzy)

private instance : BoundedOrder FiveHeyting where
  top := ⟨(2, 1), by simp [IsFiveHeyting]⟩
  le_top x := by
    rcases x with ⟨⟨x1, x2⟩, hx⟩
    dsimp only [IsFiveHeyting] at hx
    change x1 ≤ 2 ∧ x2 ≤ 1
    omega
  bot := ⟨(0, 0), by simp [IsFiveHeyting]⟩
  bot_le x := by rcases x with ⟨⟨x1, x2⟩, hx⟩; change 0 ≤ x1 ∧ 0 ≤ x2; omega

private instance : HeytingAlgebra FiveHeyting where
  himp x y := ⟨fiveHImpAux x.val.1 x.val.2 y.val.1 y.val.2, isFiveHeyting_fiveHImpAux x.property
      y.property⟩
  le_himp_iff z x y := fiveHImpAux_le z.property x.property y.property
  compl x := ⟨fiveHImpAux x.val.1 x.val.2 0 0, isFiveHeyting_fiveHImpAux x.property
      (by simp [IsFiveHeyting])⟩
  himp_bot _ := rfl

/-- Jankov's weak excluded middle `¬p₀ ∨ ¬¬p₀` over `Fin 1` is not intuitionistically provable
from `∅`. -/
theorem not_intProvable_empty_jankov_fin1 :
    ¬ IntProvable (∅ : Set (IntFormula (Fin 1)))
      ((var (0 : Fin 1)).neg.or (var (0 : Fin 1)).neg.neg) := by
  intro h
  let a : FiveHeyting := ⟨(1, 0), by simp [IsFiveHeyting]⟩
  have heval := h.eval_eq_top (v := fun _ ↦ a) (IntFormula.modelsTheory_empty _)
  simp only [eval_or, eval_neg, eval_var] at heval
  have hcompl : aᶜ = ⟨(0, 1), by simp [IsFiveHeyting]⟩ := rfl
  have hcompl2 : (⟨(0, 1), by simp [IsFiveHeyting]⟩ : FiveHeyting)ᶜ =
      ⟨(1, 0), by simp [IsFiveHeyting]⟩ := rfl
  rw [hcompl, hcompl2] at heval
  have h1 := congrArg (fun x : FiveHeyting ↦ x.val.1) heval
  exact absurd h1 (by decide)

/-- Jankov's weak excluded middle `¬p₀ ∨ ¬¬p₀` over `Fin 1` is base-extension valid, showing that
the `[Infinite α]` hypothesis in `IntFormula.BaseEntails.intProvable` is sharp. -/
theorem baseEntails_empty_jankov_fin1 :
    BaseEntails (∅ : Set (IntFormula (Fin 1)))
      ((var (0 : Fin 1)).neg.or (var (0 : Fin 1)).neg.neg) := by
  intro B C _ _
  rw [baseSupports_or]
  intro C' _ p h₁ _
  refine h₁ C' Set.Subset.rfl ?_
  rw [neg_def, baseSupports_imp]
  intro D _ hD0
  rw [baseSupports_bot]
  intro q
  rw [Fin.eq_zero q, ← baseSupports_var]
  exact hD0

end FinOneCounterexample

end IntFormula
