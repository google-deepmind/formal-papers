module

public import PaperLib.Logic.ProofTheory.SequentCalculus.Defs
public import Mathlib.Data.Set.Basic

import Mathlib.Tactic.Tauto

/-!
# Refutation Systems, Rule Invertibility, and Łukasiewicz Correctness

Abstract proof-theoretic infrastructure for finitary inference and refutation rules, disjunctive
and unary rule invertibility, unprovability preservation, inductive refutability closure, and
Łukasiewicz correctness, completeness, adequacy, and incorrectness over an arbitrary judgment
carrier `J`, together with subsystem non-conservativity, rule-failure localization, and a concrete
sequent-calculus benchmark on the Kleene–Schütte calculus $\mathrm{G3}$ (`PropForm.G3Proves`).

Following Łukasiewicz (1957), Tiomkin (1988), and Goranko (*Studia Logica* 53, 1994), a finitary
rule `r : RefutationRule J` propagates unprovability from all of its premises to its conclusion
(`PreservesUnprovability P r`) constructively whenever `r` is disjunctively invertible for `P`
(`IsDisjInvertible P r`), and classically if and only if `r` is disjunctively invertible for `P`.
Consequently, any refutation system `(A, R)` whose rejection axioms `A` are `P`-unprovable and
whose rules `R` preserve unprovability (in particular, are disjunctively invertible for `P`) is
Ł-correct for `P` (`IsLCorrect P A R`). Dually, if `(A, R)` is Ł-correct for a subsystem `P` and
Ł-incorrect for an extension `P'`, we obtain an explicit separation judgment `s` with
`P' s ∧ ¬ P s` and—whenever `A` remains `P'`-unprovable—an explicit rule `r ∈ R` whose premises
are all `(A, R)`-refutable and `P'`-unprovable while `P' r.concl` holds.

## Main declarations

- `ProofTheory.RefutationRule`, `ProofTheory.RefutationRule.unary`: finitary rules
  `(prems, concl)` and unary rules `([prem], concl)` over an arbitrary judgment space `J`.
- `ProofTheory.IsAdmissible`, `ProofTheory.IsDisjInvertible`, `ProofTheory.IsInvertibleUnary`,
  `ProofTheory.PreservesUnprovability`: forward admissibility, disjunctive converse invertibility,
  unary invertibility, and contrapositive unprovability preservation.
- `ProofTheory.IsDisjInvertible.preservesUnprovability`,
  `ProofTheory.IsInvertibleUnary.preservesUnprovability_unary`,
  `ProofTheory.preservesUnprovability_iff_isDisjInvertible`,
  `ProofTheory.preservesUnprovability_unary_iff_isInvertibleUnary`: constructive forward
  implications and classical Goranko equivalences between rule invertibility and unprovability
  preservation.
- `ProofTheory.Refutable`, `ProofTheory.Refutable.step_unary`, `ProofTheory.Refutable.mono`,
  `ProofTheory.Refutable.of_refutable_axioms`, `ProofTheory.refutable_setOf_refutable_iff`:
  inductive refutability closure from rejection axioms `A` and refutation rules `R`, monotonicity,
  and idempotence.
- `ProofTheory.IsLCorrect`, `ProofTheory.IsLComplete`, `ProofTheory.IsLAdequate`,
  `ProofTheory.IsLIncorrect`, `ProofTheory.isLIncorrect_iff_not_isLCorrect`,
  `ProofTheory.not_isLIncorrect_iff_isLCorrect`,
  `ProofTheory.isLCorrect_of_preservesUnprovability`,
  `ProofTheory.isLCorrect_of_isDisjInvertible`, `ProofTheory.isLCorrect_of_antitone`,
  `ProofTheory.isLAdequate_iff_forall_iff`, `ProofTheory.isLAdequate_compl_empty`: Łukasiewicz
  correctness, completeness, adequacy, and incorrectness, inductive soundness criteria,
  antitonicity, and canonical realization.
- `ProofTheory.exists_not_provable_of_isLCorrect_of_isLIncorrect`,
  `ProofTheory.exists_rule_failure_of_isLIncorrect_of_axioms_unprovable`: subsystem separation
  witness and localization of rule invertibility failure along refutation trees.
- `ProofTheory.g3Proves_impR_invertible`, `ProofTheory.g3AtomRejectAxioms`,
  `ProofTheory.g3AntiImpRRules`, `ProofTheory.isLCorrect_g3Proves_atomReject_antiImpR`,
  `ProofTheory.refutable_g3_bool_example`, `ProofTheory.not_refutable_g3_id_bool`: standalone
  right-implication invertibility and Ł-correctness benchmark on Kleene–Schütte $\mathrm{G3}$
  with positive and negative Boolean witnesses.

## References

* Joseph Vidal-Rosset, *A Proof in Coq that Core Logic is not Paraconsistent*, arXiv:2606.05953
  (2026) (source licensed under CC BY 4.0); companion mechanization:
  https://github.com/joseph-vidal-rosset/core_logic_is_not_paraconsistent.
-/

public section

namespace ProofTheory

universe u

/-! ### Finitary Rules, Admissibility, Invertibility, and Unprovability Preservation -/

/-- A finitary inference or refutation rule over a judgment carrier `J`, consisting of a finite
list of premise judgments `prems : List J` and a conclusion judgment `concl : J`. -/
@[ext]
structure RefutationRule (J : Type*) where
  /-- Finite list of premise judgments of the rule. -/
  prems : List J
  /-- Single conclusion judgment of the rule. -/
  concl : J
  deriving DecidableEq

/-- The unary rule `([prem], concl)` with single premise `prem` and conclusion `concl`. -/
@[expose] def RefutationRule.unary {J : Type*} (prem concl : J) : RefutationRule J :=
  ⟨[prem], concl⟩

/-- Definitional expansion of `RefutationRule.unary`. -/
lemma RefutationRule.unary_def {J : Type*} (prem concl : J) :
    RefutationRule.unary prem concl = ⟨[prem], concl⟩ := by rfl

@[simp, grind =]
theorem RefutationRule.unary_prems {J : Type*} (prem concl : J) :
    (RefutationRule.unary prem concl).prems = [prem] := by rfl

@[simp, grind =]
theorem RefutationRule.unary_concl {J : Type*} (prem concl : J) :
    (RefutationRule.unary prem concl).concl = concl := by rfl

section RuleProperties

variable {J : Type*}

/-- Forward admissibility of a finitary rule `r` for a provability predicate `P : J → Prop`:
if every premise of `r` satisfies `P`, then `r.concl` satisfies `P`. -/
def IsAdmissible (P : J → Prop) (r : RefutationRule J) : Prop :=
  (∀ p ∈ r.prems, P p) → P r.concl

/-- Definitional expansion of `ProofTheory.IsAdmissible`. -/
lemma isAdmissible_def (P : J → Prop) (r : RefutationRule J) :
    IsAdmissible P r = ((∀ p ∈ r.prems, P p) → P r.concl) := by rfl

theorem isAdmissible_iff {P : J → Prop} {r : RefutationRule J} :
    IsAdmissible P r ↔ ((∀ p ∈ r.prems, P p) → P r.concl) := Iff.rfl

/-- Characterization of forward admissibility for a unary rule
`RefutationRule.unary prem concl`. -/
@[grind =]
theorem isAdmissible_unary_iff {P : J → Prop} {prem concl : J} :
    IsAdmissible P (RefutationRule.unary prem concl) ↔ (P prem → P concl) := by
  simp [isAdmissible_iff]

/-- Disjunctive converse invertibility of a finitary rule `r` for `P : J → Prop`:
provability of `r.concl` implies provability of at least one premise `p ∈ r.prems`. -/
def IsDisjInvertible (P : J → Prop) (r : RefutationRule J) : Prop :=
  P r.concl → ∃ p ∈ r.prems, P p

/-- Definitional expansion of `ProofTheory.IsDisjInvertible`. -/
lemma isDisjInvertible_def (P : J → Prop) (r : RefutationRule J) :
    IsDisjInvertible P r = (P r.concl → ∃ p ∈ r.prems, P p) := by rfl

theorem isDisjInvertible_iff {P : J → Prop} {r : RefutationRule J} :
    IsDisjInvertible P r ↔ (P r.concl → ∃ p ∈ r.prems, P p) := Iff.rfl

/-- Characterization of disjunctive invertibility for a unary rule
`RefutationRule.unary prem concl`. -/
@[grind =]
theorem isDisjInvertible_unary_iff {P : J → Prop} {prem concl : J} :
    IsDisjInvertible P (RefutationRule.unary prem concl) ↔ (P concl → P prem) := by
  simp [isDisjInvertible_iff]

/-- Unary invertibility of the judgment pair `(prem, concl)` for `P : J → Prop`:
provability of `concl` implies provability of `prem`. -/
def IsInvertibleUnary (P : J → Prop) (prem concl : J) : Prop :=
  P concl → P prem

/-- Definitional expansion of `ProofTheory.IsInvertibleUnary`. -/
lemma isInvertibleUnary_def (P : J → Prop) (prem concl : J) :
    IsInvertibleUnary P prem concl = (P concl → P prem) := by rfl

theorem isInvertibleUnary_iff {P : J → Prop} {prem concl : J} :
    IsInvertibleUnary P prem concl ↔ (P concl → P prem) := Iff.rfl

/-- Disjunctive invertibility of `RefutationRule.unary prem concl` coincides with
`IsInvertibleUnary P prem concl`. -/
theorem isDisjInvertible_unary_eq (P : J → Prop) (prem concl : J) :
    IsDisjInvertible P (RefutationRule.unary prem concl) = IsInvertibleUnary P prem concl :=
  propext isDisjInvertible_unary_iff

/-- Unprovability preservation of a finitary rule `r` for `P : J → Prop`: if every premise of `r`
is `P`-unprovable, then `r.concl` is `P`-unprovable. -/
def PreservesUnprovability (P : J → Prop) (r : RefutationRule J) : Prop :=
  (∀ p ∈ r.prems, ¬ P p) → ¬ P r.concl

/-- Definitional expansion of `ProofTheory.PreservesUnprovability`. -/
lemma preservesUnprovability_def (P : J → Prop) (r : RefutationRule J) :
    PreservesUnprovability P r = ((∀ p ∈ r.prems, ¬ P p) → ¬ P r.concl) := by rfl

theorem preservesUnprovability_iff {P : J → Prop} {r : RefutationRule J} :
    PreservesUnprovability P r ↔ ((∀ p ∈ r.prems, ¬ P p) → ¬ P r.concl) := Iff.rfl

/-- Characterization of unprovability preservation for a unary rule
`RefutationRule.unary prem concl`. -/
@[grind =]
theorem preservesUnprovability_unary_iff {P : J → Prop} {prem concl : J} :
    PreservesUnprovability P (RefutationRule.unary prem concl) ↔ (¬ P prem → ¬ P concl) := by
  simp [preservesUnprovability_iff]

/-- Constructive forward implication of Goranko's rule-invertibility criterion: any disjunctively
invertible rule preserves unprovability. -/
theorem IsDisjInvertible.preservesUnprovability {P : J → Prop} {r : RefutationRule J}
    (h : IsDisjInvertible P r) : PreservesUnprovability P r :=
  fun hprems hconcl ↦ let ⟨p, hp, hPp⟩ := h hconcl; hprems p hp hPp

/-- Constructive forward implication for unary rules: if `(prem, concl)` is unarily invertible for
`P`, then `RefutationRule.unary prem concl` preserves unprovability for `P`. -/
theorem IsInvertibleUnary.preservesUnprovability_unary {P : J → Prop} {prem concl : J}
    (h : IsInvertibleUnary P prem concl) :
    PreservesUnprovability P (RefutationRule.unary prem concl) :=
  (isDisjInvertible_unary_eq P prem concl ▸ h : IsDisjInvertible P _).preservesUnprovability

/-- Classical Goranko equivalence between unprovability preservation and disjunctive converse
invertibility of a finitary rule `r` relative to `P`. -/
theorem preservesUnprovability_iff_isDisjInvertible {P : J → Prop} {r : RefutationRule J} :
    PreservesUnprovability P r ↔ IsDisjInvertible P r :=
  ⟨fun h hconcl ↦ Classical.byContradiction fun hno ↦
    h (fun p hp hPp ↦ hno ⟨p, hp, hPp⟩) hconcl, IsDisjInvertible.preservesUnprovability⟩

/-- Classical Goranko equivalence for unary rules between unprovability preservation of
`RefutationRule.unary prem concl` and unary invertibility of `(prem, concl)`. -/
theorem preservesUnprovability_unary_iff_isInvertibleUnary {P : J → Prop} {prem concl : J} :
    PreservesUnprovability P (RefutationRule.unary prem concl) ↔ IsInvertibleUnary P prem concl :=
  preservesUnprovability_iff_isDisjInvertible.trans isDisjInvertible_unary_iff

end RuleProperties

/-! ### Inductive Refutability Closure and Closure Properties -/

/-- Inductive refutability closure over `J` generated by a set of rejection axioms `A : Set J` and
a set of finitary refutation rules `R : Set (RefutationRule J)`. -/
inductive Refutable {J : Type*} (A : Set J) (R : Set (RefutationRule J)) : J → Prop
  /-- Every rejection axiom in `A` is refutable. -/
  | ax {s : J} (h : s ∈ A) : Refutable A R s
  /-- If `r ∈ R` and every premise `p ∈ r.prems` is refutable, then `r.concl` is refutable. -/
  | step {r : RefutationRule J} (hr : r ∈ R)
      (hprems : ∀ p ∈ r.prems, Refutable A R p) : Refutable A R r.concl

section RefutableClosure

variable {J : Type*}

/-- Unary specialization of `Refutable.step` along `RefutationRule.unary prem concl ∈ R`. -/
theorem Refutable.step_unary {A : Set J} {R : Set (RefutationRule J)} {prem concl : J}
    (hr : RefutationRule.unary prem concl ∈ R) (hprem : Refutable A R prem) :
    Refutable A R concl :=
  Refutable.step hr (by simpa using hprem)

/-- Monotonicity of `Refutable` in both the rejection axioms `A` and the refutation rules `R`. -/
theorem Refutable.mono {A A' : Set J} {R R' : Set (RefutationRule J)}
    (hA : A ⊆ A') (hR : R ⊆ R') {s : J} (hs : Refutable A R s) : Refutable A' R' s := by
  induction hs with
  | ax h => exact .ax (hA h)
  | step hr _ ih => exact .step (hR hr) ih

/-- Transitivity (cut-elimination / substitution) for `Refutable`: if every axiom in `A'` is
already `(A, R)`-refutable, then every `(A', R)`-refutable judgment is `(A, R)`-refutable. -/
theorem Refutable.of_refutable_axioms {A A' : Set J} {R : Set (RefutationRule J)}
    (hA' : ∀ a ∈ A', Refutable A R a) {s : J} (hs : Refutable A' R s) : Refutable A R s := by
  induction hs with
  | ax h => exact hA' _ h
  | step hr _ ih => exact .step hr ih

/-- Idempotence of the refutation closure operator `A ↦ {x | Refutable A R x}` for fixed `R`. -/
@[simp]
theorem refutable_setOf_refutable_iff {A : Set J} {R : Set (RefutationRule J)} {s : J} :
    Refutable {x | Refutable A R x} R s ↔ Refutable A R s :=
  ⟨Refutable.of_refutable_axioms fun _ ha ↦ ha, fun hs ↦ .ax hs⟩

end RefutableClosure

/-! ### Łukasiewicz Correctness, Completeness, Adequacy, and Subsystem Non-Conservativity -/

section LukasiewiczCorrectness

variable {J : Type*}

/-- Łukasiewicz correctness (refutation soundness) of `(A, R)` for `P`: every `(A, R)`-refutable
judgment is `P`-unprovable. -/
def IsLCorrect (P : J → Prop) (A : Set J) (R : Set (RefutationRule J)) : Prop :=
  ∀ s, Refutable A R s → ¬ P s

/-- Definitional expansion of `ProofTheory.IsLCorrect`. -/
lemma isLCorrect_def (P : J → Prop) (A : Set J) (R : Set (RefutationRule J)) :
    IsLCorrect P A R = (∀ s, Refutable A R s → ¬ P s) := by rfl

theorem isLCorrect_iff {P : J → Prop} {A : Set J} {R : Set (RefutationRule J)} :
    IsLCorrect P A R ↔ ∀ s, Refutable A R s → ¬ P s := Iff.rfl

/-- Łukasiewicz completeness (refutation completeness) of `(A, R)` for `P`: every `P`-unprovable
judgment is `(A, R)`-refutable. -/
def IsLComplete (P : J → Prop) (A : Set J) (R : Set (RefutationRule J)) : Prop :=
  ∀ s, ¬ P s → Refutable A R s

/-- Definitional expansion of `ProofTheory.IsLComplete`. -/
lemma isLComplete_def (P : J → Prop) (A : Set J) (R : Set (RefutationRule J)) :
    IsLComplete P A R = (∀ s, ¬ P s → Refutable A R s) := by rfl

theorem isLComplete_iff {P : J → Prop} {A : Set J} {R : Set (RefutationRule J)} :
    IsLComplete P A R ↔ ∀ s, ¬ P s → Refutable A R s := Iff.rfl

/-- Łukasiewicz adequacy of `(A, R)` for `P`: simultaneous Ł-correctness and Ł-completeness. -/
def IsLAdequate (P : J → Prop) (A : Set J) (R : Set (RefutationRule J)) : Prop :=
  IsLCorrect P A R ∧ IsLComplete P A R

/-- Definitional expansion of `ProofTheory.IsLAdequate`. -/
lemma isLAdequate_def (P : J → Prop) (A : Set J) (R : Set (RefutationRule J)) :
    IsLAdequate P A R = (IsLCorrect P A R ∧ IsLComplete P A R) := by rfl

theorem isLAdequate_iff {P : J → Prop} {A : Set J} {R : Set (RefutationRule J)} :
    IsLAdequate P A R ↔ IsLCorrect P A R ∧ IsLComplete P A R := Iff.rfl

/-- Łukasiewicz incorrectness of `(A, R)` for `P`: existence of a judgment that is both
`(A, R)`-refutable and `P`-provable. -/
def IsLIncorrect (P : J → Prop) (A : Set J) (R : Set (RefutationRule J)) : Prop :=
  ∃ s, Refutable A R s ∧ P s

/-- Definitional expansion of `ProofTheory.IsLIncorrect`. -/
lemma isLIncorrect_def (P : J → Prop) (A : Set J) (R : Set (RefutationRule J)) :
    IsLIncorrect P A R = (∃ s, Refutable A R s ∧ P s) := by rfl

theorem isLIncorrect_iff {P : J → Prop} {A : Set J} {R : Set (RefutationRule J)} :
    IsLIncorrect P A R ↔ ∃ s, Refutable A R s ∧ P s := Iff.rfl

/-- Classical duality between Ł-incorrectness and negation of Ł-correctness. -/
theorem isLIncorrect_iff_not_isLCorrect {P : J → Prop} {A : Set J} {R : Set (RefutationRule J)} :
    IsLIncorrect P A R ↔ ¬ IsLCorrect P A R := by
  simp only [isLIncorrect_iff, isLCorrect_iff]
  push Not
  rfl

/-- Classical duality characterizing Ł-correctness as absence of Ł-incorrectness. -/
theorem not_isLIncorrect_iff_isLCorrect {P : J → Prop} {A : Set J} {R : Set (RefutationRule J)} :
    ¬ IsLIncorrect P A R ↔ IsLCorrect P A R :=
  not_iff_comm.mp isLIncorrect_iff_not_isLCorrect.symm

/-- Inductive Ł-correctness criterion: if every rejection axiom in `A` is `P`-unprovable and every
rule in `R` preserves unprovability for `P`, then `(A, R)` is Ł-correct for `P`. -/
theorem isLCorrect_of_preservesUnprovability {P : J → Prop} {A : Set J}
    {R : Set (RefutationRule J)} (hA : ∀ a ∈ A, ¬ P a)
    (hR : ∀ r ∈ R, PreservesUnprovability P r) : IsLCorrect P A R := by
  intro s hs
  induction hs with
  | ax h => exact hA _ h
  | step hr _ ih => exact hR _ hr ih

/-- Constructive Goranko Ł-correctness criterion: if every rejection axiom in `A` is `P`-unprovable
and every rule in `R` is disjunctively invertible for `P`, then `(A, R)` is Ł-correct for `P`. -/
theorem isLCorrect_of_isDisjInvertible {P : J → Prop} {A : Set J} {R : Set (RefutationRule J)}
    (hA : ∀ a ∈ A, ¬ P a) (hR : ∀ r ∈ R, IsDisjInvertible P r) : IsLCorrect P A R :=
  isLCorrect_of_preservesUnprovability hA fun r hr ↦ (hR r hr).preservesUnprovability

/-- Antitonicity of Ł-correctness along deductively weaker subsystems `P' ≤ P`. -/
theorem isLCorrect_of_antitone {P P' : J → Prop} {A : Set J} {R : Set (RefutationRule J)}
    (hsub : ∀ s, P' s → P s) (hcorr : IsLCorrect P A R) : IsLCorrect P' A R :=
  fun s hs hP' ↦ hcorr s hs (hsub s hP')

/-- Characterization of Ł-adequacy as exact extensional coincidence between `(A, R)`-refutability
and `P`-unprovability. -/
theorem isLAdequate_iff_forall_iff {P : J → Prop} {A : Set J} {R : Set (RefutationRule J)} :
    IsLAdequate P A R ↔ ∀ s, Refutable A R s ↔ ¬ P s :=
  ⟨fun ⟨hc, hcomp⟩ s ↦ ⟨hc s, hcomp s⟩, fun h ↦ ⟨fun s ↦ (h s).mp, fun s ↦ (h s).mpr⟩⟩

/-- The canonical rule-free system `({s | ¬ P s}, ∅)` is Ł-adequate for any `P : J → Prop`. -/
theorem isLAdequate_compl_empty (P : J → Prop) : IsLAdequate P {s | ¬ P s} ∅ :=
  ⟨isLCorrect_of_preservesUnprovability (fun _ ha ↦ ha) (fun _ hr ↦ False.elim hr),
    fun _ hs ↦ .ax hs⟩

/-- Syntactic separation witness: if `(A, R)` is Ł-correct for `P` and Ł-incorrect for `P'`, then
some judgment `s : J` is provable in `P'` and unprovable in `P`. -/
theorem exists_not_provable_of_isLCorrect_of_isLIncorrect {P P' : J → Prop} {A : Set J}
    {R : Set (RefutationRule J)} (hP : IsLCorrect P A R) (hP' : IsLIncorrect P' A R) :
    ∃ s, P' s ∧ ¬ P s :=
  let ⟨s, hs, hP's⟩ := hP'
  ⟨s, hP's, hP s hs⟩

/-- Rule-failure localization: if `(A, R)` is Ł-incorrect for `P'` while all rejection axioms in
`A` remain `P'`-unprovable, then some rule `r ∈ R` has all premises `(A, R)`-refutable and
`P'`-unprovable while its conclusion `r.concl` is `P'`-provable. -/
theorem exists_rule_failure_of_isLIncorrect_of_axioms_unprovable {P' : J → Prop} {A : Set J}
    {R : Set (RefutationRule J)} (hinc : IsLIncorrect P' A R) (hA : ∀ a ∈ A, ¬ P' a) :
    ∃ r ∈ R, (∀ p ∈ r.prems, Refutable A R p ∧ ¬ P' p) ∧ P' r.concl := by
  by_contra hno
  rcases hinc with ⟨s, hs, hP's⟩
  have hsound : ∀ x, Refutable A R x → Refutable A R x ∧ ¬ P' x := by
    intro x hx
    induction hx with
    | ax ha => exact ⟨.ax ha, hA _ ha⟩
    | @step r hr _ ih =>
      exact ⟨.step hr fun p hp ↦ (ih p hp).1, fun hconcl ↦ hno ⟨r, hr, ih, hconcl⟩⟩
  exact (hsound s hs).2 hP's

end LukasiewiczCorrectness

/-! ### Kleene–Schütte $\mathrm{G3}$ Sequent Benchmark -/

section G3SequentBenchmark

variable {α : Type u}

private def g3WeakenLocal {Γ Δ : List (PropForm α)} (d : G3Deriv Γ Δ) :
    ∀ {Γ' Δ' : List (PropForm α)}, (∀ x ∈ Γ, x ∈ Γ') → (∀ y ∈ Δ, y ∈ Δ') → G3Deriv Γ' Δ' :=
  match d with
  | .ax a hL hR => fun hΓ hΔ ↦ .ax a (hΓ _ hL) (hΔ _ hR)
  | .botL h => fun hΓ _ ↦ .botL (hΓ _ h)
  | .impL φ ψ h d₁ d₂ => fun hΓ hΔ ↦ .impL φ ψ (hΓ _ h)
      (g3WeakenLocal d₁ hΓ
        (fun y hy ↦ List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (hΔ y))))
      (g3WeakenLocal d₂
        (fun x hx ↦ List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (hΓ x))) hΔ)
  | .impR φ ψ h d₀ => fun hΓ hΔ ↦ .impR φ ψ (hΔ _ h)
      (g3WeakenLocal d₀
        (fun x hx ↦ List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (hΓ x)))
        (fun y hy ↦ List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (hΔ y))))

private noncomputable def g3InvImpRAux (φ ψ : PropForm α) {Γ₀ Δ₀ : List (PropForm α)}
    (d : G3Deriv Γ₀ Δ₀) {Γ' Δ' : List (PropForm α)} (hΓ : ∀ x ∈ Γ₀, x ∈ φ :: Γ')
    (hΔ : ∀ y ∈ Δ₀, y = φ.imp ψ ∨ y ∈ ψ :: Δ') : G3Deriv (φ :: Γ') (ψ :: Δ') :=
  match d with
  | .ax a hL hR => .ax a (hΓ _ hL) ((hΔ (.var a) hR).resolve_left nofun)
  | .botL h => .botL (hΓ _ h)
  | .impL α₁ β₁ h d₁ d₂ => by
    have e₁ : G3Deriv (φ :: Γ') (ψ :: α₁ :: Δ') :=
      g3InvImpRAux φ ψ d₁ hΓ fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Or.inr (List.mem_cons_of_mem ψ List.mem_cons_self)
        · exact (hΔ y hy').imp_right fun hy'' ↦ by simp only [List.mem_cons] at hy'' ⊢; tauto
    have e₂ : G3Deriv (φ :: β₁ :: Γ') (ψ :: Δ') :=
      g3InvImpRAux φ ψ d₂
        (fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_of_mem φ List.mem_cons_self
          · have hx'' := hΓ x hx'
            simp only [List.mem_cons] at hx'' ⊢; tauto) hΔ
    exact .impL α₁ β₁ (hΓ _ h)
      (g3WeakenLocal e₁ (fun _ hx ↦ hx) fun _ hy ↦ by simp only [List.mem_cons] at hy ⊢; tauto)
      (g3WeakenLocal e₂ (fun _ hx ↦ by simp only [List.mem_cons] at hx ⊢; tauto) fun _ hy ↦ hy)
  | .impR α₁ β₁ h d₀ => by
    classical
    exact if hEq : α₁.imp β₁ = φ.imp ψ then by
      injection hEq with hα hβ; subst hα hβ
      exact g3InvImpRAux α₁ β₁ d₀
        (fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact hΓ x hx')
        (fun y hy ↦ by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact Or.inr List.mem_cons_self
          · exact hΔ y hy')
    else by
      have hmem : α₁.imp β₁ ∈ ψ :: Δ' := (hΔ _ h).resolve_left hEq
      have e₀ : G3Deriv (φ :: α₁ :: Γ') (ψ :: β₁ :: Δ') :=
        g3InvImpRAux φ ψ d₀
          (fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_of_mem φ List.mem_cons_self
            · have hx'' := hΓ x hx'
              simp only [List.mem_cons] at hx'' ⊢; tauto)
          (fun y hy ↦ by
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact Or.inr (List.mem_cons_of_mem ψ List.mem_cons_self)
            · exact (hΔ y hy').imp_right fun hy'' ↦ by simp only [List.mem_cons] at hy'' ⊢; tauto)
      exact .impR α₁ β₁ hmem
        (g3WeakenLocal e₀ (fun _ hx ↦ by simp only [List.mem_cons] at hx ⊢; tauto)
          (fun _ hy ↦ by simp only [List.mem_cons] at hy ⊢; tauto))

/-- Right-implication invertibility in Kleene–Schütte $\mathrm{G3}$ expressed as unary rule
invertibility for uncurried sequent provability `fun s ↦ PropForm.G3Proves s.1 s.2`. -/
theorem g3Proves_impR_invertible (Γ Δ : List (PropForm α)) (φ ψ : PropForm α) :
    IsInvertibleUnary (fun s : List (PropForm α) × List (PropForm α) ↦ PropForm.G3Proves s.1 s.2)
      (φ :: Γ, ψ :: Δ) (Γ, (φ.imp ψ) :: Δ) := by
  rw [isInvertibleUnary_iff, PropForm.g3Proves_iff, PropForm.g3Proves_iff]
  exact fun ⟨d⟩ ↦ ⟨g3InvImpRAux φ ψ d (fun _ hx ↦ List.mem_cons_of_mem φ hx) fun y hy ↦
    (List.mem_cons.mp hy).imp_right (List.mem_cons_of_mem ψ)⟩

/-- Distinct-atom sequent rejection axioms `{([p_a], [p_b]) | a ≠ b}` over `PropForm α`. -/
def g3AtomRejectAxioms (α : Type u) : Set (List (PropForm α) × List (PropForm α)) :=
  {s | ∃ a b : α, a ≠ b ∧ s = ([.var a], [.var b])}

/-- Definitional expansion of `ProofTheory.g3AtomRejectAxioms`. -/
lemma g3AtomRejectAxioms_def (α : Type u) :
    g3AtomRejectAxioms α = {s | ∃ a b : α, a ≠ b ∧ s = ([.var a], [.var b])} := by rfl

theorem mem_g3AtomRejectAxioms_iff {s : List (PropForm α) × List (PropForm α)} :
    s ∈ g3AtomRejectAxioms α ↔ ∃ a b : α, a ≠ b ∧ s = ([.var a], [.var b]) := Iff.rfl

/-- Contrapositive right-implication unary refutation rules
`RefutationRule.unary (φ :: Γ, ψ :: Δ) (Γ, (φ.imp ψ) :: Δ)` over `PropForm α`. -/
def g3AntiImpRRules (α : Type u) :
    Set (RefutationRule (List (PropForm α) × List (PropForm α))) :=
  {r | ∃ (Γ Δ : List (PropForm α)) (φ ψ : PropForm α),
    r = RefutationRule.unary (φ :: Γ, ψ :: Δ) (Γ, (φ.imp ψ) :: Δ)}

/-- Definitional expansion of `ProofTheory.g3AntiImpRRules`. -/
lemma g3AntiImpRRules_def (α : Type u) :
    g3AntiImpRRules α = {r | ∃ (Γ Δ : List (PropForm α)) (φ ψ : PropForm α),
      r = RefutationRule.unary (φ :: Γ, ψ :: Δ) (Γ, (φ.imp ψ) :: Δ)} := by rfl

theorem mem_g3AntiImpRRules_iff
    {r : RefutationRule (List (PropForm α) × List (PropForm α))} :
    r ∈ g3AntiImpRRules α ↔ ∃ (Γ Δ : List (PropForm α)) (φ ψ : PropForm α),
      r = RefutationRule.unary (φ :: Γ, ψ :: Δ) (Γ, (φ.imp ψ) :: Δ) := Iff.rfl

private lemma not_g3Proves_var_ne {a b : α} (hab : a ≠ b) :
    ¬ PropForm.G3Proves [.var a] [.var b] := by
  rw [PropForm.g3Proves_iff]
  rintro ⟨d⟩
  cases d with
  | ax c hL hR =>
    simp only [List.mem_singleton, PropForm.var.injEq] at hL hR
    exact hab (hL.symm.trans hR)
  | botL h => simp at h
  | impL _ _ h _ _ => simp at h
  | impR _ _ h _ => simp at h

/-- Łukasiewicz correctness of `(g3AtomRejectAxioms α, g3AntiImpRRules α)` for Kleene–Schütte
$\mathrm{G3}$ sequent provability over any atom type `α`. -/
theorem isLCorrect_g3Proves_atomReject_antiImpR :
    IsLCorrect (fun s : List (PropForm α) × List (PropForm α) ↦ PropForm.G3Proves s.1 s.2)
      (g3AtomRejectAxioms α) (g3AntiImpRRules α) := by
  refine isLCorrect_of_isDisjInvertible ?_ ?_
  · rintro _ ⟨a, b, hab, rfl⟩
    exact not_g3Proves_var_ne hab
  · rintro _ ⟨Γ, Δ, φ, ψ, rfl⟩
    rw [isDisjInvertible_unary_eq]
    exact g3Proves_impR_invertible Γ Δ φ ψ

/-- Positive Boolean witness: the non-theorem `([] ⇒ [p_true → p_false])` is refutable in
`(g3AtomRejectAxioms Bool, g3AntiImpRRules Bool)`. -/
theorem refutable_g3_bool_example :
    Refutable (g3AtomRejectAxioms Bool) (g3AntiImpRRules Bool)
      ([], [PropForm.imp (.var true) (.var false)]) :=
  Refutable.step_unary
    (mem_g3AntiImpRRules_iff.mpr ⟨[], [], .var true, .var false, rfl⟩)
    (Refutable.ax (mem_g3AtomRejectAxioms_iff.mpr ⟨true, false, by decide, rfl⟩))

/-- Negative Boolean witness: the $\mathrm{G3}$-provable identity sequent
`([] ⇒ [p_true → p_true])` is not refutable in
`(g3AtomRejectAxioms Bool, g3AntiImpRRules Bool)`. -/
theorem not_refutable_g3_id_bool :
    ¬ Refutable (g3AtomRejectAxioms Bool) (g3AntiImpRRules Bool)
      ([], [PropForm.imp (.var true) (.var true)]) := by
  intro href
  refine isLCorrect_g3Proves_atomReject_antiImpR _ href ?_
  dsimp only
  rw [PropForm.g3Proves_iff]
  exact ⟨.impR (.var true) (.var true) List.mem_cons_self
    (.ax true List.mem_cons_self List.mem_cons_self)⟩

end G3SequentBenchmark

end ProofTheory
