module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Logic.Relation

/-!
# Answer Set Programming: Disjunctive Logic Programs and Gelfond–Lifschitz Semantics

This module defines the foundational syntax and Gelfond–Lifschitz answer-set (stable-model)
semantics for propositional disjunctive logic programs over an arbitrary atom type `α`.

## Main declarations

- `AnswerSet.Rule`: disjunctive rules `a₁ ∨ … ∨ aₖ ← b₁, …, bₘ, not c₁, …, not cₙ` with finite
  `head`, `posBody`, and `negBody` atom sets.
- `AnswerSet.Rule.atoms`, `AnswerSet.Rule.reduct`, `AnswerSet.Rule.IsPositive`,
  `AnswerSet.Rule.IsNormal`, `AnswerSet.Rule.IsDisjunctive`, `AnswerSet.Rule.IsFact`,
  `AnswerSet.Rule.Satisfies`: rule atom set, positive rule reduct, syntactic fragments, and
  classical satisfaction.
- `AnswerSet.Rule.reduct_reduct`, `AnswerSet.Rule.satisfies_iff_forall`,
  `AnswerSet.Rule.satisfies_of_isPositive`, `AnswerSet.Rule.satisfies_of_isFact`,
  `AnswerSet.Rule.satisfies_iff_reduct_of_disjoint`: structural and satisfaction API for rules.
- `AnswerSet.Program`: logic programs represented by a set `rules : Set (Rule α)`, with
  `Membership (Rule α) (Program α)`.
- `AnswerSet.Program.atoms`, `AnswerSet.Program.IsModel`, `AnswerSet.Program.reduct`,
  `AnswerSet.Program.IsAnswerSet`, `AnswerSet.Program.answerSets`: program atoms, classical
  models, Gelfond–Lifschitz reduct, and answer sets (minimal models of the reduct).
- `AnswerSet.Program.IsPositive`, `AnswerSet.Program.IsNormal`,
  `AnswerSet.Program.IsDisjunctive`, `AnswerSet.Program.PosDepEdge`,
  `AnswerSet.Program.IsHeadCycleFree`: positive, normal, disjunctive, and head-cycle-free
  programs.
- `AnswerSet.Program.isPositive_reduct`, `AnswerSet.Program.isModel_reduct_iff`,
  `AnswerSet.Program.isAnswerSet_iff_minimal_reduct`,
  `AnswerSet.Program.IsNormal.isHeadCycleFree`, `AnswerSet.Program.IsAnswerSet.eq_of_subset`:
  core semantic properties of models, reducts, answer sets, and head-cycle-freeness.

## References

* Mohimenul Kabir, Kuldeep S Meel, *A Simple and Effective ASP-Based Tool for Enumerating
  Minimal Hitting Sets*, arXiv:2507.09194 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AnswerSet

/-- A propositional disjunctive logic programming rule with finite head `head`, finite positive
body `posBody`, and finite default-negated body `negBody`. -/
@[ext]
structure Rule (α : Type*) where
  /-- The finite set of head atoms of the disjunctive rule. -/
  head : Finset α
  /-- The finite set of positive body atoms of the rule. -/
  posBody : Finset α
  /-- The finite set of default-negated body atoms of the rule. -/
  negBody : Finset α

namespace Rule

variable {α : Type*}

/-- The set of all atoms appearing in the head, positive body, or negative body of `r`. -/
def atoms (r : Rule α) : Set α :=
  (r.head : Set α) ∪ (r.posBody : Set α) ∪ (r.negBody : Set α)

theorem atoms_def (r : Rule α) :
    r.atoms = (r.head : Set α) ∪ (r.posBody : Set α) ∪ (r.negBody : Set α) := rfl

@[simp, grind =]
theorem mem_atoms_iff {r : Rule α} {a : α} :
    a ∈ r.atoms ↔ a ∈ r.head ∨ a ∈ r.posBody ∨ a ∈ r.negBody := by
  simp [atoms_def, or_assoc]

/-- The head atoms of `r` are contained in `r.atoms`. -/
theorem head_subset_atoms (r : Rule α) : (r.head : Set α) ⊆ r.atoms :=
  fun _ ha ↦ mem_atoms_iff.mpr (Or.inl ha)

/-- The positive body atoms of `r` are contained in `r.atoms`. -/
theorem posBody_subset_atoms (r : Rule α) : (r.posBody : Set α) ⊆ r.atoms :=
  fun _ hb ↦ mem_atoms_iff.mpr (Or.inr (Or.inl hb))

/-- The negative body atoms of `r` are contained in `r.atoms`. -/
theorem negBody_subset_atoms (r : Rule α) : (r.negBody : Set α) ⊆ r.atoms :=
  fun _ hc ↦ mem_atoms_iff.mpr (Or.inr (Or.inr hc))

/-- The positive reduct of a rule `r`, obtained by removing its default-negated body. -/
def reduct (r : Rule α) : Rule α :=
  ⟨r.head, r.posBody, ∅⟩

theorem reduct_def (r : Rule α) : r.reduct = ⟨r.head, r.posBody, ∅⟩ := rfl

@[simp, grind =]
theorem head_reduct (r : Rule α) : r.reduct.head = r.head := rfl

@[simp, grind =]
theorem posBody_reduct (r : Rule α) : r.reduct.posBody = r.posBody := rfl

@[simp, grind =]
theorem negBody_reduct (r : Rule α) : r.reduct.negBody = ∅ := rfl

/-- Taking the reduct of a rule is idempotent. -/
@[simp]
theorem reduct_reduct (r : Rule α) : r.reduct.reduct = r.reduct := rfl

/-- Every atom occurring in `r.reduct` also occurs in `r`. -/
theorem atoms_reduct_subset (r : Rule α) : r.reduct.atoms ⊆ r.atoms := by
  intro a ha
  rw [mem_atoms_iff, head_reduct, posBody_reduct, negBody_reduct] at ha
  rcases ha with ha | ha | ha
  · exact mem_atoms_iff.mpr (Or.inl ha)
  · exact mem_atoms_iff.mpr (Or.inr (Or.inl ha))
  · exact absurd ha (Finset.notMem_empty a)

/-- A rule is positive if its default-negated body is empty. -/
def IsPositive (r : Rule α) : Prop :=
  r.negBody = ∅

theorem isPositive_def (r : Rule α) : r.IsPositive ↔ r.negBody = ∅ := Iff.rfl

@[simp, grind =]
theorem isPositive_iff {r : Rule α} : r.IsPositive ↔ r.negBody = ∅ := Iff.rfl

/-- The reduct of any rule is positive. -/
theorem isPositive_reduct (r : Rule α) : r.reduct.IsPositive := rfl

/-- A positive rule is equal to its own reduct. -/
theorem reduct_eq_self_of_isPositive {r : Rule α} (h : r.IsPositive) : r.reduct = r :=
  Rule.ext rfl rfl (isPositive_iff.mp h).symm

/-- A rule is positive if and only if it equals its own reduct. -/
theorem isPositive_iff_reduct_eq_self {r : Rule α} : r.IsPositive ↔ r.reduct = r :=
  ⟨reduct_eq_self_of_isPositive, fun h ↦ h ▸ r.isPositive_reduct⟩

/-- A rule is normal if its head contains at most one atom. -/
def IsNormal (r : Rule α) : Prop :=
  r.head.card ≤ 1

theorem isNormal_def (r : Rule α) : r.IsNormal ↔ r.head.card ≤ 1 := Iff.rfl

@[simp, grind =]
theorem isNormal_iff {r : Rule α} : r.IsNormal ↔ r.head.card ≤ 1 := Iff.rfl

/-- Taking the reduct preserves normality of a rule. -/
theorem isNormal_reduct_iff {r : Rule α} : r.reduct.IsNormal ↔ r.IsNormal := Iff.rfl

/-- Any two head atoms of a normal rule are equal. -/
theorem IsNormal.eq_of_mem_head {r : Rule α} (hr : r.IsNormal) {a b : α}
    (ha : a ∈ r.head) (hb : b ∈ r.head) : a = b :=
  Finset.card_le_one.mp hr a ha b hb

/-- A rule is properly disjunctive if its head contains at least two atoms. -/
def IsDisjunctive (r : Rule α) : Prop :=
  2 ≤ r.head.card

theorem isDisjunctive_def (r : Rule α) : r.IsDisjunctive ↔ 2 ≤ r.head.card := Iff.rfl

@[simp, grind =]
theorem isDisjunctive_iff {r : Rule α} : r.IsDisjunctive ↔ 2 ≤ r.head.card := Iff.rfl

/-- A rule is properly disjunctive if and only if it is not normal. -/
theorem isDisjunctive_iff_not_isNormal {r : Rule α} : r.IsDisjunctive ↔ ¬ r.IsNormal := by
  simp only [isDisjunctive_iff, isNormal_iff]
  omega

/-- Taking the reduct preserves disjunctiveness of a rule. -/
theorem isDisjunctive_reduct_iff {r : Rule α} : r.reduct.IsDisjunctive ↔ r.IsDisjunctive := Iff.rfl

/-- A rule is a fact if both its positive and negative bodies are empty. -/
def IsFact (r : Rule α) : Prop :=
  r.posBody = ∅ ∧ r.negBody = ∅

theorem isFact_def (r : Rule α) : r.IsFact ↔ r.posBody = ∅ ∧ r.negBody = ∅ := Iff.rfl

@[simp, grind =]
theorem isFact_iff {r : Rule α} : r.IsFact ↔ r.posBody = ∅ ∧ r.negBody = ∅ := Iff.rfl

/-- Every fact is a positive rule. -/
theorem IsFact.isPositive {r : Rule α} (h : r.IsFact) : r.IsPositive := h.2

/-- Classical satisfaction of a rule `r` by a set `M` of atoms: either `r.head ∪ r.negBody`
intersects `M`, or some atom of `r.posBody` fails to belong to `M`. -/
def Satisfies (r : Rule α) (M : Set α) : Prop :=
  (((r.head : Set α) ∪ (r.negBody : Set α)) ∩ M).Nonempty ∨ ((r.posBody : Set α) \ M).Nonempty

theorem satisfies_def (r : Rule α) (M : Set α) :
    r.Satisfies M ↔
      (((r.head : Set α) ∪ (r.negBody : Set α)) ∩ M).Nonempty ∨
        ((r.posBody : Set α) \ M).Nonempty :=
  Iff.rfl

@[simp, grind =]
theorem satisfies_iff {r : Rule α} {M : Set α} :
    r.Satisfies M ↔
      (((r.head : Set α) ∪ (r.negBody : Set α)) ∩ M).Nonempty ∨
        ((r.posBody : Set α) \ M).Nonempty :=
  Iff.rfl

/-- Implicational characterization of rule satisfaction: `r` is satisfied by `M` if and only if
whenever every positive body atom is in `M` and no negative body atom is in `M`, at least one head
atom is in `M`. -/
theorem satisfies_iff_forall {r : Rule α} {M : Set α} :
    r.Satisfies M ↔
      ((∀ b ∈ r.posBody, b ∈ M) → (∀ c ∈ r.negBody, c ∉ M) → ∃ a ∈ r.head, a ∈ M) := by
  classical
  rw [satisfies_iff]
  constructor
  · rintro (⟨x, (hx | hx), hxM⟩ | ⟨b, hb, hbM⟩) hpos hneg
    · exact ⟨x, hx, hxM⟩
    · exact absurd hxM (hneg x hx)
    · exact absurd (hpos b hb) hbM
  · intro h
    by_cases hpos : ∀ b ∈ r.posBody, b ∈ M
    · by_cases hneg : ∀ c ∈ r.negBody, c ∉ M
      · obtain ⟨a, ha, haM⟩ := h hpos hneg
        exact Or.inl ⟨a, Or.inl ha, haM⟩
      · push Not at hneg
        obtain ⟨c, hc, hcM⟩ := hneg
        exact Or.inl ⟨c, Or.inr hc, hcM⟩
    · push Not at hpos
      obtain ⟨b, hb, hbM⟩ := hpos
      exact Or.inr ⟨b, hb, hbM⟩

/-- Characterization of satisfaction for positive rules: a positive rule `r` is satisfied by `M`
if and only if whenever all positive body atoms belong to `M`, some head atom belongs to `M`. -/
theorem satisfies_of_isPositive {r : Rule α} {M : Set α} (hr : r.IsPositive) :
    r.Satisfies M ↔ ((∀ b ∈ r.posBody, b ∈ M) → ∃ a ∈ r.head, a ∈ M) := by
  rw [satisfies_iff_forall]
  simp [isPositive_iff.mp hr]

/-- Characterization of satisfaction for facts: a fact `r` is satisfied by `M` if and only if at
least one head atom belongs to `M`. -/
theorem satisfies_of_isFact {r : Rule α} {M : Set α} (hr : r.IsFact) :
    r.Satisfies M ↔ ∃ a ∈ r.head, a ∈ M := by
  rw [satisfies_of_isPositive hr.isPositive]
  simp [hr.1]

/-- Satisfaction of a rule's reduct simplifies to the positive implicational condition. -/
theorem satisfies_reduct_iff {r : Rule α} {M : Set α} :
    r.reduct.Satisfies M ↔ ((∀ b ∈ r.posBody, b ∈ M) → ∃ a ∈ r.head, a ∈ M) := by
  simpa using satisfies_of_isPositive r.isPositive_reduct

/-- If `M` satisfies `r.reduct`, then `M` satisfies `r`. -/
theorem satisfies_of_satisfies_reduct {r : Rule α} {M : Set α} (h : r.reduct.Satisfies M) :
    r.Satisfies M :=
  satisfies_iff_forall.mpr fun hpos _ ↦ (satisfies_reduct_iff.mp h) hpos

/-- Any rule whose negative body intersects `M` is satisfied by `M`. -/
theorem satisfies_of_not_disjoint {r : Rule α} {M : Set α}
    (h : ¬ Disjoint (r.negBody : Set α) M) : r.Satisfies M := by
  rw [Set.not_disjoint_iff] at h
  obtain ⟨c, hc, hcM⟩ := h
  exact satisfies_iff.mpr (Or.inl ⟨c, Or.inr hc, hcM⟩)

/-- When `M` is disjoint from `r.negBody`, satisfaction of `r` by `M` is equivalent to
satisfaction of `r.reduct` by `M`. -/
theorem satisfies_iff_reduct_of_disjoint {r : Rule α} {M : Set α}
    (hdisj : Disjoint (r.negBody : Set α) M) :
    r.Satisfies M ↔ r.reduct.Satisfies M := by
  rw [satisfies_iff_forall, satisfies_reduct_iff]
  constructor
  · intro h hpos
    exact h hpos fun c hc hcM ↦ Set.disjoint_left.mp hdisj hc hcM
  · intro h hpos _
    exact h hpos

/-- When `M` is disjoint from `r.negBody` and `M' ⊆ M`, satisfaction of `r` by `M'` is
equivalent to satisfaction of `r.reduct` by `M'`. -/
theorem satisfies_iff_reduct_of_disjoint_of_subset {r : Rule α} {M M' : Set α}
    (hdisj : Disjoint (r.negBody : Set α) M) (hsub : M' ⊆ M) :
    r.Satisfies M' ↔ r.reduct.Satisfies M' :=
  satisfies_iff_reduct_of_disjoint (hdisj.mono_right hsub)

end Rule

/-- A disjunctive propositional logic program over atom type `α`, given by a set of rules. -/
@[ext]
structure Program (α : Type*) where
  /-- The set of rules comprising the logic program. -/
  rules : Set (Rule α)

namespace Program

variable {α : Type*}

/-- Membership of a rule `r` in a logic program `P` means `r ∈ P.rules`. -/
instance : Membership (Rule α) (Program α) where
  mem P r := r ∈ P.rules

@[simp]
theorem mem_iff {P : Program α} {r : Rule α} : r ∈ P ↔ r ∈ P.rules := Iff.rfl

/-- The set of all atoms occurring in any rule of `P`. -/
def atoms (P : Program α) : Set α :=
  ⋃ r ∈ P.rules, r.atoms

theorem atoms_def (P : Program α) : P.atoms = ⋃ r ∈ P.rules, r.atoms := rfl

@[simp, grind =]
theorem mem_atoms_iff {P : Program α} {a : α} :
    a ∈ P.atoms ↔ ∃ r ∈ P.rules, a ∈ r.atoms := by
  simp [atoms_def]

/-- The atoms of any rule belonging to `P` are contained in `P.atoms`. -/
theorem atoms_subset_of_mem {P : Program α} {r : Rule α} (hr : r ∈ P.rules) :
    r.atoms ⊆ P.atoms :=
  fun _ ha ↦ mem_atoms_iff.mpr ⟨r, hr, ha⟩

/-- Classical model relation: `M` is a model of `P` if `M` satisfies every rule of `P`. -/
def IsModel (P : Program α) (M : Set α) : Prop :=
  ∀ r ∈ P.rules, r.Satisfies M

theorem isModel_def (P : Program α) (M : Set α) :
    P.IsModel M ↔ ∀ r ∈ P.rules, r.Satisfies M := Iff.rfl

@[simp, grind =]
theorem isModel_iff {P : Program α} {M : Set α} :
    P.IsModel M ↔ ∀ r ∈ P.rules, r.Satisfies M := Iff.rfl

/-- Models are closed downward under rule-set inclusion. -/
theorem IsModel.mono_rules {P Q : Program α} {M : Set α}
    (hPQ : P.rules ⊆ Q.rules) (hM : Q.IsModel M) : P.IsModel M :=
  fun r hr ↦ hM r (hPQ hr)

/-- The Gelfond–Lifschitz reduct `P.reduct M` of `P` relative to `M`, keeping `r.reduct` for
every rule `r ∈ P` whose negative body is disjoint from `M`. -/
def reduct (P : Program α) (M : Set α) : Program α :=
  ⟨{ r' | ∃ r ∈ P.rules, Disjoint (r.negBody : Set α) M ∧ r' = r.reduct }⟩

theorem reduct_def (P : Program α) (M : Set α) :
    P.reduct M =
      ⟨{ r' | ∃ r ∈ P.rules, Disjoint (r.negBody : Set α) M ∧ r' = r.reduct }⟩ := rfl

@[simp, grind =]
theorem mem_reduct_iff {P : Program α} {M : Set α} {r' : Rule α} :
    r' ∈ (P.reduct M).rules ↔ ∃ r ∈ P.rules, Disjoint (r.negBody : Set α) M ∧ r' = r.reduct :=
  Iff.rfl

/-- Every atom occurring in `P.reduct M` already occurs in `P`. -/
theorem atoms_reduct_subset (P : Program α) (M : Set α) : (P.reduct M).atoms ⊆ P.atoms := by
  intro a ha
  rw [mem_atoms_iff] at ha
  obtain ⟨r', ⟨r, hr, _, rfl⟩, ha'⟩ := ha
  exact mem_atoms_iff.mpr ⟨r, hr, r.atoms_reduct_subset ha'⟩

/-- A logic program is positive if every rule in it is positive. -/
def IsPositive (P : Program α) : Prop :=
  ∀ r ∈ P.rules, r.IsPositive

theorem isPositive_def (P : Program α) : P.IsPositive ↔ ∀ r ∈ P.rules, r.IsPositive := Iff.rfl

@[simp, grind =]
theorem isPositive_iff {P : Program α} : P.IsPositive ↔ ∀ r ∈ P.rules, r.IsPositive := Iff.rfl

/-- Every rule in a Gelfond–Lifschitz reduct `P.reduct M` is positive. -/
theorem isPositive_reduct (P : Program α) (M : Set α) : (P.reduct M).IsPositive := by
  rintro r' ⟨r, _, _, rfl⟩
  exact r.isPositive_reduct

/-- The Gelfond–Lifschitz reduct of a positive program equals the program itself. -/
theorem reduct_eq_self_of_isPositive {P : Program α} (hP : P.IsPositive) (M : Set α) :
    P.reduct M = P := by
  ext r'
  rw [mem_reduct_iff]
  constructor
  · rintro ⟨r, hr, _, rfl⟩
    rwa [Rule.reduct_eq_self_of_isPositive (hP r hr)]
  · intro hr'
    have hneg : r'.negBody = ∅ := Rule.isPositive_iff.mp (hP r' hr')
    exact ⟨r', hr', by simp [hneg], (Rule.reduct_eq_self_of_isPositive (hP r' hr')).symm⟩

/-- Taking the reduct of a reduct is a no-op. -/
@[simp]
theorem reduct_reduct (P : Program α) (M N : Set α) :
    (P.reduct M).reduct N = P.reduct M :=
  reduct_eq_self_of_isPositive (isPositive_reduct P M) N

/-- An interpretation `M` models `P.reduct M` if and only if `M` models `P`. -/
theorem isModel_reduct_iff (P : Program α) (M : Set α) :
    (P.reduct M).IsModel M ↔ P.IsModel M := by
  classical
  constructor
  · intro hred r hr
    by_cases hdisj : Disjoint (r.negBody : Set α) M
    · have hr' : r.reduct ∈ (P.reduct M).rules := ⟨r, hr, hdisj, rfl⟩
      exact (Rule.satisfies_iff_reduct_of_disjoint hdisj).mpr (hred r.reduct hr')
    · exact Rule.satisfies_of_not_disjoint hdisj
  · intro hM r' hr'
    obtain ⟨r, hr, hdisj, rfl⟩ := hr'
    exact (Rule.satisfies_iff_reduct_of_disjoint hdisj).mp (hM r hr)

/-- Any model `M'` of `P` that is a subset of `M` also models the reduct `P.reduct M`. -/
theorem isModel_reduct_of_subset {P : Program α} {M M' : Set α}
    (hsub : M' ⊆ M) (hM' : P.IsModel M') : (P.reduct M).IsModel M' := by
  rintro r' ⟨r, hr, hdisj, rfl⟩
  exact (Rule.satisfies_iff_reduct_of_disjoint_of_subset hdisj hsub).mp (hM' r hr)

/-- Extracting rule satisfaction from a program model via `r ∈ P`. -/
theorem IsModel.satisfies {P : Program α} {M : Set α} (hM : P.IsModel M)
    {r : Rule α} (hr : r ∈ P) : r.Satisfies M :=
  hM r hr

/-- An interpretation `M : Set α` is an answer set (stable model) of `P` if `M` is a model of
`P` and no proper subset `M' ⊂ M` models the reduct `P.reduct M`. -/
def IsAnswerSet (P : Program α) (M : Set α) : Prop :=
  P.IsModel M ∧ ∀ M' : Set α, M' ⊂ M → ¬ (P.reduct M).IsModel M'

theorem isAnswerSet_def (P : Program α) (M : Set α) :
    P.IsAnswerSet M ↔ P.IsModel M ∧ ∀ M' : Set α, M' ⊂ M → ¬ (P.reduct M).IsModel M' :=
  Iff.rfl

@[simp, grind =]
theorem isAnswerSet_iff {P : Program α} {M : Set α} :
    P.IsAnswerSet M ↔ P.IsModel M ∧ ∀ M' : Set α, M' ⊂ M → ¬ (P.reduct M).IsModel M' :=
  Iff.rfl

/-- An interpretation `M` is an answer set of `P` if and only if `M` is a subset-minimal model
of the reduct `P.reduct M`. -/
theorem isAnswerSet_iff_minimal_reduct {P : Program α} {M : Set α} :
    P.IsAnswerSet M ↔
      (P.reduct M).IsModel M ∧ ∀ M' : Set α, M' ⊂ M → ¬ (P.reduct M).IsModel M' := by
  rw [isAnswerSet_iff, isModel_reduct_iff]

/-- An answer set of a positive program is a subset-minimal classical model of the program. -/
theorem isAnswerSet_iff_of_isPositive {P : Program α} {M : Set α} (hP : P.IsPositive) :
    P.IsAnswerSet M ↔ P.IsModel M ∧ ∀ M' : Set α, M' ⊂ M → ¬ P.IsModel M' := by
  simp [isAnswerSet_iff, reduct_eq_self_of_isPositive hP]

/-- Every answer set of `P` is a classical model of `P`. -/
theorem IsAnswerSet.isModel {P : Program α} {M : Set α} (h : P.IsAnswerSet M) : P.IsModel M :=
  h.1

/-- Every answer set of `P` is a minimal model of `P`: no proper subset models `P`. -/
theorem IsAnswerSet.not_isModel_of_ssubset {P : Program α} {M M' : Set α}
    (h : P.IsAnswerSet M) (hsub : M' ⊂ M) : ¬ P.IsModel M' :=
  fun hM' ↦ h.2 M' hsub (isModel_reduct_of_subset hsub.subset hM')

/-- Answer sets form an antichain under inclusion: nested answer sets must be equal. -/
theorem IsAnswerSet.eq_of_subset {P : Program α} {M₁ M₂ : Set α}
    (h₁ : P.IsAnswerSet M₁) (h₂ : P.IsAnswerSet M₂) (hsub : M₁ ⊆ M₂) : M₁ = M₂ := by
  by_contra hne
  exact h₂.not_isModel_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) h₁.isModel

/-- The set of all answer sets of a logic program `P`. -/
def answerSets (P : Program α) : Set (Set α) :=
  {M | P.IsAnswerSet M}

theorem answerSets_def (P : Program α) : P.answerSets = {M | P.IsAnswerSet M} := rfl

@[simp, grind =]
theorem mem_answerSets_iff {P : Program α} {M : Set α} :
    M ∈ P.answerSets ↔ P.IsAnswerSet M :=
  Iff.rfl

/-- A logic program is normal if every rule in it has at most one head atom. -/
def IsNormal (P : Program α) : Prop :=
  ∀ r ∈ P.rules, r.IsNormal

theorem isNormal_def (P : Program α) : P.IsNormal ↔ ∀ r ∈ P.rules, r.IsNormal := Iff.rfl

@[simp, grind =]
theorem isNormal_iff {P : Program α} : P.IsNormal ↔ ∀ r ∈ P.rules, r.IsNormal := Iff.rfl

/-- Taking the Gelfond–Lifschitz reduct preserves normality of a program. -/
theorem IsNormal.reduct {P : Program α} (hP : P.IsNormal) (M : Set α) :
    (P.reduct M).IsNormal := by
  rintro r' ⟨r, hr, _, rfl⟩
  exact Rule.isNormal_reduct_iff.mpr (hP r hr)

/-- A logic program is properly disjunctive if at least one rule in it has at least two head
atoms. -/
def IsDisjunctive (P : Program α) : Prop :=
  ∃ r ∈ P.rules, r.IsDisjunctive

theorem isDisjunctive_def (P : Program α) :
    P.IsDisjunctive ↔ ∃ r ∈ P.rules, r.IsDisjunctive := Iff.rfl

@[simp, grind =]
theorem isDisjunctive_iff {P : Program α} :
    P.IsDisjunctive ↔ ∃ r ∈ P.rules, r.IsDisjunctive := Iff.rfl

/-- A logic program is properly disjunctive if and only if it is not normal. -/
theorem isDisjunctive_iff_not_isNormal {P : Program α} : P.IsDisjunctive ↔ ¬ P.IsNormal := by
  simp only [isDisjunctive_iff, isNormal_iff, not_forall, exists_prop,
    Rule.isDisjunctive_iff_not_isNormal]

/-- Directed edge `(a, b)` in the positive dependency graph of `P`: some rule `r ∈ P` has
`a ∈ r.head` and `b ∈ r.posBody`. -/
def PosDepEdge (P : Program α) (a b : α) : Prop :=
  ∃ r ∈ P.rules, a ∈ r.head ∧ b ∈ r.posBody

theorem posDepEdge_def (P : Program α) (a b : α) :
    P.PosDepEdge a b ↔ ∃ r ∈ P.rules, a ∈ r.head ∧ b ∈ r.posBody := Iff.rfl

@[simp, grind =]
theorem posDepEdge_iff {P : Program α} {a b : α} :
    P.PosDepEdge a b ↔ ∃ r ∈ P.rules, a ∈ r.head ∧ b ∈ r.posBody := Iff.rfl

/-- Any positive dependency edge in `P.reduct M` is also a positive dependency edge in `P`. -/
theorem posDepEdge_of_reduct {P : Program α} {M : Set α} {a b : α}
    (h : (P.reduct M).PosDepEdge a b) : P.PosDepEdge a b := by
  obtain ⟨r', ⟨r, hr, _, rfl⟩, ha, hb⟩ := h
  exact ⟨r, hr, ha, hb⟩

/-- Every positive dependency path in `P.reduct M` lifts to `P`. -/
theorem transGen_posDepEdge_of_reduct {P : Program α} {M : Set α} {a b : α}
    (h : Relation.TransGen (P.reduct M).PosDepEdge a b) :
    Relation.TransGen P.PosDepEdge a b :=
  Relation.TransGen.mono (fun _ _ ↦ posDepEdge_of_reduct) _ _ h

/-- For a positive program, the positive dependency relation of `P.reduct M` coincides with
that of `P`. -/
theorem posDepEdge_reduct_iff_of_isPositive {P : Program α} (hP : P.IsPositive)
    (M : Set α) {a b : α} :
    (P.reduct M).PosDepEdge a b ↔ P.PosDepEdge a b := by
  rw [reduct_eq_self_of_isPositive hP M]

/-- A logic program `P` is head-cycle-free if no rule in `P` contains two distinct head atoms
belonging to the same strongly connected component of the positive dependency graph. -/
def IsHeadCycleFree (P : Program α) : Prop :=
  ∀ r ∈ P.rules, ∀ a ∈ r.head, ∀ b ∈ r.head, a ≠ b →
    ¬ (Relation.TransGen P.PosDepEdge a b ∧ Relation.TransGen P.PosDepEdge b a)

theorem isHeadCycleFree_def (P : Program α) :
    P.IsHeadCycleFree ↔
      ∀ r ∈ P.rules, ∀ a ∈ r.head, ∀ b ∈ r.head, a ≠ b →
        ¬ (Relation.TransGen P.PosDepEdge a b ∧ Relation.TransGen P.PosDepEdge b a) :=
  Iff.rfl

@[simp, grind =]
theorem isHeadCycleFree_iff {P : Program α} :
    P.IsHeadCycleFree ↔
      ∀ r ∈ P.rules, ∀ a ∈ r.head, ∀ b ∈ r.head, a ≠ b →
        ¬ (Relation.TransGen P.PosDepEdge a b ∧ Relation.TransGen P.PosDepEdge b a) :=
  Iff.rfl

/-- Every normal logic program is head-cycle-free. -/
theorem IsNormal.isHeadCycleFree {P : Program α} (hP : P.IsNormal) : P.IsHeadCycleFree := by
  intro r hr a ha b hb hne
  exact absurd ((hP r hr).eq_of_mem_head ha hb) hne

/-- Taking the Gelfond–Lifschitz reduct preserves head-cycle-freeness. -/
theorem IsHeadCycleFree.reduct {P : Program α} (hP : P.IsHeadCycleFree) (M : Set α) :
    (P.reduct M).IsHeadCycleFree := by
  rintro r' ⟨r, hr, _, rfl⟩ a ha b hb hne ⟨hab, hba⟩
  exact hP r hr a ha b hb hne
    ⟨transGen_posDepEdge_of_reduct hab, transGen_posDepEdge_of_reduct hba⟩

/-- Sanity check on the empty program: `∅` is its unique answer set. -/
theorem isAnswerSet_empty_iff {M : Set α} :
    (⟨∅⟩ : Program α).IsAnswerSet M ↔ M = ∅ := by
  constructor
  · rintro ⟨_, hmin⟩
    by_contra hne
    have hsub : (∅ : Set α) ⊂ M := ssubset_iff_subset_ne.mpr ⟨Set.empty_subset M, Ne.symm hne⟩
    exact hmin ∅ hsub (by simp)
  · rintro rfl
    refine ⟨by simp, fun M' hsub _ ↦ ?_⟩
    exact hsub.ne (Set.subset_empty_iff.mp hsub.subset)

/-- The empty program has `{∅}` as its set of answer sets. -/
theorem answerSets_empty : (⟨∅⟩ : Program α).answerSets = {∅} := by
  ext M
  simp only [mem_answerSets_iff, isAnswerSet_empty_iff, Set.mem_singleton_iff]

/-- Negative benchmark check: the self-negating unit rule `() ← not ()` has no answer sets. -/
theorem not_isAnswerSet_selfNeg (M : Set Unit) :
    ¬ ({rules := {⟨{()}, ∅, {()}⟩}} : Program Unit).IsAnswerSet M := by
  rintro ⟨hM, hmin⟩
  have hsat := hM ⟨{()}, ∅, {()}⟩ (Set.mem_singleton _)
  have hunit : () ∈ M := by
    rw [Rule.satisfies_iff_forall] at hsat
    by_contra hnot
    obtain ⟨a, _, haM⟩ := hsat (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (fun c hc ↦ by cases c; exact hnot)
    exact hnot haM
  have hne : (∅ : Set Unit) ⊂ M := by
    refine ssubset_iff_subset_ne.mpr ⟨Set.empty_subset M, ?_⟩
    intro heq
    have : () ∈ (∅ : Set Unit) := heq ▸ hunit
    exact this
  refine hmin ∅ hne ?_
  rintro r' ⟨r, hr, hdisj, _⟩
  rw [Set.mem_singleton_iff] at hr
  subst hr
  exact absurd hunit (Set.disjoint_left.mp hdisj (Finset.mem_singleton_self ()))

/-- Positive benchmark check: the symmetric choice program `{true ← not false, false ← not true}`
is normal and has `{true}` as an answer set. -/
theorem isAnswerSet_boolChoice :
    ({rules := {⟨{true}, ∅, {false}⟩, ⟨{false}, ∅, {true}⟩}} : Program Bool).IsAnswerSet
      {true} := by
  constructor
  · intro r hr
    rcases hr with rfl | rfl <;> rw [Rule.satisfies_iff_forall]
    · intro _ _
      exact ⟨true, Finset.mem_singleton_self true, Set.mem_singleton true⟩
    · intro _ hneg
      exact absurd (Set.mem_singleton true) (hneg true (Finset.mem_singleton_self true))
  · intro M' hsub hmod
    have hss : M' = ∅ := by
      ext b
      constructor
      · intro hb
        have hbM : b ∈ ({true} : Set Bool) := hsub.subset hb
        rw [Set.mem_singleton_iff] at hbM
        subst hbM
        have hM'ne : M' ≠ {true} := hsub.ne
        exfalso
        apply hM'ne
        ext x
        constructor
        · intro hx
          exact hsub.subset hx
        · intro hx
          rw [Set.mem_singleton_iff] at hx
          rwa [hx]
      · intro hb
        exact False.elim hb
    subst hss
    have hsat := hmod ⟨{true}, ∅, ∅⟩ ⟨⟨{true}, ∅, {false}⟩, Or.inl rfl,
      by rw [Finset.coe_singleton, Set.disjoint_singleton]; exact Bool.false_ne_true, rfl⟩
    rw [Rule.satisfies_iff_forall] at hsat
    obtain ⟨a, _, ha⟩ := hsat (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (fun _ h ↦ absurd h (Finset.notMem_empty _))
    exact ha

end Program

end AnswerSet
