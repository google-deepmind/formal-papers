module

public import PaperLib.Logic.AnswerSet.Defs
public import Mathlib.Order.Antichain
public import Mathlib.Order.Minimal

/-!
# Structural Properties of Answer Sets and Head-Cycle Freeness

This module proves the core semantic theorems for propositional disjunctive logic programs under
the Gelfond–Lifschitz answer-set semantics, together with concrete finite-atom separation
witnesses.

## Main declarations

- `AnswerSet.Program.IsModel.reduct_self`: every classical model of a program models its own
  Gelfond–Lifschitz reduct.
- `AnswerSet.Program.reduct_rules_antitone`: antimonotonicity of Gelfond–Lifschitz reduct rule
  sets with respect to interpretation inclusion.
- `AnswerSet.Program.IsAnswerSet.subset_atoms`: automatic atom-containment — every answer set of
  `P` is contained in `P.atoms`.
- `AnswerSet.Program.isAnswerSet_iff_minimal`,
  `AnswerSet.Program.isAnswerSet_iff_minimal_model_reduct`,
  `AnswerSet.Program.isAnswerSet_iff_forall_subset_reduct`: order-theoretic minimal-model
  characterizations of answer sets via `Minimal`.
- `AnswerSet.Program.isAntichain_answerSets`: the Gelfond–Lifschitz antichain property
  (`IsAntichain (· ⊆ ·) P.answerSets`).
- `AnswerSet.Program.isAnswerSet_iff_minimal_of_isPositive`,
  `AnswerSet.Program.answerSets_eq_minimal_of_isPositive`: answer sets of positive programs
  coincide with subset-minimal classical models.
- `AnswerSet.Program.posDepEdge_eq_empty_of_forall_posBody_eq_empty`,
  `AnswerSet.Program.not_transGen_posDepEdge_of_forall_posBody_eq_empty`,
  `AnswerSet.Program.IsHeadCycleFree.of_forall_posBody_eq_empty`,
  `AnswerSet.Program.isHeadCycleFree_of_forall_isFact`: emptiness of the positive dependency graph
  and head-cycle freeness for programs with empty positive bodies or fact-only programs.
- `AnswerSet.answerSets_selfNeg_nat`, `AnswerSet.answerSets_choicePair_nat`,
  `AnswerSet.isHeadCycleFree_disjAcyclic_nat`, `AnswerSet.isDisjunctive_disjAcyclic_nat`,
  `AnswerSet.not_isNormal_disjAcyclic_nat`, `AnswerSet.exists_posBody_ne_empty_disjAcyclic_nat`,
  `AnswerSet.not_isHeadCycleFree_disjCycle_nat`: concrete separation witnesses on `ℕ`.

## References

* Mohimenul Kabir, Kuldeep S Meel, *A Simple and Effective ASP-Based Tool for Enumerating
  Minimal Hitting Sets*, arXiv:2507.09194 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace AnswerSet

namespace Program

variable {α : Type*}

/-- Every classical model `M` of a program `P` models its own Gelfond–Lifschitz reduct
`P.reduct M`. -/
theorem IsModel.reduct_self {P : Program α} {M : Set α} (hM : P.IsModel M) :
    (P.reduct M).IsModel M :=
  (isModel_reduct_iff P M).mpr hM

/-- The rule set of the Gelfond–Lifschitz reduct `P.reduct M` is antitone in `M`: enlarging `M`
can only remove rules from the reduct. -/
theorem reduct_rules_antitone (P : Program α) {M₁ M₂ : Set α} (hsub : M₁ ⊆ M₂) :
    (P.reduct M₂).rules ⊆ (P.reduct M₁).rules := by
  intro r' hr'
  rw [mem_reduct_iff] at hr' ⊢
  obtain ⟨r, hr, hdisj, rfl⟩ := hr'
  exact ⟨r, hr, hdisj.mono_right hsub, rfl⟩

/-- If `M` is a classical model of `P`, then restricting `M` to the atoms occurring in `P` yields
a model of the Gelfond–Lifschitz reduct `P.reduct M`. -/
theorem IsModel.reduct_inter_atoms {P : Program α} {M : Set α} (hM : P.IsModel M) :
    (P.reduct M).IsModel (M ∩ P.atoms) := by
  rw [isModel_iff]
  intro r' hr'
  rw [mem_reduct_iff] at hr'
  obtain ⟨r, hr, hdisj, rfl⟩ := hr'
  rw [Rule.satisfies_reduct_iff]
  intro hpos
  have hsat : r.Satisfies M := isModel_iff.mp hM r hr
  have hposM : ∀ b ∈ r.posBody, b ∈ M := fun b hb ↦ (hpos b hb).1
  have hnegM : ∀ c ∈ r.negBody, c ∉ M := fun c hc ↦ Set.disjoint_left.mp hdisj hc
  obtain ⟨a, ha, haM⟩ := Rule.satisfies_iff_forall.mp hsat hposM hnegM
  exact ⟨a, ha, haM, atoms_subset_of_mem hr (r.head_subset_atoms ha)⟩

/-- Automatic atom-containment: every answer set of `P` consists solely of atoms occurring in
`P`. -/
theorem IsAnswerSet.subset_atoms {P : Program α} {M : Set α} (hM : P.IsAnswerSet M) :
    M ⊆ P.atoms := by
  obtain ⟨hmod, hmin⟩ := isAnswerSet_iff.mp hM
  by_contra hnot
  have hne : M ∩ P.atoms ≠ M := fun heq ↦ hnot (heq ▸ Set.inter_subset_right)
  have hss : M ∩ P.atoms ⊂ M := ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, hne⟩
  exact hmin (M ∩ P.atoms) hss hmod.reduct_inter_atoms

/-- Every member of `P.answerSets` is contained in `P.atoms`. -/
theorem subset_atoms_of_mem_answerSets {P : Program α} {M : Set α} (hM : M ∈ P.answerSets) :
    M ⊆ P.atoms :=
  (mem_answerSets_iff.mp hM).subset_atoms

/-- Minimal-model characterization of answer sets: `M` is an answer set of `P` if and only if `M`
is a classical model of `P` and an inclusion-minimal model of `P.reduct M`. -/
theorem isAnswerSet_iff_minimal {P : Program α} {M : Set α} :
    P.IsAnswerSet M ↔ P.IsModel M ∧ Minimal (P.reduct M).IsModel M := by
  rw [isAnswerSet_iff, Set.minimal_iff_forall_ssubset, isModel_reduct_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1, fun _ hsub ↦ h2 _ hsub⟩,
    fun ⟨h1, _, h2⟩ ↦ ⟨h1, fun _ hsub ↦ h2 hsub⟩⟩

/-- An interpretation `M` is an answer set of `P` if and only if `M` is an inclusion-minimal
model of `P.reduct M`. -/
theorem isAnswerSet_iff_minimal_model_reduct {P : Program α} {M : Set α} :
    P.IsAnswerSet M ↔ Minimal (P.reduct M).IsModel M := by
  rw [isAnswerSet_iff_minimal, and_iff_right_of_imp fun h ↦ (isModel_reduct_iff P M).mp h.prop]

/-- Subset-inclusion formulation of answer-set minimality: `M` is an answer set of `P` if and only
if `M` models `P` and every sub-interpretation `M' ⊆ M` modeling `P.reduct M` equals `M`. -/
theorem isAnswerSet_iff_forall_subset_reduct {P : Program α} {M : Set α} :
    P.IsAnswerSet M ↔
      P.IsModel M ∧ ∀ M' : Set α, M' ⊆ M → (P.reduct M).IsModel M' → M' = M := by
  rw [isAnswerSet_iff_minimal, minimal_subset_iff, isModel_reduct_iff]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, fun M' hsub hmod ↦ (h2 hmod hsub).symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, h1, fun M' hmod hsub ↦ (h2 M' hsub hmod).symm⟩⟩

/-- Gelfond–Lifschitz antichain property: the collection of answer sets of `P` forms an antichain
under subset inclusion. -/
theorem isAntichain_answerSets (P : Program α) : IsAntichain (· ⊆ ·) P.answerSets := by
  intro M₁ hM₁ M₂ hM₂ hne hsub
  exact hne ((mem_answerSets_iff.mp hM₁).eq_of_subset (mem_answerSets_iff.mp hM₂) hsub)

/-- Positive program characterization: for a positive program `P`, the answer sets of `P` are
precisely its inclusion-minimal classical models. -/
theorem isAnswerSet_iff_minimal_of_isPositive {P : Program α} (hP : P.IsPositive)
    {M : Set α} : P.IsAnswerSet M ↔ Minimal P.IsModel M := by
  rw [isAnswerSet_iff_minimal, reduct_eq_self_of_isPositive hP, and_iff_right_of_imp Minimal.prop]

/-- For a positive program `P`, `P.answerSets` equals the set of inclusion-minimal classical
models of `P`. -/
theorem answerSets_eq_minimal_of_isPositive {P : Program α} (hP : P.IsPositive) :
    P.answerSets = {M | Minimal P.IsModel M} := by
  ext M
  rw [mem_answerSets_iff, Set.mem_ofPred_eq, isAnswerSet_iff_minimal_of_isPositive hP]

/-- If every rule in `P` has an empty positive body, then the positive dependency relation of `P`
is empty. -/
theorem posDepEdge_eq_empty_of_forall_posBody_eq_empty {P : Program α}
    (hpos : ∀ r ∈ P.rules, r.posBody = ∅) :
    P.PosDepEdge = fun _ _ ↦ False := by
  funext a b
  apply propext
  constructor
  · intro h
    rw [posDepEdge_iff] at h
    obtain ⟨r, hr, _, hb⟩ := h
    rw [hpos r hr] at hb
    exact Finset.notMem_empty b hb
  · exact False.elim

/-- If every rule in `P` has an empty positive body, then the transitive closure of the positive
dependency relation of `P` is empty. -/
theorem not_transGen_posDepEdge_of_forall_posBody_eq_empty {P : Program α}
    (hpos : ∀ r ∈ P.rules, r.posBody = ∅) (a b : α) :
    ¬ Relation.TransGen P.PosDepEdge a b := by
  intro h
  rw [posDepEdge_eq_empty_of_forall_posBody_eq_empty hpos] at h
  cases h with
  | single hf => exact hf
  | tail _ hf => exact hf

/-- Every program whose rules all have empty positive bodies is head-cycle-free. -/
theorem IsHeadCycleFree.of_forall_posBody_eq_empty {P : Program α}
    (hpos : ∀ r ∈ P.rules, r.posBody = ∅) : P.IsHeadCycleFree := by
  rw [isHeadCycleFree_iff]
  intro r _ a _ b _ _ ⟨hab, _⟩
  exact not_transGen_posDepEdge_of_forall_posBody_eq_empty hpos a b hab

/-- Every program consisting solely of facts is head-cycle-free. -/
theorem isHeadCycleFree_of_forall_isFact {P : Program α}
    (hfact : ∀ r ∈ P.rules, r.IsFact) : P.IsHeadCycleFree :=
  IsHeadCycleFree.of_forall_posBody_eq_empty fun r hr ↦ (Rule.isFact_iff.mp (hfact r hr)).1

end Program

/-- Self-negation witness on `ℕ`: the single-rule program `{0 ← not 0}` has no answer sets. -/
theorem answerSets_selfNeg_nat :
    ({rules := {⟨{0}, ∅, {0}⟩}} : Program ℕ).answerSets = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro M hM
  rw [Program.mem_answerSets_iff, Program.isAnswerSet_iff] at hM
  obtain ⟨hmod, hmin⟩ := hM
  have hsat : ({head := {0}, posBody := ∅, negBody := {0}} : Rule ℕ).Satisfies M :=
    Program.isModel_iff.mp hmod ⟨{0}, ∅, {0}⟩ (Set.mem_singleton _)
  have h0 : (0 : ℕ) ∈ M := by
    by_contra hnot
    obtain ⟨a, ha, haM⟩ := (Rule.satisfies_iff_forall.mp hsat)
      (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (fun c hc ↦ by
        rw [Finset.mem_singleton] at hc
        rwa [hc])
    rw [Finset.mem_singleton] at ha
    exact hnot (ha ▸ haM)
  have hne : (∅ : Set ℕ) ⊂ M := by
    refine ssubset_iff_subset_ne.mpr ⟨Set.empty_subset M, ?_⟩
    intro heq
    have hmem : (0 : ℕ) ∈ (∅ : Set ℕ) := heq ▸ h0
    exact hmem
  refine hmin ∅ hne ?_
  rw [Program.isModel_iff]
  intro r' hr'
  rw [Program.mem_reduct_iff] at hr'
  obtain ⟨r, hr, hdisj, _⟩ := hr'
  rw [Set.mem_singleton_iff] at hr
  subst hr
  exact absurd h0 (Set.disjoint_left.mp hdisj (Finset.mem_singleton_self 0))

/-- Choice-pair witness on `ℕ`: the program `{0 ← not 1, 1 ← not 0}` has exact answer-set
family `{{0}, {1}}`. -/
theorem answerSets_choicePair_nat :
    ({rules := {⟨{0}, ∅, {1}⟩, ⟨{1}, ∅, {0}⟩}} : Program ℕ).answerSets = {{0}, {1}} := by
  let P : Program ℕ := {rules := {⟨{0}, ∅, {1}⟩, ⟨{1}, ∅, {0}⟩}}
  have h0_as : P.IsAnswerSet {0} := by
    rw [Program.isAnswerSet_iff]
    constructor
    · rw [Program.isModel_iff]
      intro r hr
      rcases hr with rfl | rfl <;> rw [Rule.satisfies_iff_forall]
      · intro _ _
        exact ⟨0, Finset.mem_singleton_self 0, Set.mem_singleton 0⟩
      · intro _ hneg
        exact absurd (Set.mem_singleton 0) (hneg 0 (Finset.mem_singleton_self 0))
    · intro M' hsub hmod
      have hM' : M' = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro x hx
        have hx0 : x ∈ ({0} : Set ℕ) := hsub.subset hx
        rw [Set.mem_singleton_iff] at hx0
        subst hx0
        apply hsub.ne
        exact Set.Subset.antisymm hsub.subset (Set.singleton_subset_iff.mpr hx)
      subst hM'
      have hdisj : Disjoint (({1} : Finset ℕ) : Set ℕ) ({0} : Set ℕ) := by
        rw [Finset.coe_singleton, Set.disjoint_singleton]
        exact Nat.one_ne_zero
      have hr' : (⟨{0}, ∅, {1}⟩ : Rule ℕ).reduct ∈ (P.reduct {0}).rules :=
        Program.mem_reduct_iff.mpr ⟨⟨{0}, ∅, {1}⟩, Or.inl rfl, hdisj, rfl⟩
      have hsat := Program.isModel_iff.mp hmod _ hr'
      rw [Rule.satisfies_reduct_iff] at hsat
      obtain ⟨_, _, ha⟩ := hsat (fun _ h ↦ absurd h (Finset.notMem_empty _))
      exact ha
  have h1_as : P.IsAnswerSet {1} := by
    rw [Program.isAnswerSet_iff]
    constructor
    · rw [Program.isModel_iff]
      intro r hr
      rcases hr with rfl | rfl <;> rw [Rule.satisfies_iff_forall]
      · intro _ hneg
        exact absurd (Set.mem_singleton 1) (hneg 1 (Finset.mem_singleton_self 1))
      · intro _ _
        exact ⟨1, Finset.mem_singleton_self 1, Set.mem_singleton 1⟩
    · intro M' hsub hmod
      have hM' : M' = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro x hx
        have hx1 : x ∈ ({1} : Set ℕ) := hsub.subset hx
        rw [Set.mem_singleton_iff] at hx1
        subst hx1
        apply hsub.ne
        exact Set.Subset.antisymm hsub.subset (Set.singleton_subset_iff.mpr hx)
      subst hM'
      have hdisj : Disjoint (({0} : Finset ℕ) : Set ℕ) ({1} : Set ℕ) := by
        rw [Finset.coe_singleton, Set.disjoint_singleton]
        exact Nat.zero_ne_one
      have hr' : (⟨{1}, ∅, {0}⟩ : Rule ℕ).reduct ∈ (P.reduct {1}).rules :=
        Program.mem_reduct_iff.mpr ⟨⟨{1}, ∅, {0}⟩, Or.inr rfl, hdisj, rfl⟩
      have hsat := Program.isModel_iff.mp hmod _ hr'
      rw [Rule.satisfies_reduct_iff] at hsat
      obtain ⟨_, _, ha⟩ := hsat (fun _ h ↦ absurd h (Finset.notMem_empty _))
      exact ha
  ext M
  rw [Program.mem_answerSets_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hM
    have hmod : P.IsModel M := (Program.isAnswerSet_iff.mp hM).1
    have h01 : (0 : ℕ) ∈ M ∨ (1 : ℕ) ∈ M := by
      by_cases h1 : (1 : ℕ) ∈ M
      · exact Or.inr h1
      · refine Or.inl ?_
        have hsat : ({head := {0}, posBody := ∅, negBody := {1}} : Rule ℕ).Satisfies M :=
          Program.isModel_iff.mp hmod ⟨{0}, ∅, {1}⟩ (Or.inl rfl)
        obtain ⟨a, ha, haM⟩ := (Rule.satisfies_iff_forall.mp hsat)
          (fun _ h ↦ absurd h (Finset.notMem_empty _))
          (fun c hc ↦ by
            rw [Finset.mem_singleton] at hc
            rwa [hc])
        rw [Finset.mem_singleton] at ha
        exact ha ▸ haM
    rcases h01 with h0 | h1
    · exact Or.inl (h0_as.eq_of_subset hM (Set.singleton_subset_iff.mpr h0)).symm
    · exact Or.inr (h1_as.eq_of_subset hM (Set.singleton_subset_iff.mpr h1)).symm
  · rintro (rfl | rfl)
    · exact h0_as
    · exact h1_as

/-- Disjunctive acyclic separation witness on `ℕ`: the program `{0 ∨ 1 ← ⊤, 0 ← 1}` is
head-cycle-free despite containing a disjunctive head and a nonempty positive body. -/
theorem isHeadCycleFree_disjAcyclic_nat :
    ({rules := {⟨{0, 1}, ∅, ∅⟩, ⟨{0}, {1}, ∅⟩}} : Program ℕ).IsHeadCycleFree := by
  let P : Program ℕ := {rules := {⟨{0, 1}, ∅, ∅⟩, ⟨{0}, {1}, ∅⟩}}
  have hedge : ∀ {x y : ℕ}, P.PosDepEdge x y → x = 0 ∧ y = 1 := by
    intro x y h
    rw [Program.posDepEdge_iff] at h
    obtain ⟨r, hr, hx, hy⟩ := h
    rcases hr with rfl | rfl
    · exact absurd hy (Finset.notMem_empty y)
    · rw [Finset.mem_singleton] at hx hy
      exact ⟨hx, hy⟩
  have htrans : ∀ {x y : ℕ}, Relation.TransGen P.PosDepEdge x y → x = 0 ∧ y = 1 := by
    intro x y h
    induction h with
    | single hxy => exact hedge hxy
    | tail _ hzy ih =>
      exact absurd (ih.2.symm.trans (hedge hzy).1) Nat.one_ne_zero
  rw [Program.isHeadCycleFree_iff]
  intro r _ a _ b _ _ ⟨hab, hba⟩
  exact Nat.one_ne_zero ((htrans hab).2.symm.trans (htrans hba).1)

/-- The acyclic witness `{0 ∨ 1 ← ⊤, 0 ← 1}` on `ℕ` is properly disjunctive. -/
theorem isDisjunctive_disjAcyclic_nat :
    ({rules := {⟨{0, 1}, ∅, ∅⟩, ⟨{0}, {1}, ∅⟩}} : Program ℕ).IsDisjunctive := by
  rw [Program.isDisjunctive_iff]
  refine ⟨⟨{0, 1}, ∅, ∅⟩, Or.inl rfl, ?_⟩
  rw [Rule.isDisjunctive_iff]
  exact (Finset.card_pair Nat.zero_ne_one).ge

/-- The acyclic witness `{0 ∨ 1 ← ⊤, 0 ← 1}` on `ℕ` is not normal. -/
theorem not_isNormal_disjAcyclic_nat :
    ¬ ({rules := {⟨{0, 1}, ∅, ∅⟩, ⟨{0}, {1}, ∅⟩}} : Program ℕ).IsNormal :=
  Program.isDisjunctive_iff_not_isNormal.mp isDisjunctive_disjAcyclic_nat

/-- The acyclic witness `{0 ∨ 1 ← ⊤, 0 ← 1}` on `ℕ` has a rule with nonempty positive body. -/
theorem exists_posBody_ne_empty_disjAcyclic_nat :
    ∃ r ∈ ({rules := {⟨{0, 1}, ∅, ∅⟩, ⟨{0}, {1}, ∅⟩}} : Program ℕ).rules, r.posBody ≠ ∅ := by
  refine ⟨⟨{0}, {1}, ∅⟩, Or.inr rfl, ?_⟩
  exact (Finset.singleton_nonempty 1).ne_empty

/-- Disjunctive cyclic counterwitness on `ℕ`: extending `{0 ∨ 1 ← ⊤, 0 ← 1}` with `1 ← 0`
creates a positive dependency cycle `0 →⁺ 1 →⁺ 0` between distinct head atoms of `0 ∨ 1 ← ⊤`,
so the program is not head-cycle-free. -/
theorem not_isHeadCycleFree_disjCycle_nat :
    ¬ ({rules := {⟨{0, 1}, ∅, ∅⟩, ⟨{0}, {1}, ∅⟩, ⟨{1}, {0}, ∅⟩}} : Program ℕ).IsHeadCycleFree := by
  let P : Program ℕ := {rules := {⟨{0, 1}, ∅, ∅⟩, ⟨{0}, {1}, ∅⟩, ⟨{1}, {0}, ∅⟩}}
  intro hcf
  rw [Program.isHeadCycleFree_iff] at hcf
  have h01 : P.PosDepEdge 0 1 := Program.posDepEdge_iff.mpr
    ⟨⟨{0}, {1}, ∅⟩, Or.inr (Or.inl rfl), Finset.mem_singleton_self 0, Finset.mem_singleton_self 1⟩
  have h10 : P.PosDepEdge 1 0 := Program.posDepEdge_iff.mpr
    ⟨⟨{1}, {0}, ∅⟩, Or.inr (Or.inr rfl), Finset.mem_singleton_self 1, Finset.mem_singleton_self 0⟩
  exact hcf ⟨{0, 1}, ∅, ∅⟩ (Or.inl rfl)
    0 (Finset.mem_insert_self 0 {1})
    1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
    Nat.zero_ne_one ⟨Relation.TransGen.single h01, Relation.TransGen.single h10⟩

end AnswerSet
