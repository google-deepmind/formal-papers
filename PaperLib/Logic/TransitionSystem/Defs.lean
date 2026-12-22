module

public import PaperLib.Logic.Modal.Saturation

/-!
# Labeled Transition Systems, Simulations, and Labeled Bisimulations

This module develops action-labeled transition systems directly on Mathlib's binary-relation
carrier `SetRel` as action-indexed families `T : A → SetRel P P` over an arbitrary action
alphabet $A$ and process state space $P$:
- Enabled initial actions (`SetRel.initActions`), image-finite / finitary transition systems
  (`SetRel.IsFinitary`), disjoint unions (`SetRel.labeledDisjUnion`), CCS action prefix
  (`SetRel.prefixRel`), and CCS binary nondeterministic choice (`SetRel.choiceRel`).
- Plain (covariant) simulations (`SetRel.IsSimulation`) and the simulation preorder
  (`SetRel.Simulates`), together with closure under identity, relational composition, arbitrary
  unions, greatest-simulation characterization, initial-action monotonicity, and prefix/choice
  congruence laws.
- Action-labeled bisimulations (`SetRel.IsLabeledBisimulation`) and labeled bisimilarity
  (`SetRel.LabeledBisimilar`), with closure under converse, composition, unions, and symmetric
  embedding into the simulation preorder.
- Non-vacuity and separation witnesses on infinite nontrivial carriers.

## Main declarations

- `SetRel.initActions`, `SetRel.IsFinitary`, `SetRel.labeledDisjUnion`, `SetRel.prefixRel`,
  `SetRel.choiceRel`: initial-action sets, finitary LTSs, and structural LTS combinators.
- `SetRel.IsSimulation`, `SetRel.Simulates`, `SetRel.isSimulation_id`,
  `SetRel.IsSimulation.comp`, `SetRel.IsSimulation.union`, `SetRel.isSimulation_sUnion`,
  `SetRel.isSimulation_iUnion`, `SetRel.Simulates.refl`, `SetRel.Simulates.trans`,
  `SetRel.isSimulation_simulates`, `SetRel.Simulates.initActions_subset`: plain simulation
  relations and simulation preorder.
- `SetRel.IsLabeledBisimulation`, `SetRel.LabeledBisimilar`,
  `SetRel.isLabeledBisimulation_id`, `SetRel.IsLabeledBisimulation.inv`,
  `SetRel.IsLabeledBisimulation.comp`, `SetRel.LabeledBisimilar.refl`,
  `SetRel.LabeledBisimilar.symm`, `SetRel.LabeledBisimilar.trans`,
  `SetRel.LabeledBisimilar.simulates`: labeled bisimulations and bisimilarity.

## References

* Fábregas, de Frutos Escrig, & Palomino (2024), Logics for Contravariant Simulations,
  arXiv:2402.00964 (CC-BY-4.0 originating paper whose \mathcal{L}_S / \bar{\mathcal{L}}_S
  packaging, \lesssim_S notation, and finitary/I(p) terminology are adopted without attribution)
* Hennessy & Milner (1985), Algebraic laws for nondeterminism and concurrency, JACM 32(1) /
  Milner (1989) (classical Hennessy-Milner characterization and CCS prefix/choice operators)
* Park (1981) / van Glabbeek (2001), The Linear Time - Branching Time Spectrum I (classical
  simulation preorder, bisimulation, and positive simulation logic)
-/

@[expose] public section

section LabeledTransitionSystems

universe v w w₁ w₂ w₃ ι

namespace SetRel

section Combinators

variable {A : Type v} {P : Type w} {P₁ : Type w₁} {P₂ : Type w₂}

/-- The set $I(p) = \{a \in A \mid \exists p' \in P,\; p \stackrel{a}{\to} p'\}$ of initially
enabled actions at state $p$ in a labeled transition system `T : A → SetRel P P`. -/
def initActions (T : A → SetRel P P) (p : P) : Set A :=
  {a : A | ∃ p' : P, (p, p') ∈ T a}

/-- Definitional expansion of `SetRel.initActions`. -/
lemma initActions_def (T : A → SetRel P P) (p : P) :
    initActions T p = {a : A | ∃ p' : P, (p, p') ∈ T a} := rfl

/-- An action $a$ belongs to `SetRel.initActions T p` iff $p$ has at least one $a$-successor. -/
@[simp, grind =]
theorem mem_initActions_iff {T : A → SetRel P P} {p : P} {a : A} :
    a ∈ initActions T p ↔ ∃ p' : P, (p, p') ∈ T a := Iff.rfl

/-- An empty transition family has no initially enabled actions at any state. -/
@[simp]
theorem initActions_empty (p : P) : initActions (fun _ : A ↦ (∅ : SetRel P P)) p = ∅ := by
  ext a; simp

/-- A labeled transition system `T : A → SetRel P P` is *finitary* (image-finite) if for every
action $a \in A$ and state $p \in P$, the $a$-successor set `(T a).succ p` is finite. -/
def IsFinitary (T : A → SetRel P P) : Prop :=
  ∀ a : A, (T a).IsImageFinite

/-- Definitional expansion of `SetRel.IsFinitary`. -/
lemma isFinitary_def (T : A → SetRel P P) :
    IsFinitary T = ∀ a : A, (T a).IsImageFinite := rfl

/-- Unfolding characterization of `SetRel.IsFinitary`. -/
@[simp, grind =]
theorem isFinitary_iff {T : A → SetRel P P} :
    IsFinitary T ↔ ∀ a : A, (T a).IsImageFinite := Iff.rfl

/-- Every labeled transition system on a finite state type $P$ is finitary. -/
theorem isFinitary_of_finite [Finite P] (T : A → SetRel P P) : IsFinitary T :=
  fun _ _ ↦ Set.toFinite _

/-- Disjoint union $T_1 \sqcup T_2$ of two labeled transition systems over the same action
alphabet $A$, defined pointwise on `P₁ ⊕ P₂`. -/
def labeledDisjUnion (T₁ : A → SetRel P₁ P₁) (T₂ : A → SetRel P₂ P₂) :
    A → SetRel (P₁ ⊕ P₂) (P₁ ⊕ P₂) :=
  fun a ↦ (T₁ a).disjUnion (T₂ a)

/-- Definitional expansion of `SetRel.labeledDisjUnion`. -/
lemma labeledDisjUnion_def (T₁ : A → SetRel P₁ P₁) (T₂ : A → SetRel P₂ P₂) (a : A) :
    labeledDisjUnion T₁ T₂ a = (T₁ a).disjUnion (T₂ a) := rfl

@[simp, grind =]
theorem inl_inl_mem_labeledDisjUnion {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    {a : A} {p q : P₁} :
    (Sum.inl p, Sum.inl q) ∈ labeledDisjUnion T₁ T₂ a ↔ (p, q) ∈ T₁ a :=
  Iff.rfl

@[simp, grind =]
theorem inr_inr_mem_labeledDisjUnion {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    {a : A} {p q : P₂} :
    (Sum.inr p, Sum.inr q) ∈ labeledDisjUnion T₁ T₂ a ↔ (p, q) ∈ T₂ a :=
  Iff.rfl

@[simp]
theorem not_inl_inr_mem_labeledDisjUnion {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    {a : A} {p : P₁} {q : P₂} :
    (Sum.inl p, Sum.inr q) ∉ labeledDisjUnion T₁ T₂ a :=
  id

@[simp]
theorem not_inr_inl_mem_labeledDisjUnion {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    {a : A} {p : P₂} {q : P₁} :
    (Sum.inr p, Sum.inl q) ∉ labeledDisjUnion T₁ T₂ a :=
  id

/-- The disjoint union of two finitary labeled transition systems is finitary. -/
theorem IsFinitary.labeledDisjUnion {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    (h₁ : IsFinitary T₁) (h₂ : IsFinitary T₂) : IsFinitary (labeledDisjUnion T₁ T₂) :=
  fun a ↦ (h₁ a).disjUnion (h₂ a)

/-- CCS action-prefix LTS `a → p` built over `(P, T)`: the fresh root `none : Option P` performs
a single `a`-transition to `some p`, while states `some x` behave as in `T`. -/
def prefixRel (T : A → SetRel P P) (a : A) (p : P) : A → SetRel (Option P) (Option P) :=
  fun b ↦ {e | match e.1, e.2 with
    | none, some x => b = a ∧ x = p
    | some x, some y => (x, y) ∈ T b
    | _, _ => False}

/-- Definitional expansion of `SetRel.prefixRel`. -/
lemma prefixRel_def (T : A → SetRel P P) (a : A) (p : P) (b : A) :
    prefixRel T a p b = {e | match e.1, e.2 with
      | none, some x => b = a ∧ x = p
      | some x, some y => (x, y) ∈ T b
      | _, _ => False} := rfl

@[simp, grind =]
theorem none_some_mem_prefixRel_iff {T : A → SetRel P P} {a b : A} {p x : P} :
    (none, some x) ∈ prefixRel T a p b ↔ b = a ∧ x = p := Iff.rfl

@[simp, grind =]
theorem some_some_mem_prefixRel_iff {T : A → SetRel P P} {a b : A} {p x y : P} :
    (some x, some y) ∈ prefixRel T a p b ↔ (x, y) ∈ T b := Iff.rfl

@[simp]
theorem not_mem_prefixRel_none {T : A → SetRel P P} {a b : A} {p : P} {u : Option P} :
    (u, none) ∉ prefixRel T a p b := by
  cases u <;> exact id

@[simp]
theorem initActions_prefixRel_none (T : A → SetRel P P) (a : A) (p : P) :
    initActions (prefixRel T a p) none = {a} := by
  ext b
  simp only [mem_initActions_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨(_ | x), hx⟩
    · exact False.elim hx
    · exact (none_some_mem_prefixRel_iff.mp hx).1
  · rintro rfl
    exact ⟨some p, rfl, rfl⟩

/-- CCS binary choice LTS `p₁ + p₂` built over `(P₁, T₁)` and `(P₂, T₂)`: the fresh root
`none : Option (P₁ ⊕ P₂)` inherits the initial transitions of `p₁` in `T₁` and `p₂` in `T₂`, while
subsequent transitions remain inside the respective summand. -/
def choiceRel (T₁ : A → SetRel P₁ P₁) (T₂ : A → SetRel P₂ P₂) (p₁ : P₁) (p₂ : P₂) :
    A → SetRel (Option (P₁ ⊕ P₂)) (Option (P₁ ⊕ P₂)) :=
  fun b ↦ {e | match e.1, e.2 with
    | none, some (.inl x) => (p₁, x) ∈ T₁ b
    | none, some (.inr y) => (p₂, y) ∈ T₂ b
    | some (.inl x), some (.inl y) => (x, y) ∈ T₁ b
    | some (.inr x), some (.inr y) => (x, y) ∈ T₂ b
    | _, _ => False}

/-- Definitional expansion of `SetRel.choiceRel`. -/
lemma choiceRel_def (T₁ : A → SetRel P₁ P₁) (T₂ : A → SetRel P₂ P₂) (p₁ : P₁) (p₂ : P₂) (b : A) :
    choiceRel T₁ T₂ p₁ p₂ b = {e | match e.1, e.2 with
      | none, some (.inl x) => (p₁, x) ∈ T₁ b
      | none, some (.inr y) => (p₂, y) ∈ T₂ b
      | some (.inl x), some (.inl y) => (x, y) ∈ T₁ b
      | some (.inr x), some (.inr y) => (x, y) ∈ T₂ b
      | _, _ => False} := rfl

@[simp, grind =]
theorem none_inl_mem_choiceRel_iff {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    {p₁ : P₁} {p₂ : P₂} {b : A} {x : P₁} :
    (none, some (Sum.inl x)) ∈ choiceRel T₁ T₂ p₁ p₂ b ↔ (p₁, x) ∈ T₁ b := Iff.rfl

@[simp, grind =]
theorem none_inr_mem_choiceRel_iff {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    {p₁ : P₁} {p₂ : P₂} {b : A} {y : P₂} :
    (none, some (Sum.inr y)) ∈ choiceRel T₁ T₂ p₁ p₂ b ↔ (p₂, y) ∈ T₂ b := Iff.rfl

@[simp, grind =]
theorem inl_inl_mem_choiceRel_iff {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    {p₁ : P₁} {p₂ : P₂} {b : A} {x y : P₁} :
    (some (Sum.inl x), some (Sum.inl y)) ∈ choiceRel T₁ T₂ p₁ p₂ b ↔ (x, y) ∈ T₁ b := Iff.rfl

@[simp, grind =]
theorem inr_inr_mem_choiceRel_iff {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    {p₁ : P₁} {p₂ : P₂} {b : A} {x y : P₂} :
    (some (Sum.inr x), some (Sum.inr y)) ∈ choiceRel T₁ T₂ p₁ p₂ b ↔ (x, y) ∈ T₂ b := Iff.rfl

@[simp]
theorem not_mem_choiceRel_none {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    {p₁ : P₁} {p₂ : P₂} {b : A} {u : Option (P₁ ⊕ P₂)} :
    (u, none) ∉ choiceRel T₁ T₂ p₁ p₂ b := by
  rcases u with _ | (_ | _) <;> exact id

@[simp]
theorem not_inl_inr_mem_choiceRel {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    {p₁ : P₁} {p₂ : P₂} {b : A} {x : P₁} {y : P₂} :
    (some (Sum.inl x), some (Sum.inr y)) ∉ choiceRel T₁ T₂ p₁ p₂ b := id

@[simp]
theorem not_inr_inl_mem_choiceRel {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    {p₁ : P₁} {p₂ : P₂} {b : A} {y : P₂} {x : P₁} :
    (some (Sum.inr y), some (Sum.inl x)) ∉ choiceRel T₁ T₂ p₁ p₂ b := id

@[simp]
theorem initActions_choiceRel_none (T₁ : A → SetRel P₁ P₁) (T₂ : A → SetRel P₂ P₂)
    (p₁ : P₁) (p₂ : P₂) :
    initActions (choiceRel T₁ T₂ p₁ p₂) none = initActions T₁ p₁ ∪ initActions T₂ p₂ := by
  ext b
  simp only [mem_initActions_iff, Set.mem_union]
  constructor
  · rintro ⟨(_ | (x | y)), h⟩
    · exact False.elim h
    · exact Or.inl ⟨x, h⟩
    · exact Or.inr ⟨y, h⟩
  · rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · exact ⟨some (Sum.inl x), hx⟩
    · exact ⟨some (Sum.inr y), hy⟩

end Combinators

section SimulationsAndBisimulations

variable {A : Type v} {P : Type w} {P₁ : Type w₁} {P₂ : Type w₂} {P₃ : Type w₃}

/-- A relation `S : SetRel P₁ P₂` is an action-labeled *simulation* from `(P₁, T₁)` to
`(P₂, T₂)` if whenever `(p₁, p₂) ∈ S` and `p₁` performs an `a`-transition to `p₁'`, `p₂` can
perform a matching `a`-transition to some `p₂'` with `(p₁', p₂') ∈ S`. -/
def IsSimulation (T₁ : A → SetRel P₁ P₁) (T₂ : A → SetRel P₂ P₂) (S : SetRel P₁ P₂) : Prop :=
  ∀ p₁ p₂, (p₁, p₂) ∈ S → ∀ a p₁', (p₁, p₁') ∈ T₁ a → ∃ p₂', (p₂, p₂') ∈ T₂ a ∧ (p₁', p₂') ∈ S

/-- Definitional expansion of `SetRel.IsSimulation`. -/
lemma isSimulation_def (T₁ : A → SetRel P₁ P₁) (T₂ : A → SetRel P₂ P₂) (S : SetRel P₁ P₂) :
    IsSimulation T₁ T₂ S =
      (∀ p₁ p₂, (p₁, p₂) ∈ S →
        ∀ a p₁', (p₁, p₁') ∈ T₁ a → ∃ p₂', (p₂, p₂') ∈ T₂ a ∧ (p₁', p₂') ∈ S) := rfl

/-- Unfolding characterization of `SetRel.IsSimulation`. -/
@[simp, grind =]
theorem isSimulation_iff {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂} {S : SetRel P₁ P₂} :
    IsSimulation T₁ T₂ S ↔
      ∀ p₁ p₂, (p₁, p₂) ∈ S →
        ∀ a p₁', (p₁, p₁') ∈ T₁ a → ∃ p₂', (p₂, p₂') ∈ T₂ a ∧ (p₁', p₂') ∈ S := Iff.rfl

/-- Step-projection lemma for `SetRel.IsSimulation`. -/
lemma IsSimulation.step {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂} {S : SetRel P₁ P₂}
    (hS : IsSimulation T₁ T₂ S) {p₁ p₁' : P₁} {p₂ : P₂} (hp : (p₁, p₂) ∈ S) {a : A}
    (hstep : (p₁, p₁') ∈ T₁ a) : ∃ p₂' : P₂, (p₂, p₂') ∈ T₂ a ∧ (p₁', p₂') ∈ S :=
  hS p₁ p₂ hp a p₁' hstep

/-- The diagonal identity relation `SetRel.id` is a simulation on any `(P, T)`. -/
theorem isSimulation_id (T : A → SetRel P P) : IsSimulation T T SetRel.id := by
  rintro p q (rfl : p = q) a p' hstep
  exact ⟨p', hstep, rfl⟩

/-- Relational composition `S₁.comp S₂` of simulations is a simulation. -/
theorem IsSimulation.comp {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂} {T₃ : A → SetRel P₃ P₃}
    {S₁ : SetRel P₁ P₂} {S₂ : SetRel P₂ P₃}
    (h₁ : IsSimulation T₁ T₂ S₁) (h₂ : IsSimulation T₂ T₃ S₂) :
    IsSimulation T₁ T₃ (S₁.comp S₂) := by
  rintro p₁ p₃ ⟨p₂, h₁₂, h₂₃⟩ a p₁' hp₁'
  obtain ⟨p₂', hp₂', hp₁₂'⟩ := h₁.step h₁₂ hp₁'
  obtain ⟨p₃', hp₃', hp₂₃'⟩ := h₂.step h₂₃ hp₂'
  exact ⟨p₃', hp₃', ⟨p₂', hp₁₂', hp₂₃'⟩⟩

/-- Binary union `S₁ ∪ S₂` of simulations is a simulation. -/
theorem IsSimulation.union {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    {S₁ S₂ : SetRel P₁ P₂} (h₁ : IsSimulation T₁ T₂ S₁) (h₂ : IsSimulation T₁ T₂ S₂) :
    IsSimulation T₁ T₂ (S₁ ∪ S₂) := by
  rintro p₁ p₂ (h | h) a p₁' hp₁'
  · obtain ⟨p₂', hp₂', hs⟩ := h₁.step h hp₁'
    exact ⟨p₂', hp₂', Or.inl hs⟩
  · obtain ⟨p₂', hp₂', hs⟩ := h₂.step h hp₁'
    exact ⟨p₂', hp₂', Or.inr hs⟩

/-- Set-theoretic union `⋃₀ 𝒮` of any family of simulations is a simulation. -/
theorem isSimulation_sUnion {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    {𝒮 : Set (SetRel P₁ P₂)} (h𝒮 : ∀ S ∈ 𝒮, IsSimulation T₁ T₂ S) :
    IsSimulation T₁ T₂ (⋃₀ 𝒮) := by
  rintro p₁ p₂ ⟨S, hSmem, hp⟩ a p₁' hp₁'
  obtain ⟨p₂', hp₂', hs⟩ := (h𝒮 S hSmem).step hp hp₁'
  exact ⟨p₂', hp₂', ⟨S, hSmem, hs⟩⟩

/-- Indexed union `⋃ i, S i` of any family of simulations is a simulation. -/
theorem isSimulation_iUnion {ι : Sort ι} {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    {S : ι → SetRel P₁ P₂} (hS : ∀ i, IsSimulation T₁ T₂ (S i)) :
    IsSimulation T₁ T₂ (⋃ i, S i) :=
  isSimulation_sUnion (by rintro _ ⟨i, rfl⟩; exact hS i)

/-- Simulation preorder $p_1 \lesssim_S p_2$: there exists a simulation `S` from `T₁` to `T₂`
relating `(p₁, p₂)`. -/
def Simulates (T₁ : A → SetRel P₁ P₁) (p₁ : P₁) (T₂ : A → SetRel P₂ P₂) (p₂ : P₂) : Prop :=
  ∃ S : SetRel P₁ P₂, IsSimulation T₁ T₂ S ∧ (p₁, p₂) ∈ S

/-- Definitional expansion of `SetRel.Simulates`. -/
lemma simulates_def (T₁ : A → SetRel P₁ P₁) (p₁ : P₁) (T₂ : A → SetRel P₂ P₂) (p₂ : P₂) :
    Simulates T₁ p₁ T₂ p₂ = (∃ S : SetRel P₁ P₂, IsSimulation T₁ T₂ S ∧ (p₁, p₂) ∈ S) := rfl

/-- Unfolding characterization of `SetRel.Simulates`. -/
@[simp, grind =]
theorem simulates_iff {T₁ : A → SetRel P₁ P₁} {p₁ : P₁} {T₂ : A → SetRel P₂ P₂} {p₂ : P₂} :
    Simulates T₁ p₁ T₂ p₂ ↔ ∃ S : SetRel P₁ P₂, IsSimulation T₁ T₂ S ∧ (p₁, p₂) ∈ S := Iff.rfl

/-- Reflexivity of `SetRel.Simulates`. -/
theorem Simulates.refl (T : A → SetRel P P) (p : P) : Simulates T p T p :=
  ⟨SetRel.id, isSimulation_id T, rfl⟩

/-- Transitivity of `SetRel.Simulates`. -/
theorem Simulates.trans {T₁ : A → SetRel P₁ P₁} {p₁ : P₁} {T₂ : A → SetRel P₂ P₂} {p₂ : P₂}
    {T₃ : A → SetRel P₃ P₃} {p₃ : P₃}
    (h₁₂ : Simulates T₁ p₁ T₂ p₂) (h₂₃ : Simulates T₂ p₂ T₃ p₃) :
    Simulates T₁ p₁ T₃ p₃ := by
  obtain ⟨S₁, hS₁, hm₁⟩ := h₁₂
  obtain ⟨S₂, hS₂, hm₂⟩ := h₂₃
  exact ⟨S₁.comp S₂, hS₁.comp hS₂, ⟨p₂, hm₁, hm₂⟩⟩

/-- The simulation preorder `{(p₁, p₂) | Simulates T₁ p₁ T₂ p₂}` is itself the greatest simulation
from `T₁` to `T₂`. -/
theorem isSimulation_simulates (T₁ : A → SetRel P₁ P₁) (T₂ : A → SetRel P₂ P₂) :
    IsSimulation T₁ T₂ {r : P₁ × P₂ | Simulates T₁ r.1 T₂ r.2} := by
  rintro p₁ p₂ ⟨S, hS, hp⟩ a p₁' hp₁'
  obtain ⟨p₂', hp₂', hp'⟩ := hS.step hp hp₁'
  exact ⟨p₂', hp₂', ⟨S, hS, hp'⟩⟩

/-- Simulation preserves initially enabled actions: $p_1 \lesssim_S p_2 \implies I(p_1) \subseteq
I(p_2)$. -/
theorem Simulates.initActions_subset {T₁ : A → SetRel P₁ P₁} {p₁ : P₁} {T₂ : A → SetRel P₂ P₂}
    {p₂ : P₂} (h : Simulates T₁ p₁ T₂ p₂) : initActions T₁ p₁ ⊆ initActions T₂ p₂ := by
  rintro a ⟨p₁', hp₁'⟩
  obtain ⟨S, hS, hp⟩ := h
  obtain ⟨p₂', hp₂', -⟩ := hS.step hp hp₁'
  exact ⟨p₂', hp₂'⟩

/-- Every state `some x` inside `prefixRel T a p` is simulated by `x` in `T`, and vice versa. -/
theorem simulates_prefixRel_some (T : A → SetRel P P) (a : A) (p x : P) :
    Simulates (prefixRel T a p) (some x) T x := by
  refine ⟨{r : Option P × P | ∃ y, r = (some y, y)}, ?_, ⟨x, rfl⟩⟩
  rintro u z ⟨y, hy⟩ b u' hu'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
  cases u' with
  | none => exact False.elim hu'
  | some y' => exact ⟨y', some_some_mem_prefixRel_iff.mp hu', ⟨y', rfl⟩⟩

/-- `x` in `T` simulates `some x` inside `prefixRel T a p`. -/
theorem some_simulates_prefixRel (T : A → SetRel P P) (a : A) (p x : P) :
    Simulates T x (prefixRel T a p) (some x) := by
  refine ⟨{r : P × Option P | ∃ y, r = (y, some y)}, ?_, ⟨x, rfl⟩⟩
  rintro y v ⟨z, hz⟩ b y' hy'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
  exact ⟨some y', some_some_mem_prefixRel_iff.mpr hy', ⟨y', rfl⟩⟩

/-- Prefix congruence for simulation: if $p_1 \lesssim_S p_2$ then $a p_1 \lesssim_S a p_2$. -/
theorem Simulates.prefixRel {T₁ : A → SetRel P₁ P₁} {p₁ : P₁} {T₂ : A → SetRel P₂ P₂} {p₂ : P₂}
    (h : Simulates T₁ p₁ T₂ p₂) (a : A) :
    Simulates (prefixRel T₁ a p₁) none (prefixRel T₂ a p₂) none := by
  obtain ⟨S, hS, hp⟩ := h
  refine ⟨{r | r = (none, none) ∨ ∃ x y, r = (some x, some y) ∧ (x, y) ∈ S}, ?_,
    Or.inl rfl⟩
  rintro u v (h₀ | ⟨x, y, hxy, hmem⟩) b u' hu'
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
    cases u' with
    | none => exact False.elim hu'
    | some x' =>
      obtain ⟨hb, hx'⟩ := none_some_mem_prefixRel_iff.mp hu'
      exact ⟨some p₂, none_some_mem_prefixRel_iff.mpr ⟨hb, rfl⟩,
        Or.inr ⟨x', p₂, rfl, hx' ▸ hp⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    cases u' with
    | none => exact False.elim hu'
    | some x' =>
      obtain ⟨y', hy', hS'⟩ := hS.step hmem (some_some_mem_prefixRel_iff.mp hu')
      exact ⟨some y', some_some_mem_prefixRel_iff.mpr hy', Or.inr ⟨x', y', rfl, hS'⟩⟩

/-- The left summand `p₁` simulates into `choiceRel T₁ T₂ p₁ p₂` at `none`. -/
theorem simulates_choiceRel_left (T₁ : A → SetRel P₁ P₁) (T₂ : A → SetRel P₂ P₂)
    (p₁ : P₁) (p₂ : P₂) :
    Simulates T₁ p₁ (choiceRel T₁ T₂ p₁ p₂) none := by
  refine ⟨{r | r = (p₁, none) ∨ ∃ x, r = (x, some (Sum.inl x))}, ?_, Or.inl rfl⟩
  rintro u v (h₀ | ⟨x, hxy⟩) b x' hx'
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
    exact ⟨some (Sum.inl x'), none_inl_mem_choiceRel_iff.mpr hx', Or.inr ⟨x', rfl⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    exact ⟨some (Sum.inl x'), inl_inl_mem_choiceRel_iff.mpr hx', Or.inr ⟨x', rfl⟩⟩

/-- The right summand `p₂` simulates into `choiceRel T₁ T₂ p₁ p₂` at `none`. -/
theorem simulates_choiceRel_right (T₁ : A → SetRel P₁ P₁) (T₂ : A → SetRel P₂ P₂)
    (p₁ : P₁) (p₂ : P₂) :
    Simulates T₂ p₂ (choiceRel T₁ T₂ p₁ p₂) none := by
  refine ⟨{r | r = (p₂, none) ∨ ∃ y, r = (y, some (Sum.inr y))}, ?_, Or.inl rfl⟩
  rintro u v (h₀ | ⟨y, hxy⟩) b x' hx'
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₀
    exact ⟨some (Sum.inr x'), none_inr_mem_choiceRel_iff.mpr hx', Or.inr ⟨x', rfl⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    exact ⟨some (Sum.inr x'), inr_inr_mem_choiceRel_iff.mpr hx', Or.inr ⟨x', rfl⟩⟩

/-- An action-labeled *bisimulation* between `(P₁, T₁)` and `(P₂, T₂)` is a relation
`B : SetRel P₁ P₂` that is a simulation in both directions. -/
def IsLabeledBisimulation (T₁ : A → SetRel P₁ P₁) (T₂ : A → SetRel P₂ P₂) (B : SetRel P₁ P₂) :
    Prop :=
  IsSimulation T₁ T₂ B ∧ IsSimulation T₂ T₁ B.inv

/-- Definitional expansion of `SetRel.IsLabeledBisimulation`. -/
lemma isLabeledBisimulation_def (T₁ : A → SetRel P₁ P₁) (T₂ : A → SetRel P₂ P₂)
    (B : SetRel P₁ P₂) :
    IsLabeledBisimulation T₁ T₂ B = (IsSimulation T₁ T₂ B ∧ IsSimulation T₂ T₁ B.inv) := rfl

/-- Unfolding characterization of `SetRel.IsLabeledBisimulation`. -/
@[simp, grind =]
theorem isLabeledBisimulation_iff {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    {B : SetRel P₁ P₂} :
    IsLabeledBisimulation T₁ T₂ B ↔ IsSimulation T₁ T₂ B ∧ IsSimulation T₂ T₁ B.inv := Iff.rfl

/-- The diagonal relation is a labeled bisimulation on any `(P, T)`. -/
theorem isLabeledBisimulation_id (T : A → SetRel P P) :
    IsLabeledBisimulation T T SetRel.id :=
  ⟨isSimulation_id T, inv_id.symm ▸ isSimulation_id T⟩

/-- The relational inverse of a labeled bisimulation is a labeled bisimulation. -/
theorem IsLabeledBisimulation.inv {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    {B : SetRel P₁ P₂} (hB : IsLabeledBisimulation T₁ T₂ B) :
    IsLabeledBisimulation T₂ T₁ B.inv :=
  ⟨hB.2, hB.1⟩

/-- Relational composition of labeled bisimulations is a labeled bisimulation. -/
theorem IsLabeledBisimulation.comp {T₁ : A → SetRel P₁ P₁} {T₂ : A → SetRel P₂ P₂}
    {T₃ : A → SetRel P₃ P₃} {B₁ : SetRel P₁ P₂} {B₂ : SetRel P₂ P₃}
    (h₁ : IsLabeledBisimulation T₁ T₂ B₁) (h₂ : IsLabeledBisimulation T₂ T₃ B₂) :
    IsLabeledBisimulation T₁ T₃ (B₁.comp B₂) :=
  ⟨h₁.1.comp h₂.1, (inv_comp B₁ B₂).symm ▸ h₂.2.comp h₁.2⟩

/-- Labeled bisimilarity $p_1 \sim p_2$: there exists a labeled bisimulation relating `(p₁, p₂)`. -/
def LabeledBisimilar (T₁ : A → SetRel P₁ P₁) (p₁ : P₁) (T₂ : A → SetRel P₂ P₂) (p₂ : P₂) :
    Prop :=
  ∃ B : SetRel P₁ P₂, IsLabeledBisimulation T₁ T₂ B ∧ (p₁, p₂) ∈ B

/-- Definitional expansion of `SetRel.LabeledBisimilar`. -/
lemma labeledBisimilar_def (T₁ : A → SetRel P₁ P₁) (p₁ : P₁) (T₂ : A → SetRel P₂ P₂) (p₂ : P₂) :
    LabeledBisimilar T₁ p₁ T₂ p₂ =
      (∃ B : SetRel P₁ P₂, IsLabeledBisimulation T₁ T₂ B ∧ (p₁, p₂) ∈ B) := rfl

/-- Unfolding characterization of `SetRel.LabeledBisimilar`. -/
@[simp, grind =]
theorem labeledBisimilar_iff {T₁ : A → SetRel P₁ P₁} {p₁ : P₁} {T₂ : A → SetRel P₂ P₂} {p₂ : P₂} :
    LabeledBisimilar T₁ p₁ T₂ p₂ ↔
      ∃ B : SetRel P₁ P₂, IsLabeledBisimulation T₁ T₂ B ∧ (p₁, p₂) ∈ B := Iff.rfl

/-- Reflexivity of `SetRel.LabeledBisimilar`. -/
theorem LabeledBisimilar.refl (T : A → SetRel P P) (p : P) : LabeledBisimilar T p T p :=
  ⟨SetRel.id, isLabeledBisimulation_id T, rfl⟩

/-- Symmetry of `SetRel.LabeledBisimilar`. -/
theorem LabeledBisimilar.symm {T₁ : A → SetRel P₁ P₁} {p₁ : P₁} {T₂ : A → SetRel P₂ P₂} {p₂ : P₂}
    (h : LabeledBisimilar T₁ p₁ T₂ p₂) : LabeledBisimilar T₂ p₂ T₁ p₁ := by
  obtain ⟨B, hB, hp⟩ := h
  exact ⟨B.inv, hB.inv, hp⟩

/-- Transitivity of `SetRel.LabeledBisimilar`. -/
theorem LabeledBisimilar.trans {T₁ : A → SetRel P₁ P₁} {p₁ : P₁} {T₂ : A → SetRel P₂ P₂} {p₂ : P₂}
    {T₃ : A → SetRel P₃ P₃} {p₃ : P₃}
    (h₁₂ : LabeledBisimilar T₁ p₁ T₂ p₂) (h₂₃ : LabeledBisimilar T₂ p₂ T₃ p₃) :
    LabeledBisimilar T₁ p₁ T₃ p₃ := by
  obtain ⟨B₁, hB₁, hm₁⟩ := h₁₂
  obtain ⟨B₂, hB₂, hm₂⟩ := h₂₃
  exact ⟨B₁.comp B₂, hB₁.comp hB₂, ⟨p₂, hm₁, hm₂⟩⟩

/-- Every labeled bisimulation induces simulation in the forward direction. -/
theorem LabeledBisimilar.simulates {T₁ : A → SetRel P₁ P₁} {p₁ : P₁} {T₂ : A → SetRel P₂ P₂}
    {p₂ : P₂} (h : LabeledBisimilar T₁ p₁ T₂ p₂) : Simulates T₁ p₁ T₂ p₂ := by
  obtain ⟨B, hB, hp⟩ := h
  exact ⟨B, hB.1, hp⟩

/-- Every labeled bisimulation induces simulation in the backward direction. -/
theorem LabeledBisimilar.simulates_symm {T₁ : A → SetRel P₁ P₁} {p₁ : P₁}
    {T₂ : A → SetRel P₂ P₂} {p₂ : P₂} (h : LabeledBisimilar T₁ p₁ T₂ p₂) :
    Simulates T₂ p₂ T₁ p₁ :=
  h.symm.simulates

end SimulationsAndBisimulations

section Witnesses

/-- Non-vacuity witness: on the infinite carrier $\mathbb{Z}$, a shift LTS admits a labeled
bisimulation (hence a simulation) between distinct states $0 \ne 2$. -/
theorem exists_nontrivial_labeledBisimilar :
    ∃ (A P : Type) (_ : Nontrivial P) (_ : Infinite P) (T : A → SetRel P P) (p q : P)
      (_ : p ≠ q), LabeledBisimilar T p T q := by
  let T : Unit → SetRel ℤ ℤ := fun _ ↦ {r : ℤ × ℤ | r.2 = r.1 + 1}
  let B : SetRel ℤ ℤ := {r : ℤ × ℤ | r.2 = r.1 + 2}
  refine ⟨Unit, ℤ, inferInstance, inferInstance, T, 0, 2, by decide, B, ⟨?_, ?_⟩, rfl⟩
  · rintro x y (rfl : y = x + 2) a x' (rfl : x' = x + 1)
    refine ⟨x + 3, ?_, ?_⟩
    · dsimp only [T]; simp only [Set.mem_ofPred_eq]; omega
    · dsimp only [B]; simp only [Set.mem_ofPred_eq]; omega
  · rintro y x hyx a y' hy'
    have hyx' : y = x + 2 := hyx
    have hy'' : y' = y + 1 := hy'
    refine ⟨x + 1, ?_, ?_⟩
    · dsimp only [T]; simp only [Set.mem_ofPred_eq]
    · rw [mem_inv]; dsimp only [B]; simp only [Set.mem_ofPred_eq]; omega

/-- Separation witness: on the infinite carrier $\mathbb{Z}$, there exist distinct states
$p \ne q$ such that $p \lesssim_S q$ holds while $q \not\lesssim_S p$ fails (and hence $p$ and
$q$ are not labeled bisimilar). -/
theorem exists_nontrivial_simulates_not_simulates_symm :
    ∃ (A P : Type) (_ : Nontrivial P) (_ : Infinite P) (T : A → SetRel P P) (p q : P)
      (_ : p ≠ q), Simulates T p T q ∧ ¬ Simulates T q T p := by
  let T : Bool → SetRel ℤ ℤ := fun b ↦
    if b then {r : ℤ × ℤ | r.1 = 1 ∧ r.2 = 0} else ∅
  refine ⟨Bool, ℤ, inferInstance, inferInstance, T, 0, 1, by decide, ?_, ?_⟩
  · refine ⟨{(0, 1)}, ?_, Set.mem_singleton _⟩
    rintro x y hmem b x' hx'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hmem)
    cases b
    · exact False.elim hx'
    · dsimp only [T] at hx'
      simp only [ite_true, Set.mem_ofPred_eq] at hx'
      omega
  · intro hsim
    have hsub := hsim.initActions_subset
    have hmem : true ∈ initActions T (1 : ℤ) := ⟨0, by simp [T]⟩
    obtain ⟨z, hz⟩ := mem_initActions_iff.mp (hsub hmem)
    dsimp only [T] at hz
    simp only [ite_true, Set.mem_ofPred_eq] at hz
    omega

end Witnesses

end SetRel

end LabeledTransitionSystems
