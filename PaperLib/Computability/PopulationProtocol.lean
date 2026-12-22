module

public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.Order

import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Set.Finite.Lattice

/-!
# Population Protocols

This module formalizes the mathematical model of population protocols
(Angluin–Aspnes–Diamadi–Fischer–Peralta), representing anonymous finite-state agents interacting
pairwise under a globally fair asynchronous scheduler.

A population protocol `PopulationProtocol Q` over a state type `Q` consists of a designated set of
initial states `initStates : Set Q`, a binary interaction transition relation
`trans : Set ((Q × Q) × (Q × Q))`, and a local Boolean output map `out : Q → Bool`. Global
configurations are finite multisets `Multiset Q` (bridged to finitely supported multiplicity maps
`Q →₀ ℕ` via `Multiset.toFinsupp` and, over finite state spaces, to count functions `Q → ℕ` via
`PopulationProtocol.configEquivFun` built from `Finsupp.equivFunOnFinite`).

## Main declarations

- `PopulationProtocol`, `PopulationProtocol.ext`: protocol structure with extensionality and
  constructor projection lemmas.
- `PopulationProtocol.configEquivFun`, `PopulationProtocol.card_eq_sum_configEquivFun`,
  `PopulationProtocol.step_iff_toFinsupp`, `PopulationProtocol.step_iff_configEquivFun`:
  configuration bridges between `Multiset Q`, `Q →₀ ℕ`, and `Q → ℕ`.
- `PopulationProtocol.Step`, `PopulationProtocol.Reachable`, `PopulationProtocol.IsTerminal`,
  `PopulationProtocol.Step.card_eq`, `PopulationProtocol.Reachable.card_eq`: single-step pairwise
  rewriting, reflexive-transitive reachability, population-size conservation, and terminal
  configurations.
- `PopulationProtocol.IsExecution`, `PopulationProtocol.IsFair`,
  `PopulationProtocol.isExecution_const_of_isTerminal`,
  `PopulationProtocol.isFair_const_of_isTerminal`,
  `PopulationProtocol.exists_isExecution`,
  `PopulationProtocol.exists_isFair_isExecution_of_finite`: execution trajectories (permitting
  stuttering at terminal configurations), global fairness, constant fair executions at terminal
  configurations, and existence of executions and fair executions.
- `PopulationProtocol.HasOutcome`, `PopulationProtocol.outcome`, `PopulationProtocol.IsStable`,
  `PopulationProtocol.ComputesOn`, `PopulationProtocol.Computes`: nonempty consensus outcomes
  (guarded against empty-multiset vacuity), partial outcome evaluation, stable configurations, and
  stable computation.
- `PopulationProtocol.exists_mem_of_isFair_of_invariant_of_reachable`,
  `PopulationProtocol.computesOn_of_invariant_target`,
  `PopulationProtocol.computes_of_invariant_target`: the Fairness Convergence Theorem for finite
  state spaces and the invariant-target sufficiency criterion for stable computation.
- `PopulationProtocol.orProtocol`, `PopulationProtocol.orProtocol_computes`,
  `PopulationProtocol.noopProtocol`, `PopulationProtocol.not_noopProtocol_computes_or`,
  `PopulationProtocol.exists_computes_nonconst_of_finite_nontrivial`,
  `PopulationProtocol.exists_not_computes_of_nontrivial`: concrete two-state positive and negative
  OR-broadcast witnesses and general nontriviality separations.

## References

* Luisa Estrada, Sasha Glendinning, Andrew Nugent, *Speaking of Opinions: Comparing Approaches
  to Modelling Opinion Manipulation*, arXiv:2601.07619 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-- A population protocol over state space `Q`, consisting of an initial state set `initStates`,
a binary interaction transition relation `trans`, and a Boolean output map `out`. -/
@[ext]
structure PopulationProtocol (Q : Type*) where
  /-- Set of designated initial agent states. -/
  initStates : Set Q
  /-- Binary interaction transition relation `((p, q), (p', q'))`. -/
  trans : Set ((Q × Q) × (Q × Q))
  /-- Local Boolean output map on agent states. -/
  out : Q → Bool

namespace PopulationProtocol

section ProtocolProjections

variable {Q : Type*}

/-- Initial-state projection of `PopulationProtocol.mk`. -/
@[simp]
theorem mk_initStates (initStates : Set Q) (trans : Set ((Q × Q) × (Q × Q))) (out : Q → Bool) :
    (PopulationProtocol.mk initStates trans out).initStates = initStates := rfl

/-- Transition-relation projection of `PopulationProtocol.mk`. -/
@[simp]
theorem mk_trans (initStates : Set Q) (trans : Set ((Q × Q) × (Q × Q))) (out : Q → Bool) :
    (PopulationProtocol.mk initStates trans out).trans = trans := rfl

/-- Output-map projection of `PopulationProtocol.mk`. -/
@[simp]
theorem mk_out (initStates : Set Q) (trans : Set ((Q × Q) × (Q × Q))) (out : Q → Bool) :
    (PopulationProtocol.mk initStates trans out).out = out := rfl

end ProtocolProjections

section ConfigurationBridges

variable {Q : Type*}

private theorem toFinsupp_pair [DecidableEq Q] (p q : Q) :
    ({p, q} : Multiset Q).toFinsupp = Finsupp.single p 1 + Finsupp.single q 1 := by
  have hpair : ({p, q} : Multiset Q) = {p} + {q} := rfl
  rw [hpair, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton]

private theorem toFinsupp_sub [DecidableEq Q] (C D : Multiset Q) :
    (C - D).toFinsupp = C.toFinsupp - D.toFinsupp := by
  ext q
  simp

private theorem toFinsupp_le_iff [DecidableEq Q] (C D : Multiset Q) :
    C ≤ D ↔ C.toFinsupp ≤ D.toFinsupp := by
  rw [Multiset.le_iff_count, Finsupp.le_def]
  simp

/-- Additive equivalence identifying multiset configurations `Multiset Q` over a finite state
type `Q` with multiplicity functions `Q → ℕ`, obtained by composing `Multiset.toFinsupp` and
`Finsupp.equivFunOnFinite` (`Finsupp.addEquivFunOnFinite`). -/
noncomputable def configEquivFun (Q : Type*) [DecidableEq Q] [Finite Q] :
    Multiset Q ≃+ (Q → ℕ) :=
  Multiset.toFinsupp.trans Finsupp.addEquivFunOnFinite

/-- Definitional unfolding of `PopulationProtocol.configEquivFun`. -/
theorem configEquivFun_def (Q : Type*) [DecidableEq Q] [Finite Q] :
    configEquivFun Q = Multiset.toFinsupp.trans Finsupp.addEquivFunOnFinite := rfl

/-- On any configuration `C`, `configEquivFun Q C` agrees with `Finsupp.equivFunOnFinite` applied
to `C.toFinsupp`. -/
theorem configEquivFun_eq_equivFunOnFinite [DecidableEq Q] [Finite Q] (C : Multiset Q) :
    configEquivFun Q C = Finsupp.equivFunOnFinite C.toFinsupp := rfl

/-- Forward evaluation of `PopulationProtocol.configEquivFun`. -/
@[simp, grind =]
theorem configEquivFun_apply [DecidableEq Q] [Finite Q] (C : Multiset Q) (q : Q) :
    configEquivFun Q C q = C.count q := rfl

/-- Inverse evaluation of `PopulationProtocol.configEquivFun`. -/
@[simp, grind =]
theorem configEquivFun_symm_apply [DecidableEq Q] [Finite Q] (f : Q → ℕ) :
    (configEquivFun Q).symm f =
      Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm f) := rfl

/-- Evaluating `PopulationProtocol.configEquivFun` at a singleton multiset yields
`Pi.single p 1`. -/
@[simp]
theorem configEquivFun_singleton [DecidableEq Q] [Finite Q] (p : Q) :
    configEquivFun Q {p} = Pi.single p 1 := by
  ext q
  simp [Pi.single_apply, Multiset.count_singleton]

/-- Submultiset ordering coincides with pointwise inequality under
`PopulationProtocol.configEquivFun`. -/
theorem configEquivFun_le_iff [DecidableEq Q] [Finite Q] (C D : Multiset Q) :
    C ≤ D ↔ configEquivFun Q C ≤ configEquivFun Q D := by
  rw [Multiset.le_iff_count, Pi.le_def]
  simp

/-- Multiset subtraction corresponds to pointwise truncated subtraction under
`PopulationProtocol.configEquivFun`. -/
theorem configEquivFun_sub [DecidableEq Q] [Finite Q] (C D : Multiset Q) :
    configEquivFun Q (C - D) = configEquivFun Q C - configEquivFun Q D := by
  ext q
  simp

/-- For a `Fintype` state space `Q`, the population size `C.card` equals the total multiplicity sum
`∑ q : Q, configEquivFun Q C q`. -/
theorem card_eq_sum_configEquivFun [DecidableEq Q] [Fintype Q] (C : Multiset Q) :
    C.card = ∑ q : Q, configEquivFun Q C q := by
  rw [← Multiset.toFinsupp_sum_eq, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  rfl

end ConfigurationBridges

section StepsAndReachability

variable {Q : Type*}

/-- Single-step pairwise interaction transition `P.Step C D` on configurations `Multiset Q`:
there exist an interaction rule `((p, q), (p', q')) ∈ P.trans` and a bystander multiset `R` such
that `C = R + {p, q}` and `D = R + {p', q'}`. -/
def Step (P : PopulationProtocol Q) (C D : Multiset Q) : Prop :=
  ∃ p q p' q', ((p, q), (p', q')) ∈ P.trans ∧
    ∃ R : Multiset Q, C = R + {p, q} ∧ D = R + {p', q'}

/-- Definitional unfolding of `PopulationProtocol.Step`. -/
theorem step_def (P : PopulationProtocol Q) (C D : Multiset Q) :
    P.Step C D = (∃ p q p' q', ((p, q), (p', q')) ∈ P.trans ∧
      ∃ R : Multiset Q, C = R + {p, q} ∧ D = R + {p', q'}) := rfl

/-- Characterization of `PopulationProtocol.Step` via decomposition with a bystander multiset. -/
theorem step_iff (P : PopulationProtocol Q) (C D : Multiset Q) :
    P.Step C D ↔ ∃ p q p' q', ((p, q), (p', q')) ∈ P.trans ∧
      ∃ R : Multiset Q, C = R + {p, q} ∧ D = R + {p', q'} := Iff.rfl

/-- Characterization of `PopulationProtocol.Step` via multiset containment and subtraction when `Q`
has decidable equality. -/
theorem step_iff_sub [DecidableEq Q] (P : PopulationProtocol Q) (C D : Multiset Q) :
    P.Step C D ↔ ∃ p q p' q', ((p, q), (p', q')) ∈ P.trans ∧
      ({p, q} : Multiset Q) ≤ C ∧ D = (C - {p, q}) + {p', q'} := by
  constructor
  · rintro ⟨p, q, p', q', htr, R, rfl, rfl⟩
    refine ⟨p, q, p', q', htr, Multiset.le_add_left _ _, ?_⟩
    rw [Multiset.add_sub_cancel_right]
  · rintro ⟨p, q, p', q', htr, hle, rfl⟩
    exact ⟨p, q, p', q', htr, C - {p, q}, (Multiset.sub_add_cancel hle).symm, rfl⟩

/-- Characterization of `PopulationProtocol.Step` on `Q →₀ ℕ` via `Multiset.toFinsupp`. -/
theorem step_iff_toFinsupp [DecidableEq Q] (P : PopulationProtocol Q) (C D : Multiset Q) :
    P.Step C D ↔ ∃ p q p' q', ((p, q), (p', q')) ∈ P.trans ∧
      Finsupp.single p 1 + Finsupp.single q 1 ≤ C.toFinsupp ∧
      D.toFinsupp = C.toFinsupp - (Finsupp.single p 1 + Finsupp.single q 1) +
        (Finsupp.single p' 1 + Finsupp.single q' 1) := by
  rw [step_iff_sub]
  refine exists_congr fun p ↦ exists_congr fun q ↦ exists_congr fun p' ↦ exists_congr fun q' ↦ ?_
  rw [toFinsupp_le_iff, toFinsupp_pair]
  have heq : (D = (C - {p, q}) + {p', q'}) ↔
      D.toFinsupp = C.toFinsupp - (Finsupp.single p 1 + Finsupp.single q 1) +
        (Finsupp.single p' 1 + Finsupp.single q' 1) := by
    rw [← Multiset.toFinsupp.injective.eq_iff, Multiset.toFinsupp_add, toFinsupp_sub,
      toFinsupp_pair, toFinsupp_pair]
  rw [heq]

/-- Characterization of `PopulationProtocol.Step` on `Q → ℕ` via
`PopulationProtocol.configEquivFun`. -/
theorem step_iff_configEquivFun [DecidableEq Q] [Finite Q] (P : PopulationProtocol Q)
    (C D : Multiset Q) :
    P.Step C D ↔ ∃ p q p' q', ((p, q), (p', q')) ∈ P.trans ∧
      Pi.single p 1 + Pi.single q 1 ≤ configEquivFun Q C ∧
      configEquivFun Q D = configEquivFun Q C - (Pi.single p 1 + Pi.single q 1) +
        (Pi.single p' 1 + Pi.single q' 1) := by
  rw [step_iff_sub]
  refine exists_congr fun p ↦ exists_congr fun q ↦ exists_congr fun p' ↦ exists_congr fun q' ↦ ?_
  have hpair : ({p, q} : Multiset Q) = {p} + {q} := rfl
  have hpair' : ({p', q'} : Multiset Q) = {p'} + {q'} := rfl
  rw [configEquivFun_le_iff, hpair, map_add, configEquivFun_singleton, configEquivFun_singleton]
  have heq : (D = (C - ({p} + {q})) + {p', q'}) ↔
      configEquivFun Q D = configEquivFun Q C - (Pi.single p 1 + Pi.single q 1) +
        (Pi.single p' 1 + Pi.single q' 1) := by
    rw [← (configEquivFun Q).injective.eq_iff, map_add, configEquivFun_sub, map_add, hpair',
      map_add, configEquivFun_singleton, configEquivFun_singleton, configEquivFun_singleton,
      configEquivFun_singleton]
  rw [heq]

/-- Adding an arbitrary bystander multiset on the right preserves `PopulationProtocol.Step`. -/
theorem Step.add_right {P : PopulationProtocol Q} {C D : Multiset Q}
    (h : P.Step C D) (E : Multiset Q) : P.Step (C + E) (D + E) := by
  rcases h with ⟨p, q, p', q', htr, R, rfl, rfl⟩
  refine ⟨p, q, p', q', htr, R + E, ?_, ?_⟩
  · ac_rfl
  · ac_rfl

/-- Adding an arbitrary bystander multiset on the left preserves `PopulationProtocol.Step`. -/
theorem Step.add_left {P : PopulationProtocol Q} {C D : Multiset Q}
    (h : P.Step C D) (E : Multiset Q) : P.Step (E + C) (E + D) := by
  simpa [add_comm] using h.add_right E

/-- Every transition step preserves the total agent count `Multiset.card`. -/
theorem Step.card_eq {P : PopulationProtocol Q} {C D : Multiset Q}
    (h : P.Step C D) : C.card = D.card := by
  rcases h with ⟨p, q, p', q', _, R, rfl, rfl⟩
  simp

/-- Any configuration capable of taking a transition step has cardinality at least `2`. -/
theorem Step.two_le_card {P : PopulationProtocol Q} {C D : Multiset Q}
    (h : P.Step C D) : 2 ≤ C.card := by
  rcases h with ⟨p, q, p', q', _, R, rfl, _⟩
  simp

/-- The empty configuration `0` cannot make any transition step. -/
@[simp]
theorem not_step_zero_left (P : PopulationProtocol Q) (D : Multiset Q) : ¬ P.Step 0 D := by
  intro h
  have hcard := h.two_le_card
  simp at hcard

/-- A singleton configuration `{q}` cannot make any transition step. -/
@[simp]
theorem not_step_singleton_left (P : PopulationProtocol Q) (q : Q) (D : Multiset Q) :
    ¬ P.Step {q} D := by
  intro h
  have hcard := h.two_le_card
  simp at hcard

/-- Reflexive-transitive reachability relation `P.Reachable` between configurations of `P`. -/
def Reachable (P : PopulationProtocol Q) : Multiset Q → Multiset Q → Prop :=
  Relation.ReflTransGen P.Step

/-- Definitional unfolding of `PopulationProtocol.Reachable`. -/
theorem reachable_def (P : PopulationProtocol Q) :
    P.Reachable = Relation.ReflTransGen P.Step := rfl

/-- Reflexivity of `PopulationProtocol.Reachable`. -/
@[refl, simp]
theorem Reachable.refl (P : PopulationProtocol Q) (C : Multiset Q) : P.Reachable C C :=
  Relation.ReflTransGen.refl

/-- A single step yields reachability. -/
theorem Step.reachable {P : PopulationProtocol Q} {C D : Multiset Q}
    (h : P.Step C D) : P.Reachable C D :=
  Relation.ReflTransGen.single h

/-- Transitivity of `PopulationProtocol.Reachable`. -/
@[trans]
theorem Reachable.trans {P : PopulationProtocol Q} {C D E : Multiset Q}
    (hCD : P.Reachable C D) (hDE : P.Reachable D E) : P.Reachable C E :=
  Relation.ReflTransGen.trans hCD hDE

/-- Reachability preserves the total agent count `Multiset.card`. -/
theorem Reachable.card_eq {P : PopulationProtocol Q} {C D : Multiset Q}
    (h : P.Reachable C D) : C.card = D.card := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans hstep.card_eq

/-- Adding a bystander multiset on the right preserves `PopulationProtocol.Reachable`. -/
theorem Reachable.add_right {P : PopulationProtocol Q} {C D : Multiset Q}
    (h : P.Reachable C D) (E : Multiset Q) : P.Reachable (C + E) (D + E) := by
  induction h with
  | refl => exact Reachable.refl P _
  | tail _ hstep ih => exact ih.trans (hstep.add_right E).reachable

/-- Adding a bystander multiset on the left preserves `PopulationProtocol.Reachable`. -/
theorem Reachable.add_left {P : PopulationProtocol Q} {C D : Multiset Q}
    (h : P.Reachable C D) (E : Multiset Q) : P.Reachable (E + C) (E + D) := by
  simpa [add_comm] using h.add_right E

/-- A configuration `C` is terminal (a deadlock state) in `P` if no configuration `D` satisfies
`P.Step C D`. -/
def IsTerminal (P : PopulationProtocol Q) (C : Multiset Q) : Prop :=
  ∀ D : Multiset Q, ¬ P.Step C D

/-- Definitional unfolding of `PopulationProtocol.IsTerminal`. -/
theorem isTerminal_def (P : PopulationProtocol Q) (C : Multiset Q) :
    P.IsTerminal C = (∀ D : Multiset Q, ¬ P.Step C D) := rfl

/-- Characterization of `PopulationProtocol.IsTerminal`. -/
theorem isTerminal_iff (P : PopulationProtocol Q) (C : Multiset Q) :
    P.IsTerminal C ↔ ∀ D : Multiset Q, ¬ P.Step C D := Iff.rfl

/-- Any configuration of cardinality strictly less than `2` is terminal. -/
theorem isTerminal_of_card_lt_two {P : PopulationProtocol Q} {C : Multiset Q}
    (hcard : C.card < 2) : P.IsTerminal C := by
  intro D hstep
  exact absurd hstep.two_le_card (Nat.not_le_of_lt hcard)

/-- The empty configuration `0` is terminal in every population protocol. -/
@[simp]
theorem isTerminal_zero (P : PopulationProtocol Q) : P.IsTerminal 0 :=
  isTerminal_of_card_lt_two (by simp)

/-- Every singleton configuration `{q}` is terminal in every population protocol. -/
@[simp]
theorem isTerminal_singleton (P : PopulationProtocol Q) (q : Q) : P.IsTerminal {q} :=
  isTerminal_of_card_lt_two (by simp)

/-- Only `C` itself is reachable from a terminal configuration `C`. -/
theorem IsTerminal.reachable_eq {P : PopulationProtocol Q} {C D : Multiset Q}
    (hterm : P.IsTerminal C) (hreach : P.Reachable C D) : D = C := by
  rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨E, hstep, _⟩
  · rfl
  · exact absurd hstep (hterm E)

/-- Characterization of reachability from a terminal configuration. -/
theorem IsTerminal.reachable_iff {P : PopulationProtocol Q} {C : Multiset Q}
    (hterm : P.IsTerminal C) (D : Multiset Q) : P.Reachable C D ↔ D = C :=
  ⟨hterm.reachable_eq, by rintro rfl; exact Reachable.refl P _⟩

/-- Only `0` is reachable from `0`. -/
@[simp]
theorem reachable_zero_iff (P : PopulationProtocol Q) (D : Multiset Q) :
    P.Reachable 0 D ↔ D = 0 :=
  (isTerminal_zero P).reachable_iff D

/-- Only `{q}` is reachable from `{q}`. -/
@[simp]
theorem reachable_singleton_iff (P : PopulationProtocol Q) (q : Q) (D : Multiset Q) :
    P.Reachable {q} D ↔ D = {q} :=
  (isTerminal_singleton P q).reachable_iff D

end StepsAndReachability

section ExecutionsAndFairness

variable {Q : Type*}

/-- An infinite execution of `P` is a sequence `exec : ℕ → Multiset Q` in which each transition
`exec i → exec (i + 1)` is either a valid interaction step `P.Step` or a stutter step at a
terminal configuration. -/
def IsExecution (P : PopulationProtocol Q) (exec : ℕ → Multiset Q) : Prop :=
  ∀ i : ℕ, P.Step (exec i) (exec (i + 1)) ∨ (P.IsTerminal (exec i) ∧ exec (i + 1) = exec i)

/-- Definitional unfolding of `PopulationProtocol.IsExecution`. -/
theorem isExecution_def (P : PopulationProtocol Q) (exec : ℕ → Multiset Q) :
    P.IsExecution exec =
      (∀ i : ℕ, P.Step (exec i) (exec (i + 1)) ∨
        (P.IsTerminal (exec i) ∧ exec (i + 1) = exec i)) := rfl

/-- Characterization of `PopulationProtocol.IsExecution`. -/
theorem isExecution_iff (P : PopulationProtocol Q) (exec : ℕ → Multiset Q) :
    P.IsExecution exec ↔
      ∀ i : ℕ, P.Step (exec i) (exec (i + 1)) ∨
        (P.IsTerminal (exec i) ∧ exec (i + 1) = exec i) := Iff.rfl

/-- An execution `exec` of `P` is globally fair if every configuration `D` that remains reachable
from `exec i` for infinitely many times `i` actually occurs infinitely often along `exec`. -/
def IsFair (P : PopulationProtocol Q) (exec : ℕ → Multiset Q) : Prop :=
  ∀ D : Multiset Q,
    {i : ℕ | P.Reachable (exec i) D}.Infinite → {i : ℕ | exec i = D}.Infinite

/-- Definitional unfolding of `PopulationProtocol.IsFair`. -/
theorem isFair_def (P : PopulationProtocol Q) (exec : ℕ → Multiset Q) :
    P.IsFair exec =
      (∀ D : Multiset Q,
        {i : ℕ | P.Reachable (exec i) D}.Infinite → {i : ℕ | exec i = D}.Infinite) := rfl

/-- Characterization of `PopulationProtocol.IsFair`. -/
theorem isFair_iff (P : PopulationProtocol Q) (exec : ℕ → Multiset Q) :
    P.IsFair exec ↔
      ∀ D : Multiset Q,
        {i : ℕ | P.Reachable (exec i) D}.Infinite → {i : ℕ | exec i = D}.Infinite := Iff.rfl

/-- Along any execution, later configurations are reachable from earlier configurations. -/
theorem IsExecution.reachable_of_le {P : PopulationProtocol Q} {exec : ℕ → Multiset Q}
    (hexec : P.IsExecution exec) {i j : ℕ} (hij : i ≤ j) :
    P.Reachable (exec i) (exec j) := by
  induction j, hij using Nat.le_induction with
  | base => exact Reachable.refl P (exec i)
  | succ j _ ih =>
    rcases hexec j with hstep | ⟨_, heq⟩
    · exact ih.trans hstep.reachable
    · rw [heq]
      exact ih

/-- Every execution preserves total population cardinality along the entire trajectory. -/
theorem IsExecution.card_eq {P : PopulationProtocol Q} {exec : ℕ → Multiset Q}
    (hexec : P.IsExecution exec) (i : ℕ) : (exec i).card = (exec 0).card :=
  (hexec.reachable_of_le (Nat.zero_le i)).card_eq.symm

/-- Once an execution reaches a terminal configuration, it remains equal to that configuration
at all subsequent times. -/
theorem IsExecution.eq_of_isTerminal {P : PopulationProtocol Q} {exec : ℕ → Multiset Q}
    (hexec : P.IsExecution exec) {k : ℕ} (hterm : P.IsTerminal (exec k)) {m : ℕ} (hm : k ≤ m) :
    exec m = exec k :=
  hterm.reachable_eq (hexec.reachable_of_le hm)

/-- Any terminal configuration `C` induces a valid constant execution `fun _ ↦ C`. -/
theorem isExecution_const_of_isTerminal {P : PopulationProtocol Q} {C : Multiset Q}
    (hterm : P.IsTerminal C) : P.IsExecution (fun _ ↦ C) :=
  fun _ ↦ Or.inr ⟨hterm, rfl⟩

/-- Any terminal configuration `C` induces a globally fair constant execution `fun _ ↦ C`. -/
theorem isFair_const_of_isTerminal {P : PopulationProtocol Q} {C : Multiset Q}
    (hterm : P.IsTerminal C) : P.IsFair (fun _ ↦ C) := by
  intro D hinf
  obtain ⟨_, hreach⟩ := hinf.nonempty
  obtain rfl := hterm.reachable_eq hreach
  simpa using Set.infinite_univ

/-- Every protocol `P` admits at least one valid execution starting from any configuration `C₀`. -/
theorem exists_isExecution (P : PopulationProtocol Q) (C₀ : Multiset Q) :
    ∃ exec : ℕ → Multiset Q, exec 0 = C₀ ∧ P.IsExecution exec := by
  classical
  let next : Multiset Q → Multiset Q :=
    fun C ↦ if h : ∃ D, P.Step C D then Classical.choose h else C
  refine ⟨fun i ↦ next^[i] C₀, rfl, fun i ↦ ?_⟩
  change P.Step (next^[i] C₀) (next^[i + 1] C₀) ∨
    (P.IsTerminal (next^[i] C₀) ∧ next^[i + 1] C₀ = next^[i] C₀)
  rw [Function.iterate_succ_apply']
  dsimp only [next]
  split_ifs with h
  · exact Or.inl (Classical.choose_spec h)
  · push Not at h
    exact Or.inr ⟨h, rfl⟩

end ExecutionsAndFairness

section OutcomesStabilityAndComputation

variable {Q : Type*}

/-- Configuration `C` has consensus outcome `b : Bool` in `P` when `C` is nonempty (`C ≠ 0`) and
every agent in `C` outputs `b`. The guard `C ≠ 0` prevents the empty configuration from vacuously
agreeing with both `true` and `false`. -/
def HasOutcome (P : PopulationProtocol Q) (C : Multiset Q) (b : Bool) : Prop :=
  C ≠ 0 ∧ ∀ q ∈ C, P.out q = b

/-- Definitional unfolding of `PopulationProtocol.HasOutcome`. -/
theorem hasOutcome_def (P : PopulationProtocol Q) (C : Multiset Q) (b : Bool) :
    P.HasOutcome C b = (C ≠ 0 ∧ ∀ q ∈ C, P.out q = b) := rfl

/-- Characterization of `PopulationProtocol.HasOutcome`. -/
theorem hasOutcome_iff (P : PopulationProtocol Q) (C : Multiset Q) (b : Bool) :
    P.HasOutcome C b ↔ C ≠ 0 ∧ ∀ q ∈ C, P.out q = b := Iff.rfl

/-- The empty configuration `0` has no consensus outcome. -/
@[simp]
theorem not_hasOutcome_zero (P : PopulationProtocol Q) (b : Bool) : ¬ P.HasOutcome 0 b := by
  rintro ⟨hzero, _⟩
  exact hzero rfl

/-- Any configuration having a consensus outcome is nonempty. -/
theorem HasOutcome.ne_zero {P : PopulationProtocol Q} {C : Multiset Q} {b : Bool}
    (h : P.HasOutcome C b) : C ≠ 0 := h.1

/-- Consensus outcomes are unique: a configuration cannot simultaneously have outcomes `b₁` and
`b₂` with `b₁ ≠ b₂`. -/
theorem HasOutcome.unique {P : PopulationProtocol Q} {C : Multiset Q} {b₁ b₂ : Bool}
    (h₁ : P.HasOutcome C b₁) (h₂ : P.HasOutcome C b₂) : b₁ = b₂ := by
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero h₁.1
  exact (h₁.2 q hq).symm.trans (h₂.2 q hq)

/-- A singleton configuration `{q}` has consensus outcome `b` iff `P.out q = b`. -/
@[simp]
theorem hasOutcome_singleton (P : PopulationProtocol Q) (q : Q) (b : Bool) :
    P.HasOutcome {q} b ↔ P.out q = b := by
  simp [hasOutcome_iff]

/-- Characterization of `PopulationProtocol.HasOutcome` on `Q →₀ ℕ` via `Multiset.toFinsupp`. -/
theorem hasOutcome_iff_toFinsupp [DecidableEq Q] (P : PopulationProtocol Q) (C : Multiset Q)
    (b : Bool) :
    P.HasOutcome C b ↔ C.toFinsupp ≠ 0 ∧ ∀ q : Q, C.toFinsupp q ≠ 0 → P.out q = b := by
  rw [hasOutcome_iff]
  have hne : C ≠ 0 ↔ C.toFinsupp ≠ 0 := by
    rw [ne_eq, ne_eq, ← Multiset.toFinsupp_zero, Multiset.toFinsupp.injective.eq_iff]
  have hall : (∀ q ∈ C, P.out q = b) ↔ ∀ q : Q, C.toFinsupp q ≠ 0 → P.out q = b := by
    refine forall_congr' fun q ↦ ?_
    simp
  rw [hne, hall]

/-- Characterization of `PopulationProtocol.HasOutcome` on `Q → ℕ` via
`PopulationProtocol.configEquivFun`. -/
theorem hasOutcome_iff_configEquivFun [DecidableEq Q] [Finite Q] (P : PopulationProtocol Q)
    (C : Multiset Q) (b : Bool) :
    P.HasOutcome C b ↔
      configEquivFun Q C ≠ 0 ∧ ∀ q : Q, configEquivFun Q C q ≠ 0 → P.out q = b := by
  rw [hasOutcome_iff]
  have hne : C ≠ 0 ↔ configEquivFun Q C ≠ 0 := by
    rw [ne_eq, ne_eq, ← map_zero (configEquivFun Q), (configEquivFun Q).injective.eq_iff]
  have hall : (∀ q ∈ C, P.out q = b) ↔ ∀ q : Q, configEquivFun Q C q ≠ 0 → P.out q = b := by
    refine forall_congr' fun q ↦ ?_
    simp
  rw [hne, hall]

/-- Partial consensus outcome `P.outcome C : Option Bool` of configuration `C`, returning `some b`
when `C` is nonempty and all agents output `b`, and `none` otherwise. -/
def outcome (P : PopulationProtocol Q) (C : Multiset Q) : Option Bool :=
  let bs := C.map P.out
  if bs = 0 then none
  else if bs.count false = 0 then some true
  else if bs.count true = 0 then some false
  else none

/-- Definitional unfolding of `PopulationProtocol.outcome`. -/
theorem outcome_def (P : PopulationProtocol Q) (C : Multiset Q) :
    P.outcome C =
      (let bs := C.map P.out
      if bs = 0 then none
      else if bs.count false = 0 then some true
      else if bs.count true = 0 then some false
      else none) := rfl

/-- The empty configuration `0` has outcome `none`. -/
@[simp, grind =]
theorem outcome_zero (P : PopulationProtocol Q) : P.outcome 0 = none := by
  simp [outcome_def]

/-- A singleton configuration `{q}` has outcome `some (P.out q)`. -/
@[simp, grind =]
theorem outcome_singleton (P : PopulationProtocol Q) (q : Q) :
    P.outcome {q} = some (P.out q) := by
  cases h : P.out q <;> simp [outcome_def, h]

/-- `P.outcome C = some b` holds iff configuration `C` has consensus outcome `b`. -/
@[simp, grind =]
theorem outcome_eq_some_iff (P : PopulationProtocol Q) (C : Multiset Q) (b : Bool) :
    P.outcome C = some b ↔ P.HasOutcome C b := by
  rw [outcome_def, hasOutcome_iff]
  dsimp only
  by_cases hC : C = 0
  · subst hC
    simp
  · have hbs : C.map P.out ≠ 0 := by simpa using hC
    simp only [hbs, ↓reduceIte]
    cases b
    · constructor
      · intro h
        refine ⟨hC, fun q hq ↦ ?_⟩
        by_cases hfc : (C.map P.out).count false = 0
        · simp only [hfc, ↓reduceIte] at h
          cases h
        · simp only [hfc, ↓reduceIte] at h
          by_cases htc : (C.map P.out).count true = 0
          · simp only [htc, ↓reduceIte] at h
            have hnt : true ∉ C.map P.out := Multiset.count_eq_zero.mp htc
            cases hqout : P.out q
            · rfl
            · exact absurd (Multiset.mem_map.mpr ⟨q, hq, hqout⟩) hnt
          · simp only [htc, ↓reduceIte] at h
            cases h
      · rintro ⟨_, hall⟩
        have hfc : (C.map P.out).count false ≠ 0 := by
          obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hC
          have hmem : false ∈ C.map P.out := Multiset.mem_map.mpr ⟨q, hq, hall q hq⟩
          exact Multiset.count_ne_zero.mpr hmem
        have htc : (C.map P.out).count true = 0 := by
          rw [Multiset.count_eq_zero]
          intro hmem
          rcases Multiset.mem_map.mp hmem with ⟨q, hq, hqout⟩
          have hfalse := hall q hq
          rw [hqout] at hfalse
          cases hfalse
        simp [hfc, htc]
    · constructor
      · intro h
        refine ⟨hC, fun q hq ↦ ?_⟩
        by_cases hfc : (C.map P.out).count false = 0
        · have hnf : false ∉ C.map P.out := Multiset.count_eq_zero.mp hfc
          cases hqout : P.out q
          · exact absurd (Multiset.mem_map.mpr ⟨q, hq, hqout⟩) hnf
          · rfl
        · simp only [hfc, ↓reduceIte] at h
          split_ifs at h; cases h
      · rintro ⟨_, hall⟩
        have hfc : (C.map P.out).count false = 0 := by
          rw [Multiset.count_eq_zero]
          intro hmem
          rcases Multiset.mem_map.mp hmem with ⟨q, hq, hqout⟩
          have htrue := hall q hq
          rw [hqout] at htrue
          cases htrue
        simp [hfc]

/-- `P.outcome C = none` holds iff `C` has no consensus outcome. -/
@[simp, grind =]
theorem outcome_eq_none_iff (P : PopulationProtocol Q) (C : Multiset Q) :
    P.outcome C = none ↔ ∀ b : Bool, ¬ P.HasOutcome C b := by
  cases h : P.outcome C with
  | none =>
    simp only [true_iff]
    intro b hhas
    have hsome := (outcome_eq_some_iff P C b).mpr hhas
    rw [h] at hsome
    cases hsome
  | some b =>
    simp only [reduceCtorEq, false_iff, not_forall, not_not]
    exact ⟨b, (outcome_eq_some_iff P C b).mp h⟩

/-- Any configuration satisfying `P.HasOutcome C b` evaluates to `some b` under `P.outcome`. -/
theorem HasOutcome.outcome_eq {P : PopulationProtocol Q} {C : Multiset Q} {b : Bool}
    (h : P.HasOutcome C b) : P.outcome C = some b :=
  (outcome_eq_some_iff P C b).mpr h

/-- Configuration `C` is stable with outcome `b` in `P` when `C` has consensus outcome `b` and
every configuration `D` reachable from `C` also has consensus outcome `b`. -/
def IsStable (P : PopulationProtocol Q) (C : Multiset Q) (b : Bool) : Prop :=
  P.HasOutcome C b ∧ ∀ D : Multiset Q, P.Reachable C D → P.HasOutcome D b

/-- Definitional unfolding of `PopulationProtocol.IsStable`. -/
theorem isStable_def (P : PopulationProtocol Q) (C : Multiset Q) (b : Bool) :
    P.IsStable C b = (P.HasOutcome C b ∧ ∀ D : Multiset Q, P.Reachable C D → P.HasOutcome D b) :=
  rfl

/-- Characterization of `PopulationProtocol.IsStable`. -/
theorem isStable_iff (P : PopulationProtocol Q) (C : Multiset Q) (b : Bool) :
    P.IsStable C b ↔ P.HasOutcome C b ∧ ∀ D : Multiset Q, P.Reachable C D → P.HasOutcome D b :=
  Iff.rfl

/-- The empty configuration `0` is never stable. -/
@[simp]
theorem not_isStable_zero (P : PopulationProtocol Q) (b : Bool) : ¬ P.IsStable 0 b := by
  rintro ⟨hzero, _⟩
  exact not_hasOutcome_zero P b hzero

/-- A stable configuration has the corresponding consensus outcome. -/
theorem IsStable.hasOutcome {P : PopulationProtocol Q} {C : Multiset Q} {b : Bool}
    (h : P.IsStable C b) : P.HasOutcome C b := h.1

/-- Any configuration reachable from a `b`-stable configuration has consensus outcome `b`. -/
theorem IsStable.hasOutcome_of_reachable {P : PopulationProtocol Q} {C D : Multiset Q} {b : Bool}
    (h : P.IsStable C b) (hreach : P.Reachable C D) : P.HasOutcome D b :=
  h.2 D hreach

/-- Stability is preserved along reachability. -/
theorem IsStable.reachable {P : PopulationProtocol Q} {C D : Multiset Q} {b : Bool}
    (h : P.IsStable C b) (hreach : P.Reachable C D) : P.IsStable D b :=
  ⟨h.2 D hreach, fun E hDE ↦ h.2 E (hreach.trans hDE)⟩

/-- Stable outcomes are unique. -/
theorem IsStable.unique {P : PopulationProtocol Q} {C : Multiset Q} {b₁ b₂ : Bool}
    (h₁ : P.IsStable C b₁) (h₂ : P.IsStable C b₂) : b₁ = b₂ :=
  h₁.hasOutcome.unique h₂.hasOutcome

/-- A terminal configuration with consensus outcome `b` is automatically stable for `b`. -/
theorem IsStable.of_isTerminal {P : PopulationProtocol Q} {C : Multiset Q} {b : Bool}
    (hterm : P.IsTerminal C) (hout : P.HasOutcome C b) : P.IsStable C b :=
  ⟨hout, fun _ hreach ↦ by rwa [hterm.reachable_eq hreach]⟩

private theorem reachable_mem_of_step_closed {P : PopulationProtocol Q} {T : Set (Multiset Q)}
    (hclosed : ∀ C ∈ T, ∀ D : Multiset Q, P.Step C D → D ∈ T)
    {C : Multiset Q} (hC : C ∈ T) {D : Multiset Q} (hreach : P.Reachable C D) : D ∈ T := by
  induction hreach with
  | refl => exact hC
  | tail _ hstep ih => exact hclosed _ ih _ hstep

/-- Every member of a step-closed set of `b`-consensus configurations is `b`-stable. -/
theorem isStable_of_invariant {P : PopulationProtocol Q} {T : Set (Multiset Q)} {b : Bool}
    (hclosed : ∀ C ∈ T, ∀ D : Multiset Q, P.Step C D → D ∈ T)
    (hout : ∀ C ∈ T, P.HasOutcome C b) :
    ∀ C ∈ T, P.IsStable C b := by
  intro C hC
  exact ⟨hout C hC, fun D hreach ↦ hout D (reachable_mem_of_step_closed hclosed hC hreach)⟩

/-- Along an execution, once `exec k` is `b`-stable, every subsequent configuration `exec m`
(`m ≥ k`) has consensus outcome `b`. -/
theorem IsStable.hasOutcome_execution_ge {P : PopulationProtocol Q} {exec : ℕ → Multiset Q}
    {k : ℕ} {b : Bool} (hexec : P.IsExecution exec) (hstab : P.IsStable (exec k) b)
    {m : ℕ} (hm : k ≤ m) : P.HasOutcome (exec m) b :=
  hstab.hasOutcome_of_reachable (hexec.reachable_of_le hm)

/-- Protocol `P` stably computes predicate `φ : Multiset Q → Bool` on a set of initial
configurations `S : Set (Multiset Q)` if every fair execution starting at any `C ∈ S` eventually
reaches a configuration stable for `φ C`. -/
def ComputesOn (P : PopulationProtocol Q) (S : Set (Multiset Q))
    (φ : Multiset Q → Bool) : Prop :=
  ∀ C ∈ S, ∀ exec : ℕ → Multiset Q,
    exec 0 = C → P.IsExecution exec → P.IsFair exec → ∃ k : ℕ, P.IsStable (exec k) (φ C)

/-- Definitional unfolding of `PopulationProtocol.ComputesOn`. -/
theorem computesOn_def (P : PopulationProtocol Q) (S : Set (Multiset Q))
    (φ : Multiset Q → Bool) :
    P.ComputesOn S φ =
      (∀ C ∈ S, ∀ exec : ℕ → Multiset Q,
        exec 0 = C → P.IsExecution exec → P.IsFair exec → ∃ k : ℕ, P.IsStable (exec k) (φ C)) :=
  rfl

/-- Characterization of `PopulationProtocol.ComputesOn`. -/
theorem computesOn_iff (P : PopulationProtocol Q) (S : Set (Multiset Q))
    (φ : Multiset Q → Bool) :
    P.ComputesOn S φ ↔
      ∀ C ∈ S, ∀ exec : ℕ → Multiset Q,
        exec 0 = C → P.IsExecution exec → P.IsFair exec → ∃ k : ℕ, P.IsStable (exec k) (φ C) :=
  Iff.rfl

/-- Monotonicity of `PopulationProtocol.ComputesOn` with respect to shrinking the domain `S`. -/
theorem ComputesOn.mono {P : PopulationProtocol Q} {S₁ S₂ : Set (Multiset Q)}
    {φ : Multiset Q → Bool} (hsub : S₁ ⊆ S₂) (h : P.ComputesOn S₂ φ) :
    P.ComputesOn S₁ φ :=
  fun C hC ↦ h C (hsub hC)

/-- Protocol `P` stably computes `φ : Multiset Q → Bool` if it computes `φ` on all nonempty
configurations supported in `P.initStates`. -/
def Computes (P : PopulationProtocol Q) (φ : Multiset Q → Bool) : Prop :=
  P.ComputesOn {C : Multiset Q | C ≠ 0 ∧ ∀ q ∈ C, q ∈ P.initStates} φ

/-- Definitional unfolding of `PopulationProtocol.Computes`. -/
theorem computes_def (P : PopulationProtocol Q) (φ : Multiset Q → Bool) :
    P.Computes φ =
      P.ComputesOn {C : Multiset Q | C ≠ 0 ∧ ∀ q ∈ C, q ∈ P.initStates} φ := rfl

/-- Characterization of `PopulationProtocol.Computes`. -/
theorem computes_iff (P : PopulationProtocol Q) (φ : Multiset Q → Bool) :
    P.Computes φ ↔
      P.ComputesOn {C : Multiset Q | C ≠ 0 ∧ ∀ q ∈ C, q ∈ P.initStates} φ := Iff.rfl

end OutcomesStabilityAndComputation

section FairnessConvergence

variable {Q : Type*}

private theorem finite_setOf_card_eq [Finite Q] (n : ℕ) :
    {C : Multiset Q | C.card = n}.Finite := by
  have himg : (Sym.toMultiset '' (Set.univ : Set (Sym Q n))) = {C : Multiset Q | C.card = n} := by
    ext C
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, _, rfl⟩
      exact s.property
    · intro hcard
      exact ⟨⟨C, hcard⟩, Set.mem_univ _, rfl⟩
  rw [← himg]
  exact Set.finite_univ.image Sym.toMultiset

private theorem finite_reachable [Finite Q] (P : PopulationProtocol Q) (C₀ : Multiset Q) :
    {C : Multiset Q | P.Reachable C₀ C}.Finite := by
  refine (finite_setOf_card_eq (Q := Q) C₀.card).subset ?_
  intro C hreach
  exact hreach.card_eq.symm

/-- **Fairness Convergence Theorem**: over a finite state space `Q`, if `T : Set (Multiset Q)` is
step-closed and every configuration reachable from `C₀` can reach some member of `T`, then every
fair execution starting at `C₀` enters `T` at some step `k` and remains in `T` at all steps
`m ≥ k`. -/
theorem exists_mem_of_isFair_of_invariant_of_reachable [Finite Q]
    (P : PopulationProtocol Q) (T : Set (Multiset Q)) (C₀ : Multiset Q)
    (exec : ℕ → Multiset Q)
    (hclosed : ∀ C ∈ T, ∀ D : Multiset Q, P.Step C D → D ∈ T)
    (hreach : ∀ C : Multiset Q, P.Reachable C₀ C → ∃ D ∈ T, P.Reachable C D)
    (hexec₀ : exec 0 = C₀) (hexec : P.IsExecution exec) (hfair : P.IsFair exec) :
    ∃ k : ℕ, ∀ m ≥ k, exec m ∈ T := by
  let S : Set (Multiset Q) := {C : Multiset Q | P.Reachable C₀ C}
  have hSfin : S.Finite := finite_reachable P C₀
  have hSTfin : (S ∩ T).Finite := hSfin.subset Set.inter_subset_left
  have hcov : (Set.univ : Set ℕ) ⊆ ⋃ D ∈ S ∩ T, {i : ℕ | P.Reachable (exec i) D} := by
    intro i _
    have hCi : P.Reachable C₀ (exec i) := hexec₀ ▸ hexec.reachable_of_le (Nat.zero_le i)
    obtain ⟨D, hDT, hCD⟩ := hreach (exec i) hCi
    exact Set.mem_iUnion₂.mpr ⟨D, ⟨hCi.trans hCD, hDT⟩, hCD⟩
  have hexistsD : ∃ D ∈ S ∩ T, {i : ℕ | P.Reachable (exec i) D}.Infinite := by
    by_contra hnot
    push Not at hnot
    have hfinUnion : (⋃ D ∈ S ∩ T, {i : ℕ | P.Reachable (exec i) D}).Finite :=
      Set.Finite.biUnion' hSTfin fun D hD ↦ hnot D hD
    exact Set.infinite_univ (hfinUnion.subset hcov)
  obtain ⟨D, ⟨_, hDT⟩, hDinf⟩ := hexistsD
  obtain ⟨k, hk⟩ := (hfair D hDinf).nonempty
  have hkT : exec k ∈ T := by
    change exec k = D at hk
    rwa [hk]
  exact ⟨k, fun m hm ↦ reachable_mem_of_step_closed hclosed hkT (hexec.reachable_of_le hm)⟩

/-- **Invariant Target Criterion** for `PopulationProtocol.ComputesOn`: over a finite state space
`Q`, to prove `P.ComputesOn S φ`, it suffices to exhibit for each `C₀ ∈ S` a step-closed target set
`T C₀` of `φ C₀`-consensus configurations reachable from every configuration reachable from `C₀`. -/
theorem computesOn_of_invariant_target [Finite Q]
    (P : PopulationProtocol Q) (S : Set (Multiset Q)) (φ : Multiset Q → Bool)
    (T : Multiset Q → Set (Multiset Q))
    (hclosed : ∀ C₀ ∈ S, ∀ C ∈ T C₀, ∀ D : Multiset Q, P.Step C D → D ∈ T C₀)
    (hreach : ∀ C₀ ∈ S, ∀ C : Multiset Q, P.Reachable C₀ C → ∃ D ∈ T C₀, P.Reachable C D)
    (hout : ∀ C₀ ∈ S, ∀ C ∈ T C₀, P.HasOutcome C (φ C₀)) :
    P.ComputesOn S φ := by
  intro C₀ hC₀ exec hexec₀ hexec hfair
  obtain ⟨k, hk⟩ := exists_mem_of_isFair_of_invariant_of_reachable P (T C₀) C₀ exec
    (hclosed C₀ hC₀) (hreach C₀ hC₀) hexec₀ hexec hfair
  have hstab := isStable_of_invariant (hclosed C₀ hC₀) (hout C₀ hC₀)
  exact ⟨k, hstab (exec k) (hk k le_rfl)⟩

/-- **Invariant Target Criterion** for `PopulationProtocol.Computes`: specialization of
`PopulationProtocol.computesOn_of_invariant_target` to nonempty configurations supported in
`P.initStates`. -/
theorem computes_of_invariant_target [Finite Q]
    (P : PopulationProtocol Q) (φ : Multiset Q → Bool)
    (T : Multiset Q → Set (Multiset Q))
    (hclosed : ∀ C₀, C₀ ≠ 0 → (∀ q ∈ C₀, q ∈ P.initStates) →
      ∀ C ∈ T C₀, ∀ D : Multiset Q, P.Step C D → D ∈ T C₀)
    (hreach : ∀ C₀, C₀ ≠ 0 → (∀ q ∈ C₀, q ∈ P.initStates) →
      ∀ C : Multiset Q, P.Reachable C₀ C → ∃ D ∈ T C₀, P.Reachable C D)
    (hout : ∀ C₀, C₀ ≠ 0 → (∀ q ∈ C₀, q ∈ P.initStates) →
      ∀ C ∈ T C₀, P.HasOutcome C (φ C₀)) :
    P.Computes φ :=
  computesOn_of_invariant_target P {C : Multiset Q | C ≠ 0 ∧ ∀ q ∈ C, q ∈ P.initStates} φ T
    (fun C₀ ⟨hne, hinit⟩ ↦ hclosed C₀ hne hinit)
    (fun C₀ ⟨hne, hinit⟩ ↦ hreach C₀ hne hinit)
    (fun C₀ ⟨hne, hinit⟩ ↦ hout C₀ hne hinit)

private theorem reachable_exists_path {P : PopulationProtocol Q} {C D : Multiset Q}
    (h : P.Reachable C D) :
    ∃ (n : ℕ) (f : ℕ → Multiset Q),
      f 0 = C ∧ f n = D ∧ ∀ i < n, P.Step (f i) (f (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ ↦ C, rfl, rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | @tail E F _ hEF ih =>
    rcases ih with ⟨n, f, hf0, hfn, hfstep⟩
    refine ⟨n + 1, fun i ↦ if i ≤ n then f i else F, by simp [hf0], by simp, fun i hi ↦ ?_⟩
    by_cases hin : i < n
    · have hi1 : i + 1 ≤ n := hin
      simp [hin.le, hi1, hfstep i hin]
    · have heq : i = n := by omega
      subst heq
      simp [hfn, hEF]

private theorem exists_bscc_of_finite [Finite Q] (P : PopulationProtocol Q) (C₀ : Multiset Q) :
    ∃ B : Multiset Q,
      P.Reachable C₀ B ∧ ∀ D : Multiset Q, P.Reachable B D → P.Reachable D B := by
  classical
  let cardReach (C : Multiset Q) : ℕ := (finite_reachable P C).toFinset.card
  have hex : ∃ n : ℕ, ∃ B : Multiset Q, P.Reachable C₀ B ∧ cardReach B = n :=
    ⟨cardReach C₀, C₀, Reachable.refl P C₀, rfl⟩
  obtain ⟨B, hC₀B, hBm⟩ := Nat.find_spec hex
  refine ⟨B, hC₀B, fun D hBD ↦ ?_⟩
  have hsub : (finite_reachable P D).toFinset ⊆ (finite_reachable P B).toFinset := by
    intro E hE
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hE ⊢
    exact hBD.trans hE
  have hcard : cardReach B ≤ cardReach D := by
    rw [hBm]
    exact Nat.find_min' hex ⟨D, hC₀B.trans hBD, rfl⟩
  have heq : (finite_reachable P D).toFinset = (finite_reachable P B).toFinset :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hBmem : B ∈ (finite_reachable P B).toFinset := by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact Reachable.refl P B
  rw [← heq, Set.Finite.mem_toFinset] at hBmem
  exact hBmem

private theorem bscc_pos_path {P : PopulationProtocol Q} {B X Y : Multiset Q}
    (hbscc : ∀ D : Multiset Q, P.Reachable B D → P.Reachable D B)
    (hnonterm : ¬ P.IsTerminal B) (hBX : P.Reachable B X) (hBY : P.Reachable B Y) :
    ∃ (n : ℕ) (f : ℕ → Multiset Q),
      0 < n ∧ f 0 = X ∧ f n = Y ∧ ∀ i < n, P.Step (f i) (f (i + 1)) := by
  have hXB : P.Reachable X B := hbscc X hBX
  have hexB' : ∃ B', P.Step B B' := by
    by_contra hnot
    push Not at hnot
    exact hnonterm hnot
  obtain ⟨B', hBB'⟩ := hexB'
  have hB'Y : P.Reachable B' Y := (hbscc B' hBB'.reachable).trans hBY
  obtain ⟨n₁, f₁, hf10, hf1n, hf1s⟩ := reachable_exists_path hXB
  obtain ⟨n₂, f₂, hf20, hf2n, hf2s⟩ := reachable_exists_path hB'Y
  let f : ℕ → Multiset Q := fun i ↦
    if i ≤ n₁ then f₁ i else f₂ (i - (n₁ + 1))
  refine ⟨n₁ + 1 + n₂, f, by omega, ?_, ?_, fun i hi ↦ ?_⟩
  · simp [f, hf10]
  · have hnot : ¬ n₁ + 1 + n₂ ≤ n₁ := by omega
    simp [f, hnot, hf2n]
  · by_cases hi1 : i < n₁
    · have hi2 : i + 1 ≤ n₁ := hi1
      simp only [f, hi1.le, hi2, ↓reduceIte]
      exact hf1s i hi1
    · by_cases hiEq : i = n₁
      · subst hiEq
        simp [f, hf1n, hf20, hBB']
      · have hgt : n₁ + 1 ≤ i := by omega
        have hgt' : ¬ i ≤ n₁ := by omega
        have hgt1 : ¬ i + 1 ≤ n₁ := by omega
        have hsub : i + 1 - (n₁ + 1) = (i - (n₁ + 1)) + 1 := by omega
        simp only [f, hgt', hgt1, ↓reduceIte, hsub]
        exact hf2s (i - (n₁ + 1)) (by omega)

private theorem exists_fair_of_bscc [Finite Q] (P : PopulationProtocol Q) (B : Multiset Q)
    (hbscc : ∀ D : Multiset Q, P.Reachable B D → P.Reachable D B)
    (hnonterm : ¬ P.IsTerminal B) :
    ∃ exec : ℕ → Multiset Q, exec 0 = B ∧ P.IsExecution exec ∧ P.IsFair exec := by
  classical
  let S : Finset (Multiset Q) := (finite_reachable P B).toFinset
  let L : List (Multiset Q) := S.toList
  have hBS : B ∈ S := by simp [S]
  have hLpos : 0 < L.length := List.length_pos_of_mem (Finset.mem_toList.mpr hBS)
  let tour : ℕ → Multiset Q := fun k ↦ match k with
    | 0 => B
    | k + 1 => L[k % L.length]'(Nat.mod_lt k hLpos)
  have htourS : ∀ k : ℕ, P.Reachable B (tour k) := by
    intro k
    cases k with
    | zero => exact Reachable.refl P B
    | succ k =>
      have hmem : L[k % L.length]'(Nat.mod_lt k hLpos) ∈ L := List.getElem_mem _
      have hmemS : tour (k + 1) ∈ S := Finset.mem_toList.mp hmem
      simpa [S] using hmemS
  have hseg : ∀ k : ℕ, ∃ (n : ℕ) (f : ℕ → Multiset Q),
      0 < n ∧ f 0 = tour k ∧ f n = tour (k + 1) ∧ ∀ i < n, P.Step (f i) (f (i + 1)) :=
    fun k ↦ bscc_pos_path hbscc hnonterm (htourS k) (htourS (k + 1))
  let len (k : ℕ) : ℕ := (hseg k).choose
  let seg (k : ℕ) : ℕ → Multiset Q := (hseg k).choose_spec.choose
  have hlen_pos : ∀ k : ℕ, 0 < len k := fun k ↦ (hseg k).choose_spec.choose_spec.1
  have hseg0 : ∀ k : ℕ, seg k 0 = tour k := fun k ↦ (hseg k).choose_spec.choose_spec.2.1
  have hsegn : ∀ k : ℕ, seg k (len k) = tour (k + 1) :=
    fun k ↦ (hseg k).choose_spec.choose_spec.2.2.1
  have hsegs : ∀ k i : ℕ, i < len k → P.Step (seg k i) (seg k (i + 1)) :=
    fun k ↦ (hseg k).choose_spec.choose_spec.2.2.2
  let State := Σ k : ℕ, Fin (len k)
  let advance : State → State := fun p ↦
    if h : p.2.val + 1 < len p.1 then ⟨p.1, ⟨p.2.val + 1, h⟩⟩
    else ⟨p.1 + 1, ⟨0, hlen_pos (p.1 + 1)⟩⟩
  let st : ℕ → State := fun i ↦ advance^[i] ⟨0, ⟨0, hlen_pos 0⟩⟩
  let exec : ℕ → Multiset Q := fun i ↦ seg (st i).1 (st i).2.val
  have hexec0 : exec 0 = B := by simp [exec, st, hseg0, tour]
  have hexecStep : ∀ i : ℕ, P.Step (exec i) (exec (i + 1)) := by
    intro i
    change P.Step (seg (st i).1 (st i).2.val) (seg (st (i + 1)).1 (st (i + 1)).2.val)
    have hst : st (i + 1) = advance (st i) := Function.iterate_succ_apply' advance i _
    rw [hst]
    by_cases hlt : (st i).2.val + 1 < len (st i).1
    · have hadv : advance (st i) = ⟨(st i).1, ⟨(st i).2.val + 1, hlt⟩⟩ := by
        simp [advance, hlt]
      rw [hadv]
      exact hsegs (st i).1 (st i).2.val (st i).2.isLt
    · have hadv : advance (st i) = ⟨(st i).1 + 1, ⟨0, hlen_pos ((st i).1 + 1)⟩⟩ := by
        simp [advance, hlt]
      rw [hadv]
      have h1 := hsegs (st i).1 (st i).2.val (st i).2.isLt
      have heq : (st i).2.val + 1 = len (st i).1 := by
        have hbd := (st i).2.isLt
        omega
      simpa [heq, hsegn, hseg0] using h1
  have hfst_le : ∀ i : ℕ, (st i).1 ≤ i := by
    intro i
    induction i with
    | zero => simp [st]
    | succ i ih =>
      have hst : st (i + 1) = advance (st i) := Function.iterate_succ_apply' advance i _
      rw [hst]
      by_cases hlt : (st i).2.val + 1 < len (st i).1
      · have hadv : advance (st i) = ⟨(st i).1, ⟨(st i).2.val + 1, hlt⟩⟩ := by
          simp [advance, hlt]
        rw [hadv]
        exact Nat.le_trans ih (Nat.le_succ i)
      · have hadv : advance (st i) = ⟨(st i).1 + 1, ⟨0, hlen_pos ((st i).1 + 1)⟩⟩ := by
          simp [advance, hlt]
        rw [hadv]
        exact Nat.succ_le_succ ih
  have hvisit_zero : ∀ k : ℕ, ∃ i : ℕ, st i = ⟨k, ⟨0, hlen_pos k⟩⟩ := by
    intro k
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨i₀, hi₀⟩ := ih
      have hadv : ∀ r ≤ len k, ∀ (h0 : 0 < len k),
          advance^[r] ⟨k, ⟨0, h0⟩⟩ =
            if h : r < len k then ⟨k, ⟨r, h⟩⟩ else ⟨k + 1, ⟨0, hlen_pos (k + 1)⟩⟩ := by
        intro r hr h0
        induction r with
        | zero => simp [h0]
        | succ r ihr =>
          have hr' : r < len k := by omega
          rw [Function.iterate_succ_apply', ihr hr'.le]
          simp only [hr', ↓reduceDIte]
          by_cases hlt : r + 1 < len k
          · have h1 : advance ⟨k, ⟨r, hr'⟩⟩ = ⟨k, ⟨r + 1, hlt⟩⟩ := by simp [advance, hlt]
            simp [h1, hlt]
          · have h1 : advance ⟨k, ⟨r, hr'⟩⟩ = ⟨k + 1, ⟨0, hlen_pos (k + 1)⟩⟩ := by
              simp [advance, hlt]
            simp [h1, hlt]
      refine ⟨i₀ + len k, ?_⟩
      change advance^[i₀ + len k] ⟨0, ⟨0, hlen_pos 0⟩⟩ = _
      rw [add_comm, Function.iterate_add_apply]
      change advance^[len k] (st i₀) = _
      rw [hi₀, hadv (len k) le_rfl (hlen_pos k)]
      simp
  refine ⟨exec, hexec0, fun i ↦ Or.inl (hexecStep i), fun D hinf ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hinf.nonempty
  have hBi₀ : P.Reachable B (exec i₀) := hexec0 ▸
    IsExecution.reachable_of_le (P := P) (exec := exec) (fun j ↦ Or.inl (hexecStep j))
      (Nat.zero_le i₀)
  have hBD : P.Reachable B D := hBi₀.trans hi₀
  have hDL : D ∈ L := Finset.mem_toList.mpr (by simpa [S] using hBD)
  obtain ⟨idx, hidx, hLidx⟩ := List.getElem_of_mem hDL
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨N, hN⟩
  let k : ℕ := (N + 1) * L.length + idx
  have hmod : k % L.length = idx := by
    simp only [k, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hidx]
  obtain ⟨i, hi⟩ := hvisit_zero (k + 1)
  have hk_le : k + 1 ≤ i := by
    have hle := hfst_le i
    rw [hi] at hle
    exact hle
  have hNlt : N < i := by
    have h1 : N + 1 ≤ (N + 1) * L.length := Nat.le_mul_of_pos_right _ hLpos
    omega
  have hexec_eq : exec i = D := by
    dsimp only [exec]
    rw [hi]
    simp only [hseg0, tour, hmod, hLidx]
  exact absurd (hN hexec_eq) (Nat.not_le_of_gt hNlt)

/-- Over a finite state space `Q`, every configuration `C₀` admits at least one globally fair
execution starting at `C₀`. -/
theorem exists_isFair_isExecution_of_finite [Finite Q] (P : PopulationProtocol Q)
    (C₀ : Multiset Q) :
    ∃ exec : ℕ → Multiset Q, exec 0 = C₀ ∧ P.IsExecution exec ∧ P.IsFair exec := by
  obtain ⟨B, hC₀B, hbscc⟩ := exists_bscc_of_finite P C₀
  obtain ⟨n₀, f₀, hf0, hfn₀, hf0s⟩ := reachable_exists_path hC₀B
  have htail : ∃ tail : ℕ → Multiset Q, tail 0 = B ∧ P.IsExecution tail ∧ P.IsFair tail := by
    by_cases hterm : P.IsTerminal B
    · exact ⟨fun _ ↦ B, rfl, isExecution_const_of_isTerminal hterm,
        isFair_const_of_isTerminal hterm⟩
    · exact exists_fair_of_bscc P B hbscc hterm
  obtain ⟨tail, htail0, htailexec, htailfair⟩ := htail
  let exec : ℕ → Multiset Q := fun i ↦ if i < n₀ then f₀ i else tail (i - n₀)
  refine ⟨exec, ?_, fun i ↦ ?_, fun D hinf ↦ ?_⟩
  · by_cases hn₀ : 0 < n₀
    · simp [exec, hn₀, hf0]
    · have hz : n₀ = 0 := by omega
      subst hz
      simp [exec, htail0, ← hf0, hfn₀]
  · by_cases hi1 : i + 1 < n₀
    · have hi : i < n₀ := by omega
      simp only [exec, hi, hi1, ↓reduceIte]
      exact Or.inl (hf0s i hi)
    · by_cases hi : i < n₀
      · have heq : i + 1 = n₀ := by omega
        have hex0 : exec i = f₀ i := by simp [exec, hi]
        have hex1 : exec (i + 1) = f₀ (i + 1) := by simp [exec, heq, htail0, ← hfn₀]
        rw [hex0, hex1]
        exact Or.inl (hf0s i hi)
      · have hi1' : ¬ i + 1 < n₀ := by omega
        have hsub : i + 1 - n₀ = (i - n₀) + 1 := by omega
        simp only [exec, hi, hi1', ↓reduceIte, hsub]
        exact htailexec (i - n₀)
  · have hshift : {j : ℕ | P.Reachable (tail j) D}.Infinite := by
      have hsub : {i : ℕ | P.Reachable (exec i) D} ⊆
          (Finset.range n₀ : Set ℕ) ∪ (fun j ↦ j + n₀) '' {j : ℕ | P.Reachable (tail j) D} := by
        intro i hi
        by_cases hlt : i < n₀
        · exact Or.inl (Finset.mem_range.mpr hlt)
        · refine Or.inr ⟨i - n₀, ?_, by dsimp; omega⟩
          simpa [exec, hlt] using hi
      by_contra hfin
      rw [Set.not_infinite] at hfin
      have hunion : ((Finset.range n₀ : Set ℕ) ∪
          (fun j ↦ j + n₀) '' {j : ℕ | P.Reachable (tail j) D}).Finite :=
        (Finset.range n₀).finite_toSet.union (hfin.image _)
      exact hinf (hunion.subset hsub)
    refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨N, hN⟩
    have hinf_tail := htailfair D hshift
    have hex_gt : ∃ j : ℕ, tail j = D ∧ N < j := by
      by_contra hnot
      push Not at hnot
      exact hinf_tail ((Set.finite_le_nat N).subset fun j hj ↦ hnot j hj)
    obtain ⟨j, hjD, hjgt⟩ := hex_gt
    have hex_eq : exec (j + n₀) = D := by
      have hge : ¬ j + n₀ < n₀ := by omega
      simpa [exec, hge] using hjD
    exact absurd (hN hex_eq) (Nat.not_le_of_gt (by omega))

end FairnessConvergence

section ConcreteWitnesses

/-- Two-state OR-broadcast population protocol over `Bool`: all states are initial, every agent
outputs its own Boolean state, and any interaction between `true` and `false` sets both agents to
`true`. -/
def orProtocol : PopulationProtocol Bool where
  initStates := Set.univ
  trans := {((true, false), (true, true)), ((false, true), (true, true))}
  out := id

/-- Two-state no-op population protocol over `Bool` with empty transition relation (`trans = ∅`),
separating active broadcast protocols from trivial non-interacting protocols. -/
def noopProtocol : PopulationProtocol Bool where
  initStates := Set.univ
  trans := ∅
  out := id

/-- Initial states of `PopulationProtocol.orProtocol`. -/
@[simp, grind =]
theorem orProtocol_initStates : orProtocol.initStates = Set.univ := rfl

/-- Transition relation of `PopulationProtocol.orProtocol`. -/
@[simp, grind =]
theorem orProtocol_trans :
    orProtocol.trans = {((true, false), (true, true)), ((false, true), (true, true))} := rfl

/-- Output map of `PopulationProtocol.orProtocol`. -/
@[simp, grind =]
theorem orProtocol_out (b : Bool) : orProtocol.out b = b := rfl

/-- Initial states of `PopulationProtocol.noopProtocol`. -/
@[simp, grind =]
theorem noopProtocol_initStates : noopProtocol.initStates = Set.univ := rfl

/-- Transition relation of `PopulationProtocol.noopProtocol`. -/
@[simp, grind =]
theorem noopProtocol_trans : noopProtocol.trans = ∅ := rfl

/-- Output map of `PopulationProtocol.noopProtocol`. -/
@[simp, grind =]
theorem noopProtocol_out (b : Bool) : noopProtocol.out b = b := rfl

private def twoStateOr {Q : Type*} [DecidableEq Q] (q₀ q₁ : Q) : PopulationProtocol Q where
  initStates := {q₀, q₁}
  trans := {((q₁, q₀), (q₁, q₁)), ((q₀, q₁), (q₁, q₁))}
  out := fun q ↦ decide (q = q₁)

private theorem twoStateOr_step_iff {Q : Type*} [DecidableEq Q] (q₀ q₁ : Q)
    (C D : Multiset Q) :
    (twoStateOr q₀ q₁).Step C D ↔ ∃ R : Multiset Q, C = R + {q₁, q₀} ∧ D = R + {q₁, q₁} := by
  rw [step_iff]
  constructor
  · rintro ⟨p, q, p', q', htr, R, rfl, rfl⟩
    simp only [twoStateOr, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at htr
    rcases htr with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨R, rfl, rfl⟩
    · exact ⟨R, by rw [Multiset.pair_comm], rfl⟩
  · rintro ⟨R, rfl, rfl⟩
    exact ⟨q₁, q₀, q₁, q₁, by simp [twoStateOr], R, rfl, rfl⟩

private theorem twoStateOr_mem_reach {Q : Type*} [DecidableEq Q] {q₀ q₁ : Q}
    {C D : Multiset Q} (hreach : (twoStateOr q₀ q₁).Reachable C D) (h1 : q₁ ∈ C) : q₁ ∈ D := by
  induction hreach with
  | refl => exact h1
  | tail _ hstep _ =>
    rcases (twoStateOr_step_iff q₀ q₁ _ _).mp hstep with ⟨R, _, rfl⟩
    simp

private theorem twoStateOr_init_reach {Q : Type*} [DecidableEq Q] {q₀ q₁ : Q}
    {C D : Multiset Q} (hreach : (twoStateOr q₀ q₁).Reachable C D)
    (hC : ∀ q ∈ C, q ∈ ({q₀, q₁} : Set Q)) : ∀ q ∈ D, q ∈ ({q₀, q₁} : Set Q) := by
  induction hreach with
  | refl => exact hC
  | tail _ hstep ih =>
    rcases (twoStateOr_step_iff q₀ q₁ _ _).mp hstep with ⟨R, hCR, rfl⟩
    intro q hq
    simp only [Multiset.mem_add] at hq
    rcases hq with hR | hpair
    · exact ih q (hCR ▸ Multiset.mem_add.mpr (Or.inl hR))
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hpair
      rcases hpair with rfl | rfl <;> exact Or.inr rfl

private theorem twoStateOr_reach_all_one {Q : Type*} [DecidableEq Q] {q₀ q₁ : Q}
    (hne : q₀ ≠ q₁) :
    ∀ n : ℕ, ∀ C : Multiset Q,
      C.count q₀ = n → q₁ ∈ C → (∀ q ∈ C, q ∈ ({q₀, q₁} : Set Q)) →
      ∃ D : Multiset Q, (D ≠ 0 ∧ ∀ q ∈ D, q = q₁) ∧ (twoStateOr q₀ q₁).Reachable C D := by
  intro n
  induction n with
  | zero =>
    intro C hcnt hq1 hCinit
    have hCne : C ≠ 0 := fun h ↦ by simp [h] at hq1
    refine ⟨C, ⟨hCne, fun q hq ↦ ?_⟩, Reachable.refl _ _⟩
    rcases hCinit q hq with rfl | rfl
    · exact absurd (Multiset.count_pos.mpr hq) (by omega)
    · rfl
  | succ k ih =>
    intro C hcnt hq1 hCinit
    have hq0 : q₀ ∈ C := Multiset.count_pos.mp (by omega)
    let R : Multiset Q := (C.erase q₁).erase q₀
    have h01 : q₀ ∈ C.erase q₁ := (Multiset.mem_erase_of_ne hne).mpr hq0
    have hCeq : C = R + {q₁, q₀} := by
      have ha : C = q₁ ::ₘ C.erase q₁ := (Multiset.cons_erase hq1).symm
      have hb : C.erase q₁ = q₀ ::ₘ R := (Multiset.cons_erase h01).symm
      rw [ha, hb]
      change q₁ ::ₘ q₀ ::ₘ R = R + (q₁ ::ₘ q₀ ::ₘ 0)
      rw [Multiset.add_comm R, Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]
    let C' : Multiset Q := R + {q₁, q₁}
    have hstep : (twoStateOr q₀ q₁).Step C C' := (twoStateOr_step_iff q₀ q₁ C C').mpr ⟨R, hCeq, rfl⟩
    have hcnt' : C'.count q₀ = k := by
      have hA : C.count q₀ = (R + {q₁, q₀}).count q₀ := congrArg (·.count q₀) hCeq
      have h10 : ({q₁, q₀} : Multiset Q).count q₀ = 1 := by
        change (q₁ ::ₘ q₀ ::ₘ 0).count q₀ = 1
        simp [hne]
      rw [Multiset.count_add, h10] at hA
      have hB : C'.count q₀ = R.count q₀ := by simp [C', hne]
      omega
    have hq1' : q₁ ∈ C' := by simp [C']
    have hC'init : ∀ q ∈ C', q ∈ ({q₀, q₁} : Set Q) :=
      twoStateOr_init_reach hstep.reachable hCinit
    obtain ⟨D, hD, hCD⟩ := ih C' hcnt' hq1' hC'init
    exact ⟨D, hD, hstep.reachable.trans hCD⟩

private theorem twoStateOr_computes {Q : Type*} [Finite Q] [DecidableEq Q]
    {q₀ q₁ : Q} (hne : q₀ ≠ q₁) :
    (twoStateOr q₀ q₁).Computes (fun C ↦ decide (q₁ ∈ C)) := by
  let P := twoStateOr q₀ q₁
  let φ : Multiset Q → Bool := fun C ↦ decide (q₁ ∈ C)
  let T : Multiset Q → Set (Multiset Q) :=
    fun C₀ ↦ {C : Multiset Q | C ≠ 0 ∧ ∀ q ∈ C, decide (q = q₁) = φ C₀ ∧ q ∈ ({q₀, q₁} : Set Q)}
  refine computes_of_invariant_target P φ T ?_ ?_ ?_
  · intro C₀ _ _ C ⟨_, hC⟩ D hstep
    rcases (twoStateOr_step_iff q₀ q₁ C D).mp hstep with ⟨R, rfl, _⟩
    have h1 := (hC q₁ (by simp)).1
    have h0 := (hC q₀ (by simp)).1
    simp only [decide_true] at h1
    rw [← h1] at h0
    have h0' : q₀ = q₁ := by simpa using h0
    exact absurd h0' hne
  · intro C₀ hC₀ne hC₀init C hreach
    have hC₀' : ∀ q ∈ C₀, q ∈ ({q₀, q₁} : Set Q) := hC₀init
    have hCinit : ∀ q ∈ C, q ∈ ({q₀, q₁} : Set Q) := twoStateOr_init_reach hreach hC₀'
    by_cases h1 : q₁ ∈ C₀
    · have h1C : q₁ ∈ C := twoStateOr_mem_reach hreach h1
      obtain ⟨D, ⟨hDne, hDall⟩, hCD⟩ :=
        twoStateOr_reach_all_one hne (C.count q₀) C rfl h1C hCinit
      refine ⟨D, ⟨hDne, fun q hq ↦ ?_⟩, hCD⟩
      have hqq1 : q = q₁ := hDall q hq
      subst hqq1
      exact ⟨by simp [φ, h1], Or.inr rfl⟩
    · have hC₀all : ∀ q ∈ C₀, q = q₀ := by
        intro q hq
        rcases hC₀' q hq with rfl | rfl
        · rfl
        · exact absurd hq h1
      have hterm : P.IsTerminal C₀ := by
        intro D hstep
        rcases (twoStateOr_step_iff q₀ q₁ C₀ D).mp hstep with ⟨R, hC₀R, _⟩
        have hq1in : q₁ ∈ C₀ := hC₀R ▸ by simp
        exact h1 hq1in
      have hCeq : C = C₀ := hterm.reachable_eq hreach
      subst hCeq
      refine ⟨C, ⟨hC₀ne, fun q hq ↦ ?_⟩, Reachable.refl _ _⟩
      have hqq0 : q = q₀ := hC₀all q hq
      subst hqq0
      exact ⟨by simp [φ, h1, hne], Or.inl rfl⟩
  · intro C₀ _ _ C ⟨hCne, hCall⟩
    exact ⟨hCne, fun q hq ↦ (hCall q hq).1⟩

private theorem orProtocol_eq_twoStateOr : orProtocol = twoStateOr false true := by
  ext x
  · cases x <;> simp [twoStateOr]
  · simp [twoStateOr]
  · cases x <;> rfl

/-- **Positive Witness**: the two-state OR-broadcast protocol `orProtocol` stably computes the
existential OR predicate `fun C ↦ decide (true ∈ C)`. -/
theorem orProtocol_computes :
    orProtocol.Computes (fun C ↦ decide (true ∈ C)) := by
  rw [orProtocol_eq_twoStateOr]
  exact twoStateOr_computes (by decide)

/-- Witness showing `orProtocol` executes a genuine non-stuttering transition on `{true, false}`. -/
theorem orProtocol_step_witness :
    orProtocol.Step ({true, false} : Multiset Bool) ({true, true} : Multiset Bool) := by
  rw [orProtocol_eq_twoStateOr, twoStateOr_step_iff]
  exact ⟨0, by simp, by simp⟩

/-- Witness showing `{true, false}` is not yet stable under `orProtocol` (neither outcome holds
initially), demonstrating genuine convergence from an undecided configuration. -/
theorem orProtocol_not_isStable_pair :
    ¬ orProtocol.IsStable ({true, false} : Multiset Bool) true ∧
      ¬ orProtocol.IsStable ({true, false} : Multiset Bool) false := by
  constructor
  · rintro ⟨⟨_, hall⟩, _⟩
    have hf := hall false (by simp)
    cases hf
  · rintro ⟨⟨_, hall⟩, _⟩
    have ht := hall true (by simp)
    cases ht

/-- Every configuration is terminal in the no-op protocol `noopProtocol`. -/
@[simp]
theorem noopProtocol_isTerminal (C : Multiset Bool) : noopProtocol.IsTerminal C := by
  rintro D ⟨p, q, p', q', htr, _⟩
  simp at htr

/-- **Negative Witness**: the two-state no-op protocol `noopProtocol` fails to compute the
existential OR predicate `fun C ↦ decide (true ∈ C)`. -/
theorem not_noopProtocol_computes_or :
    ¬ noopProtocol.Computes (fun C ↦ decide (true ∈ C)) := by
  intro hcomp
  let C₀ : Multiset Bool := {true, false}
  have hmem : C₀ ∈ {C : Multiset Bool | C ≠ 0 ∧ ∀ q ∈ C, q ∈ noopProtocol.initStates} :=
    ⟨by simp [C₀], fun q _ ↦ by simp⟩
  have hterm : noopProtocol.IsTerminal C₀ := noopProtocol_isTerminal C₀
  obtain ⟨k, hk⟩ := hcomp C₀ hmem (fun _ ↦ C₀) rfl
    (isExecution_const_of_isTerminal hterm) (isFair_const_of_isTerminal hterm)
  have hf : false ∈ C₀ := by simp [C₀]
  have hcontra := hk.hasOutcome.2 false hf
  have hval : noopProtocol.out false = false := rfl
  have hor : decide (true ∈ C₀) = true := by simp [C₀]
  change noopProtocol.out false = decide (true ∈ C₀) at hcontra
  rw [hval, hor] at hcontra
  cases hcontra

/-- **General Positive Witness**: over any finite nontrivial state type `Q`, there exists a
population protocol `P` stably computing a non-constant Boolean predicate `φ` (attaining both
`true` and `false` on valid initial configurations). -/
theorem exists_computes_nonconst_of_finite_nontrivial (Q : Type*) [Finite Q] [Nontrivial Q] :
    ∃ (P : PopulationProtocol Q) (φ : Multiset Q → Bool),
      P.Computes φ ∧
      ∃ C₁ C₂ : Multiset Q,
        C₁ ≠ 0 ∧ (∀ q ∈ C₁, q ∈ P.initStates) ∧
        C₂ ≠ 0 ∧ (∀ q ∈ C₂, q ∈ P.initStates) ∧
        φ C₁ = true ∧ φ C₂ = false := by
  classical
  obtain ⟨q₀, q₁, hne⟩ := exists_pair_ne Q
  let P := twoStateOr q₀ q₁
  let φ : Multiset Q → Bool := fun C ↦ decide (q₁ ∈ C)
  refine ⟨P, φ, twoStateOr_computes hne, {q₁, q₀}, {q₀}, by simp, ?_, by simp, ?_, ?_, ?_⟩
  · intro q hq
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp [P, twoStateOr]
  · intro q hq
    simp only [Multiset.mem_singleton] at hq
    subst hq
    simp [P, twoStateOr]
  · simp [φ]
  · simp [φ, hne.symm]

/-- **General Negative Witness**: over any nontrivial state type `Q`, there exist a protocol `P`
and a predicate `φ` such that `P` fails to compute `φ`. -/
theorem exists_not_computes_of_nontrivial (Q : Type*) [Nontrivial Q] :
    ∃ (P : PopulationProtocol Q) (φ : Multiset Q → Bool), ¬ P.Computes φ := by
  classical
  obtain ⟨q₀, q₁, hne⟩ := exists_pair_ne Q
  let P : PopulationProtocol Q :=
    { initStates := Set.univ
      trans := ∅
      out := fun q ↦ decide (q = q₁) }
  let φ : Multiset Q → Bool := fun C ↦ decide (q₁ ∈ C)
  refine ⟨P, φ, fun hcomp ↦ ?_⟩
  let C₀ : Multiset Q := {q₁, q₀}
  have hterm : P.IsTerminal C₀ := by
    rintro D ⟨p, q, p', q', htr, _⟩
    simp [P] at htr
  obtain ⟨k, hk⟩ := hcomp C₀ ⟨by simp [C₀], fun _ _ ↦ by simp [P]⟩ (fun _ ↦ C₀) rfl
    (isExecution_const_of_isTerminal hterm) (isFair_const_of_isTerminal hterm)
  have hcontra := hk.hasOutcome.2 q₀ (by simp [C₀])
  have hφ : φ C₀ = true := by simp [φ, C₀]
  rw [hφ] at hcontra
  simp [P, hne] at hcontra

end ConcreteWitnesses

end PopulationProtocol

end

