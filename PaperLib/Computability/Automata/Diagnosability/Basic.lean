module

public import Mathlib.Computability.EpsilonNFA
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.List.ReduceOption
import Mathlib.Tactic.FinCases

/-!
# Labeled Finite-State Automata, Diagnosability, and Co-Diagnosability

This module develops labeled finite-state automata (`LFSA`), labeled finite-state automata with
ε-transitions (`EpsLFSA`), observation projections and fault predicates over finite traces, and
centralized and decentralized diagnosability (co-diagnosability) notions under standard Lean
axioms:

- **Labeled finite-state automata (`LFSA`)**: state-transition systems `LFSA E X` without
  accepting-state restriction (all states accepting, yielding prefix-closed generated languages
  `LFSA.language`), determinism (`LFSA.IsDeterministic`), dead states (`LFSA.IsDeadState`),
  deadlock-freeness (`LFSA.IsDeadlockFree`), unobservable-divergence-freeness
  (`LFSA.IsDivergenceFree`), and alphabet/state equivalence reindexing (`LFSA.reindex`).
- **Labeled finite-state automata with ε-transitions (`EpsLFSA`)**: transition systems `EpsLFSA E X`
  with silent `none` transitions, embedding `LFSA.toEpsLFSA`, language invariance
  (`LFSA.language_toEpsLFSA`), and path characterization (`EpsLFSA.mem_language_iff_exists_path`).
- **Observation projection and fault predicates**: trace observation projection `obsProj`, fault
  occurrence `HasFault`, and fault-ending traces `EndsInFault`.
- **Diagnosability and co-diagnosability**: centralized diagnosability (`IsDiagnosable`),
  decentralized co-diagnosability (`IsCoDiagnosable`), and Qiu–Kumar co-diagnosability accounting
  for dead states (`IsQiuKumarCoDiagnosable`), together with single-agent equivalence
  (`isCoDiagnosable_one_iff`), bound monotonicity, reindexing invariance, equivalence under
  deadlock-freeness (`isCoDiagnosable_iff_isQiuKumarCoDiagnosable_of_isDeadlockFree`), and the
  dead-state self-loop completion (`LFSA.addDeadStateLoops`).
- **Finite `Fin`-indexed co-diagnosability instances**: computable finite carrier
  `FinCoDiagInstance`, its embedding `FinCoDiagInstance.toLFSA`, deadlock- and divergence-freeness
  (`FinCoDiagInstance.IsDeadlockFreeAndDivergenceFree`), decision-problem languages
  `coDiagnosableLanguage` and `deadlockDivergenceFreeCoDiagnosableLanguage`, and non-vacuity
  witnesses for both diagnosable and non-diagnosable automata.

## Main declarations

- `Diagnosability.LFSA`, `Diagnosability.LFSA.toNFA`, `Diagnosability.LFSA.language`,
  `Diagnosability.LFSA.IsDeterministic`, `Diagnosability.LFSA.IsDeadState`,
  `Diagnosability.LFSA.IsDeadlockFree`, `Diagnosability.LFSA.IsDivergenceFree`,
  `Diagnosability.LFSA.reindex`.
- `Diagnosability.EpsLFSA`, `Diagnosability.EpsLFSA.toEpsNFA`, `Diagnosability.EpsLFSA.language`,
  `Diagnosability.LFSA.toEpsLFSA`, `Diagnosability.LFSA.language_toEpsLFSA`,
  `Diagnosability.EpsLFSA.mem_language_iff_exists_path`.
- `Diagnosability.obsProj`, `Diagnosability.HasFault`, `Diagnosability.EndsInFault`,
  `Diagnosability.EndsInFault.hasFault`, `Diagnosability.EndsInFault.append_right`,
  `Diagnosability.hasFault_iff_exists_prefix_endsInFault`.
- `Diagnosability.IsDiagnosable`, `Diagnosability.IsCoDiagnosable`,
  `Diagnosability.IsQiuKumarCoDiagnosable`, `Diagnosability.isCoDiagnosable_one_iff`,
  `Diagnosability.IsDiagnosable.mono_bound`, `Diagnosability.IsCoDiagnosable.mono_bound`,
  `Diagnosability.IsCoDiagnosable.reindex`,
  `Diagnosability.IsQiuKumarCoDiagnosable.isCoDiagnosable`,
  `Diagnosability.isCoDiagnosable_iff_isQiuKumarCoDiagnosable_of_isDeadlockFree`,
  `Diagnosability.LFSA.addDeadStateLoops`,
  `Diagnosability.LFSA.isDeadlockFree_addDeadStateLoops`,
  `Diagnosability.LFSA.isCoDiagnable_addDeadStateLoops_iff`.
- `Diagnosability.FinCoDiagInstance`, `Diagnosability.FinCoDiagInstance.toLFSA`,
  `Diagnosability.FinCoDiagInstance.IsDeadlockFreeAndDivergenceFree`,
  `Diagnosability.coDiagnosableLanguage`,
  `Diagnosability.deadlockDivergenceFreeCoDiagnosableLanguage`.

## References

* Kuize Zhang, *A remark on diagnosability verification*, arXiv:2606.07701 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Diagnosability

universe u v u₁ u₂ v₁ v₂

/-! ### Labeled Finite-State Automata (`LFSA`) -/

/-- A labeled finite-state automaton (LFSA) over event alphabet `E` and state type `X`.
All states are treated as accepting, so the generated trace language is prefix-closed.
Finiteness of `X` and `E` is supplied explicitly when needed. -/
@[ext]
structure LFSA (E : Type u) (X : Type v) where
  /-- Nondeterministic transition relation mapping a state and event to successor states. -/
  step : X → E → Set X
  /-- Initial state of the automaton. -/
  init : X

namespace LFSA

section Core

variable {E : Type u} {X : Type v} (G : LFSA E X)

/-- Convert an `LFSA` into an `NFA` with singleton start state `{G.init}` and all states
accepting (`Set.univ`). -/
def toNFA : NFA E X where
  step := G.step
  start := {G.init}
  accept := Set.univ

@[simp]
lemma toNFA_step : G.toNFA.step = G.step := rfl

@[simp]
lemma toNFA_start : G.toNFA.start = {G.init} := rfl

@[simp]
lemma toNFA_accept : G.toNFA.accept = Set.univ := rfl

/-- The generated language of `G`, consisting of all finite traces executable from `G.init`. -/
def language : Set (List E) :=
  G.toNFA.accepts

/-- Definitional unfolding of `LFSA.language`. -/
lemma language_def : G.language = G.toNFA.accepts := rfl

lemma mem_language_iff_mem_accepts {w : List E} :
    w ∈ G.language ↔ w ∈ G.toNFA.accepts := Iff.rfl

lemma mem_language_iff_exists_eval {w : List E} :
    w ∈ G.language ↔ ∃ x : X, x ∈ G.toNFA.eval w := by
  rw [mem_language_iff_mem_accepts, NFA.mem_accepts]
  simp [NFA.eval]

@[simp, grind =]
lemma mem_language_iff_eval_nonempty {w : List E} :
    w ∈ G.language ↔ (G.toNFA.eval w).Nonempty := by
  rw [mem_language_iff_exists_eval, Set.nonempty_def]

lemma nil_mem_language : [] ∈ G.language := by
  rw [mem_language_iff_exists_eval]
  exact ⟨G.init, by simp⟩

lemma mem_language_of_append {w₁ w₂ : List E} (h : w₁ ++ w₂ ∈ G.language) :
    w₁ ∈ G.language := by
  rw [mem_language_iff_exists_eval] at h ⊢
  obtain ⟨x, hx⟩ := h
  rw [NFA.eval, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists] at hx
  obtain ⟨y, hy, _⟩ := hx
  exact ⟨y, hy⟩

lemma mem_language_of_prefix {w₁ w₂ : List E} (hpref : w₁ <+: w₂) (h : w₂ ∈ G.language) :
    w₁ ∈ G.language := by
  obtain ⟨t, rfl⟩ := hpref
  exact G.mem_language_of_append h

lemma mem_eval_iff_nonempty_path {x : X} {w : List E} :
    x ∈ G.toNFA.eval w ↔ Nonempty (G.toNFA.Path G.init x w) := by
  rw [NFA.eval, toNFA_start, NFA.mem_evalFrom_iff_nonempty_path]

lemma mem_language_iff_nonempty_path {w : List E} :
    w ∈ G.language ↔ ∃ x : X, Nonempty (G.toNFA.Path G.init x w) := by
  rw [mem_language_iff_mem_accepts, NFA.accepts_iff_exists_path]
  simp

/-- An `LFSA` is deterministic if every state and event has at most one successor state. -/
def IsDeterministic : Prop :=
  ∀ (x : X) (e : E), (G.step x e).Subsingleton

/-- Definitional unfolding of `LFSA.IsDeterministic`. -/
lemma isDeterministic_def :
    G.IsDeterministic = ∀ (x : X) (e : E), (G.step x e).Subsingleton := rfl

lemma isDeterministic_iff :
    G.IsDeterministic ↔
      ∀ (x : X) (e : E) {y₁ y₂ : X}, y₁ ∈ G.step x e → y₂ ∈ G.step x e → y₁ = y₂ :=
  ⟨fun h x e {y₁ y₂} h₁ h₂ => @h x e y₁ h₁ y₂ h₂, fun h x e _ h₁ _ h₂ => h x e h₁ h₂⟩

lemma IsDeterministic.evalFrom_subsingleton (hdet : G.IsDeterministic) {S : Set X}
    (hS : S.Subsingleton) (w : List E) : (G.toNFA.evalFrom S w).Subsingleton := by
  induction w generalizing S with
  | nil => simpa using hS
  | cons e w ih =>
    rw [NFA.evalFrom_cons]
    apply ih
    intro y₁ hy₁ y₂ hy₂
    rw [NFA.mem_stepSet, toNFA_step] at hy₁ hy₂
    obtain ⟨x₁, hx₁, hy₁⟩ := hy₁
    obtain ⟨x₂, hx₂, hy₂⟩ := hy₂
    have hxeq : x₁ = x₂ := hS hx₁ hx₂
    subst hxeq
    exact hdet x₁ e hy₁ hy₂

lemma IsDeterministic.eval_subsingleton (hdet : G.IsDeterministic) (w : List E) :
    (G.toNFA.eval w).Subsingleton :=
  IsDeterministic.evalFrom_subsingleton G hdet Set.subsingleton_singleton w

/-- A state `x` of `G` is a dead state (sink) if no event is enabled from `x`. -/
def IsDeadState (x : X) : Prop :=
  ∀ e : E, G.step x e = ∅

/-- Definitional unfolding of `LFSA.IsDeadState`. -/
lemma isDeadState_def (x : X) : G.IsDeadState x = ∀ e : E, G.step x e = ∅ := rfl

@[simp, grind =]
lemma isDeadState_iff (x : X) : G.IsDeadState x ↔ ∀ e : E, G.step x e = ∅ := Iff.rfl

lemma isDeadState_iff_forall_not_mem (x : X) :
    G.IsDeadState x ↔ ∀ (e : E) (y : X), y ∉ G.step x e := by
  simp [IsDeadState, Set.ext_iff]

/-- An `LFSA` is deadlock-free (live) if every reachable state has at least one outgoing
transition. -/
def IsDeadlockFree : Prop :=
  ∀ x : X, (∃ w : List E, x ∈ G.toNFA.eval w) → ¬ G.IsDeadState x

/-- Definitional unfolding of `LFSA.IsDeadlockFree`. -/
lemma isDeadlockFree_def :
    G.IsDeadlockFree = ∀ x : X, (∃ w : List E, x ∈ G.toNFA.eval w) → ¬ G.IsDeadState x := rfl

lemma isDeadlockFree_iff :
    G.IsDeadlockFree ↔ ∀ (w : List E) (x : X), x ∈ G.toNFA.eval w → ∃ e y, y ∈ G.step x e := by
  constructor
  · intro h w x hx
    have hnd := h x ⟨w, hx⟩
    rw [isDeadState_iff_forall_not_mem] at hnd
    push Not at hnd
    exact hnd
  · intro h x ⟨w, hx⟩ hdead
    obtain ⟨e, y, hy⟩ := h w x hx
    rw [hdead e] at hy
    exact hy

lemma IsDeadlockFree.exists_append_singleton (hdf : G.IsDeadlockFree) {w : List E}
    (hw : w ∈ G.language) : ∃ e : E, w ++ [e] ∈ G.language := by
  rw [mem_language_iff_exists_eval] at hw
  obtain ⟨x, hx⟩ := hw
  obtain ⟨e, y, hy⟩ := G.isDeadlockFree_iff.mp hdf w x hx
  refine ⟨e, ?_⟩
  rw [mem_language_iff_exists_eval]
  refine ⟨y, ?_⟩
  rw [NFA.eval_append_singleton, NFA.mem_stepSet, toNFA_step]
  exact ⟨x, hx, hy⟩

/-- An `LFSA` is divergence-free with respect to unobservable events `unobs` if no reachable
state admits a nonempty cycle of transitions labeled solely by events in `unobs`. -/
def IsDivergenceFree (unobs : Set E) : Prop :=
  ∀ x : X, (∃ w : List E, x ∈ G.toNFA.eval w) →
    ∀ u : List E, u ≠ [] → (∀ e ∈ u, e ∈ unobs) → x ∉ G.toNFA.evalFrom {x} u

/-- Definitional unfolding of `LFSA.IsDivergenceFree`. -/
lemma isDivergenceFree_def (unobs : Set E) :
    G.IsDivergenceFree unobs =
      (∀ x : X, (∃ w : List E, x ∈ G.toNFA.eval w) →
        ∀ u : List E, u ≠ [] → (∀ e ∈ u, e ∈ unobs) → x ∉ G.toNFA.evalFrom {x} u) := rfl

end Core

section Reindex

variable {E₁ : Type u₁} {E₂ : Type u₂} {X₁ : Type v₁} {X₂ : Type v₂}

/-- Reindex the event alphabet and state space of an `LFSA` along equivalences `eE : E₁ ≃ E₂`
and `eX : X₁ ≃ X₂`. -/
def reindex (G : LFSA E₁ X₁) (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂) : LFSA E₂ X₂ where
  step x₂ a₂ := eX '' G.step (eX.symm x₂) (eE.symm a₂)
  init := eX G.init

@[simp]
lemma reindex_step (G : LFSA E₁ X₁) (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂) (x₂ : X₂) (a₂ : E₂) :
    (G.reindex eE eX).step x₂ a₂ = eX '' G.step (eX.symm x₂) (eE.symm a₂) := rfl

@[simp]
lemma reindex_init (G : LFSA E₁ X₁) (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂) :
    (G.reindex eE eX).init = eX G.init := rfl

@[simp]
lemma reindex_refl (G : LFSA E₁ X₁) :
    G.reindex (Equiv.refl E₁) (Equiv.refl X₁) = G := by
  ext <;> simp

@[simp]
lemma reindex_symm (G : LFSA E₁ X₁) (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂) :
    (G.reindex eE eX).reindex eE.symm eX.symm = G := by
  ext <;> simp

lemma evalFrom_reindex_image (G : LFSA E₁ X₁) (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂)
    (S : Set X₁) (w : List E₁) :
    (G.reindex eE eX).toNFA.evalFrom (eX '' S) (w.map eE) = eX '' (G.toNFA.evalFrom S w) := by
  induction w generalizing S with
  | nil => simp
  | cons a w ih =>
    have hstep :
        (G.reindex eE eX).toNFA.stepSet (eX '' S) (eE a) = eX '' (G.toNFA.stepSet S a) := by
      ext y₂
      simp only [NFA.mem_stepSet, toNFA_step, reindex_step, Set.mem_image,
        Equiv.symm_apply_apply]
      constructor
      · rintro ⟨x₂, ⟨x₁, hx₁, rfl⟩, y₁, hy₁, rfl⟩
        rw [Equiv.symm_apply_apply] at hy₁
        exact ⟨y₁, ⟨x₁, hx₁, hy₁⟩, rfl⟩
      · rintro ⟨y₁, ⟨x₁, hx₁, hy₁⟩, rfl⟩
        exact ⟨eX x₁, ⟨x₁, hx₁, rfl⟩, y₁, by simpa using hy₁, rfl⟩
    simp only [List.map_cons, NFA.evalFrom_cons, hstep]
    exact ih (G.toNFA.stepSet S a)

lemma eval_reindex_map (G : LFSA E₁ X₁) (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂) (w : List E₁) :
    (G.reindex eE eX).toNFA.eval (w.map eE) = eX '' (G.toNFA.eval w) := by
  rw [NFA.eval, toNFA_start, reindex_init, ← Set.image_singleton]
  exact G.evalFrom_reindex_image eE eX {G.init} w

lemma eval_reindex (G : LFSA E₁ X₁) (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂) (w : List E₂) :
    (G.reindex eE eX).toNFA.eval w = eX '' (G.toNFA.eval (w.map eE.symm)) := by
  have hw : w = (w.map eE.symm).map eE := by simp
  conv_lhs => rw [hw]
  exact G.eval_reindex_map eE eX (w.map eE.symm)

lemma map_mem_language_reindex (G : LFSA E₁ X₁) (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂) (w : List E₁) :
    w.map eE ∈ (G.reindex eE eX).language ↔ w ∈ G.language := by
  simp only [mem_language_iff_eval_nonempty, eval_reindex_map, Set.image_nonempty]

lemma mem_language_reindex_iff (G : LFSA E₁ X₁) (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂) (w : List E₂) :
    w ∈ (G.reindex eE eX).language ↔ w.map eE.symm ∈ G.language := by
  simp only [mem_language_iff_eval_nonempty, eval_reindex, Set.image_nonempty]

lemma language_reindex (G : LFSA E₁ X₁) (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂) :
    (G.reindex eE eX).language = (List.map eE) '' G.language := by
  ext w₂
  rw [mem_language_reindex_iff]
  constructor
  · intro hw
    exact ⟨w₂.map eE.symm, hw, by simp⟩
  · rintro ⟨w₁, hw₁, rfl⟩
    simpa using hw₁

lemma IsDeterministic.reindex {G : LFSA E₁ X₁} (hdet : G.IsDeterministic)
    (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂) : (G.reindex eE eX).IsDeterministic := by
  intro x₂ a₂ y₁ hy₁ y₂ hy₂
  rw [reindex_step, Set.mem_image] at hy₁ hy₂
  obtain ⟨z₁, hz₁, rfl⟩ := hy₁
  obtain ⟨z₂, hz₂, rfl⟩ := hy₂
  rw [hdet (eX.symm x₂) (eE.symm a₂) hz₁ hz₂]

lemma isDeterministic_reindex_iff (G : LFSA E₁ X₁) (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂) :
    (G.reindex eE eX).IsDeterministic ↔ G.IsDeterministic :=
  ⟨fun h => G.reindex_symm eE eX ▸ h.reindex eE.symm eX.symm, fun h => h.reindex eE eX⟩

lemma isDeadState_reindex_iff (G : LFSA E₁ X₁) (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂) (x₁ : X₁) :
    (G.reindex eE eX).IsDeadState (eX x₁) ↔ G.IsDeadState x₁ := by
  simp only [IsDeadState, reindex_step, Equiv.symm_apply_apply, Set.image_eq_empty]
  constructor
  · intro h a₁
    simpa using h (eE a₁)
  · intro h a₂
    exact h (eE.symm a₂)

lemma IsDeadlockFree.reindex {G : LFSA E₁ X₁} (hdf : G.IsDeadlockFree)
    (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂) : (G.reindex eE eX).IsDeadlockFree := by
  intro x₂ ⟨w₂, hw₂⟩
  rw [G.eval_reindex] at hw₂
  obtain ⟨x₁, hx₁, rfl⟩ := hw₂
  rw [G.isDeadState_reindex_iff]
  exact hdf x₁ ⟨w₂.map eE.symm, hx₁⟩

lemma isDeadlockFree_reindex_iff (G : LFSA E₁ X₁) (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂) :
    (G.reindex eE eX).IsDeadlockFree ↔ G.IsDeadlockFree :=
  ⟨fun h => G.reindex_symm eE eX ▸ h.reindex eE.symm eX.symm, fun h => h.reindex eE eX⟩

lemma IsDivergenceFree.reindex {G : LFSA E₁ X₁} {unobs : Set E₁} (hdiv : G.IsDivergenceFree unobs)
    (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂) :
    (G.reindex eE eX).IsDivergenceFree (eE '' unobs) := by
  intro x₂ ⟨w₂, hw₂⟩ u₂ hu₂ hunobs hx_loop
  rw [G.eval_reindex] at hw₂
  obtain ⟨x₁, hx₁, rfl⟩ := hw₂
  have hne : u₂.map eE.symm ≠ [] := by simpa using hu₂
  have hunobs' : ∀ a₁ ∈ u₂.map eE.symm, a₁ ∈ unobs := by
    intro a₁ ha₁
    rw [List.mem_map] at ha₁
    obtain ⟨a₂, ha₂, rfl⟩ := ha₁
    obtain ⟨b₁, hb₁, hbeq⟩ := hunobs a₂ ha₂
    simpa [← hbeq] using hb₁
  apply hdiv x₁ ⟨w₂.map eE.symm, hx₁⟩ (u₂.map eE.symm) hne hunobs'
  have hu₂_eq : u₂ = (u₂.map eE.symm).map eE := by simp
  rw [hu₂_eq, ← Set.image_singleton, G.evalFrom_reindex_image] at hx_loop
  obtain ⟨y₁, hy₁, hy_eq⟩ := hx_loop
  exact eX.injective hy_eq ▸ hy₁

lemma isDivergenceFree_reindex_iff (G : LFSA E₁ X₁) (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂)
    (unobs : Set E₁) :
    (G.reindex eE eX).IsDivergenceFree (eE '' unobs) ↔ G.IsDivergenceFree unobs := by
  refine ⟨fun h => ?_, fun h => h.reindex eE eX⟩
  have hb := h.reindex eE.symm eX.symm
  rw [G.reindex_symm, Equiv.symm_image_image] at hb
  exact hb

end Reindex

end LFSA

/-! ### Labeled Finite-State Automata with ε-Transitions (`EpsLFSA`) -/

/-- A labeled finite-state automaton with silent (`none`) transitions (`EpsLFSA`) over event
alphabet `E` and state type `X`, with all states treated as accepting. -/
@[ext]
structure EpsLFSA (E : Type u) (X : Type v) where
  /-- Nondeterministic transition relation mapping a state and `Option E` to successor states. -/
  step : X → Option E → Set X
  /-- Initial state of the automaton. -/
  init : X

namespace EpsLFSA

variable {E : Type u} {X : Type v} (G : EpsLFSA E X)

/-- Convert an `EpsLFSA` into an `εNFA` with singleton start state `{G.init}` and all states
accepting (`Set.univ`). -/
def toEpsNFA : εNFA E X where
  step := G.step
  start := {G.init}
  accept := Set.univ

@[simp]
lemma toEpsNFA_step : G.toEpsNFA.step = G.step := rfl

@[simp]
lemma toEpsNFA_start : G.toEpsNFA.start = {G.init} := rfl

@[simp]
lemma toEpsNFA_accept : G.toEpsNFA.accept = Set.univ := rfl

/-- The generated language of `G`, consisting of all finite observable traces executable from
`G.init`. -/
def language : Set (List E) :=
  G.toEpsNFA.accepts

/-- Definitional unfolding of `EpsLFSA.language`. -/
lemma language_def : G.language = G.toEpsNFA.accepts := rfl

lemma mem_language_iff_mem_accepts {w : List E} :
    w ∈ G.language ↔ w ∈ G.toEpsNFA.accepts := Iff.rfl

lemma mem_language_iff_exists_eval {w : List E} :
    w ∈ G.language ↔ ∃ x : X, x ∈ G.toEpsNFA.eval w := by
  change (∃ S ∈ G.toEpsNFA.accept, S ∈ G.toEpsNFA.eval w) ↔ ∃ x, x ∈ G.toEpsNFA.eval w
  simp

@[simp, grind =]
lemma mem_language_iff_eval_nonempty {w : List E} :
    w ∈ G.language ↔ (G.toEpsNFA.eval w).Nonempty := by
  rw [mem_language_iff_exists_eval, Set.nonempty_def]

lemma nil_mem_language : [] ∈ G.language := by
  rw [mem_language_iff_exists_eval]
  exact ⟨G.init, G.toEpsNFA.subset_εClosure _ (Set.mem_singleton G.init)⟩

/-- Characterization of language membership in `EpsLFSA` via `εNFA.IsPath`. -/
theorem mem_language_iff_exists_path {w : List E} :
    w ∈ G.language ↔
      ∃ (x : X) (w' : List (Option E)),
        w'.reduceOption = w ∧ G.toEpsNFA.IsPath G.init x w' := by
  rw [mem_language_iff_mem_accepts, εNFA.mem_accepts_iff_exists_path]
  simp

lemma mem_language_of_append {w₁ w₂ : List E} (h : w₁ ++ w₂ ∈ G.language) :
    w₁ ∈ G.language := by
  rw [mem_language_iff_exists_path] at h ⊢
  obtain ⟨x, w', hw', hpath⟩ := h
  rw [List.reduceOption_eq_append_iff] at hw'
  obtain ⟨w'₁, w'₂, rfl, hw'₁, _⟩ := hw'
  rw [εNFA.isPath_append] at hpath
  obtain ⟨y, hy, _⟩ := hpath
  exact ⟨y, w'₁, hw'₁, hy⟩

lemma mem_language_of_prefix {w₁ w₂ : List E} (hpref : w₁ <+: w₂) (h : w₂ ∈ G.language) :
    w₁ ∈ G.language := by
  obtain ⟨t, rfl⟩ := hpref
  exact G.mem_language_of_append h

end EpsLFSA

namespace LFSA

variable {E : Type u} {X : Type v} (G : LFSA E X)

/-- Embed an `LFSA` into an `EpsLFSA` having no silent (`none`) transitions. -/
def toEpsLFSA : EpsLFSA E X where
  step x a := a.casesOn' ∅ (G.step x)
  init := G.init

@[simp]
lemma toEpsLFSA_step (x : X) (a : Option E) :
    G.toEpsLFSA.step x a = a.casesOn' ∅ (G.step x) := rfl

@[simp]
lemma toEpsLFSA_init : G.toEpsLFSA.init = G.init := rfl

lemma toEpsNFA_toEpsLFSA : G.toEpsLFSA.toEpsNFA = G.toNFA.toεNFA := rfl

/-- Embedding an `LFSA` as an `EpsLFSA` preserves the generated trace language. -/
@[simp]
theorem language_toEpsLFSA : G.toEpsLFSA.language = G.language :=
  G.toNFA.toεNFA_correct

end LFSA

/-! ### Observation Projection and Fault Predicates -/

/-- Project a finite trace `w` onto observable outputs under a partial observation map
`obs : E → Option O`. -/
def obsProj {E O : Type*} (obs : E → Option O) (w : List E) : List O :=
  w.filterMap obs

/-- Definitional unfolding of `obsProj`. -/
lemma obsProj_def {E O : Type*} (obs : E → Option O) (w : List E) :
    obsProj obs w = w.filterMap obs := rfl

@[simp]
lemma obsProj_nil {E O : Type*} (obs : E → Option O) :
    obsProj obs [] = [] := rfl

@[simp]
lemma obsProj_cons {E O : Type*} (obs : E → Option O) (a : E) (w : List E) :
    obsProj obs (a :: w) =
      match obs a with
      | none => obsProj obs w
      | some o => o :: obsProj obs w :=
  List.filterMap_cons

@[simp]
lemma obsProj_append {E O : Type*} (obs : E → Option O) (u v : List E) :
    obsProj obs (u ++ v) = obsProj obs u ++ obsProj obs v :=
  List.filterMap_append

@[simp]
lemma obsProj_eq_nil_of_forall_none {E O : Type*} (obs : E → Option O) {w : List E}
    (h : ∀ e ∈ w, obs e = none) : obsProj obs w = [] := by
  rw [obsProj, List.filterMap_eq_nil_iff]
  intro e he
  simp [h e he]

lemma obsProj_length_le {E O : Type*} (obs : E → Option O) (w : List E) :
    (obsProj obs w).length ≤ w.length :=
  List.length_filterMap_le obs w

/-- A trace `w` contains at least one fault event from `faultEvents`. -/
def HasFault {E : Type*} (faultEvents : Set E) (w : List E) : Prop :=
  ∃ e ∈ w, e ∈ faultEvents

/-- Definitional unfolding of `HasFault`. -/
lemma hasFault_def {E : Type*} (faultEvents : Set E) (w : List E) :
    HasFault faultEvents w = ∃ e ∈ w, e ∈ faultEvents := rfl

@[simp, grind =]
lemma hasFault_iff {E : Type*} (faultEvents : Set E) (w : List E) :
    HasFault faultEvents w ↔ ∃ e ∈ w, e ∈ faultEvents := Iff.rfl

lemma not_hasFault_nil {E : Type*} (faultEvents : Set E) :
    ¬ HasFault faultEvents [] := by
  simp [HasFault]

lemma hasFault_append {E : Type*} (faultEvents : Set E) (u v : List E) :
    HasFault faultEvents (u ++ v) ↔ HasFault faultEvents u ∨ HasFault faultEvents v := by
  simp [HasFault, or_and_right, exists_or]

lemma HasFault.append_right {E : Type*} {faultEvents : Set E} {u : List E}
    (h : HasFault faultEvents u) (v : List E) : HasFault faultEvents (u ++ v) :=
  (hasFault_append faultEvents u v).mpr (Or.inl h)

/-- A trace `w` ends in a fault event from `faultEvents`. -/
def EndsInFault {E : Type*} (faultEvents : Set E) (w : List E) : Prop :=
  ∃ (s₀ : List E) (e : E), e ∈ faultEvents ∧ w = s₀ ++ [e]

/-- Definitional unfolding of `EndsInFault`. -/
lemma endsInFault_def {E : Type*} (faultEvents : Set E) (w : List E) :
    EndsInFault faultEvents w = ∃ (s₀ : List E) (e : E), e ∈ faultEvents ∧ w = s₀ ++ [e] := rfl

lemma endsInFault_iff {E : Type*} (faultEvents : Set E) (w : List E) :
    EndsInFault faultEvents w ↔ ∃ (s₀ : List E) (e : E), e ∈ faultEvents ∧ w = s₀ ++ [e] :=
  Iff.rfl

@[simp]
lemma not_endsInFault_nil {E : Type*} (faultEvents : Set E) :
    ¬ EndsInFault faultEvents [] := by
  rintro ⟨s₀, e, _, h⟩
  cases s₀ <;> simp at h

lemma EndsInFault.hasFault {E : Type*} {faultEvents : Set E} {w : List E}
    (h : EndsInFault faultEvents w) : HasFault faultEvents w := by
  obtain ⟨s₀, e, he, rfl⟩ := h
  exact ⟨e, by simp, he⟩

lemma EndsInFault.append_right {E : Type*} {faultEvents : Set E} {s : List E}
    (h : EndsInFault faultEvents s) (t : List E) : HasFault faultEvents (s ++ t) :=
  h.hasFault.append_right t

lemma hasFault_iff_exists_prefix_endsInFault {E : Type*} (faultEvents : Set E) (w : List E) :
    HasFault faultEvents w ↔ ∃ s, s <+: w ∧ EndsInFault faultEvents s := by
  constructor
  · intro hw
    induction w using List.reverseRecOn with
    | nil => exact absurd hw (not_hasFault_nil faultEvents)
    | append_singleton u e ih =>
      by_cases he : e ∈ faultEvents
      · exact ⟨u ++ [e], List.prefix_refl _, u, e, he, rfl⟩
      · have hu : HasFault faultEvents u := by
          obtain ⟨f, hf, hfe⟩ := hw
          rw [List.mem_append, List.mem_singleton] at hf
          rcases hf with hf | rfl
          · exact ⟨f, hf, hfe⟩
          · exact absurd hfe he
        obtain ⟨s, hs_pref, hs_end⟩ := ih hu
        exact ⟨s, hs_pref.trans (List.prefix_append u [e]), hs_end⟩
  · rintro ⟨s, ⟨t, rfl⟩, hs⟩
    exact hs.append_right t

/-! ### Diagnosability, Co-Diagnosability, and Qiu–Kumar Co-Diagnosability -/

/-- Centralized diagnosability of a language `L` with respect to `faultEvents` and partial
observation map `obs : E → Option O`: there exists a uniform delay bound `n` such that every
continuation `s ++ t ∈ L` of length `t.length ≥ n` after a fault-ending trace `s ∈ L` has the
same observation projection as only traces in `L` that contain a fault. -/
def IsDiagnosable {E O : Type*} (L : Set (List E)) (faultEvents : Set E)
    (obs : E → Option O) : Prop :=
  ∃ n : ℕ, ∀ s ∈ L, EndsInFault faultEvents s →
    ∀ t : List E, s ++ t ∈ L → n ≤ t.length →
      ∀ ω ∈ L, obsProj obs ω = obsProj obs (s ++ t) → HasFault faultEvents ω

/-- Definitional unfolding of `IsDiagnosable`. -/
lemma isDiagnosable_def {E O : Type*} (L : Set (List E)) (faultEvents : Set E)
    (obs : E → Option O) :
    IsDiagnosable L faultEvents obs =
      (∃ n : ℕ, ∀ s ∈ L, EndsInFault faultEvents s →
        ∀ t : List E, s ++ t ∈ L → n ≤ t.length →
          ∀ ω ∈ L, obsProj obs ω = obsProj obs (s ++ t) → HasFault faultEvents ω) := rfl

/-- Decentralized co-diagnosability of a language `L` by `m` local agents with observation maps
`obs : Fin m → E → Option O` (Moreira et al. 2011, Definition 1; extending Sampath et al. 1995):
there exists a uniform delay bound `n` such that after any fault-ending trace `s ∈ L`, for every
continuation `s ++ t ∈ L` of length `t.length ≥ n`, at least one agent `i : Fin m` distinguishes
`s ++ t` from every fault-free trace in `L`. -/
def IsCoDiagnosable {E O : Type*} {m : ℕ} (L : Set (List E)) (faultEvents : Set E)
    (obs : Fin m → E → Option O) : Prop :=
  ∃ n : ℕ, ∀ s ∈ L, EndsInFault faultEvents s →
    ∀ t : List E, s ++ t ∈ L → n ≤ t.length →
      ∃ i : Fin m, ∀ ω ∈ L,
        obsProj (obs i) ω = obsProj (obs i) (s ++ t) → HasFault faultEvents ω

/-- Definitional unfolding of `IsCoDiagnosable`. -/
lemma isCoDiagnosable_def {E O : Type*} {m : ℕ} (L : Set (List E)) (faultEvents : Set E)
    (obs : Fin m → E → Option O) :
    IsCoDiagnosable L faultEvents obs =
      (∃ n : ℕ, ∀ s ∈ L, EndsInFault faultEvents s →
        ∀ t : List E, s ++ t ∈ L → n ≤ t.length →
          ∃ i : Fin m, ∀ ω ∈ L,
            obsProj (obs i) ω = obsProj (obs i) (s ++ t) → HasFault faultEvents ω) := rfl

/-- Qiu–Kumar co-diagnosability of an `LFSA` `G` (Qiu and Kumar 2006): after any fault-ending
trace `s ∈ G.language`, every continuation `s ++ t ∈ G.language` that either has length
`t.length ≥ n` or reaches a dead state of `G` must be distinguished from all fault-free traces in
`G.language` by at least one agent `i : Fin m`. -/
def IsQiuKumarCoDiagnosable {E O X : Type*} {m : ℕ} (G : LFSA E X) (faultEvents : Set E)
    (obs : Fin m → E → Option O) : Prop :=
  ∃ n : ℕ, ∀ s ∈ G.language, EndsInFault faultEvents s →
    ∀ t : List E, s ++ t ∈ G.language →
      (n ≤ t.length ∨ ∃ x ∈ G.toNFA.eval (s ++ t), G.IsDeadState x) →
        ∃ i : Fin m, ∀ ω ∈ G.language,
          obsProj (obs i) ω = obsProj (obs i) (s ++ t) → HasFault faultEvents ω

/-- Definitional unfolding of `IsQiuKumarCoDiagnosable`. -/
lemma isQiuKumarCoDiagnosable_def {E O X : Type*} {m : ℕ} (G : LFSA E X) (faultEvents : Set E)
    (obs : Fin m → E → Option O) :
    IsQiuKumarCoDiagnosable G faultEvents obs =
      (∃ n : ℕ, ∀ s ∈ G.language, EndsInFault faultEvents s →
        ∀ t : List E, s ++ t ∈ G.language →
          (n ≤ t.length ∨ ∃ x ∈ G.toNFA.eval (s ++ t), G.IsDeadState x) →
            ∃ i : Fin m, ∀ ω ∈ G.language,
              obsProj (obs i) ω = obsProj (obs i) (s ++ t) → HasFault faultEvents ω) := rfl

lemma isCoDiagnosable_one_iff {E O : Type*} (L : Set (List E)) (faultEvents : Set E)
    (obs : Fin 1 → E → Option O) :
    IsCoDiagnosable L faultEvents obs ↔ IsDiagnosable L faultEvents (obs 0) := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun s hsL hs t hst ht => ?_⟩
    obtain ⟨i, hi⟩ := hn s hsL hs t hst ht
    rwa [Fin.eq_zero i] at hi
  · rintro ⟨n, hn⟩
    exact ⟨n, fun s hsL hs t hst ht => ⟨0, hn s hsL hs t hst ht⟩⟩

lemma IsDiagnosable.mono_bound {E O : Type*} {L : Set (List E)} {faultEvents : Set E}
    {obs : E → Option O} (h : IsDiagnosable L faultEvents obs) (n₀ : ℕ) :
    ∃ n ≥ n₀, ∀ s ∈ L, EndsInFault faultEvents s →
      ∀ t : List E, s ++ t ∈ L → n ≤ t.length →
        ∀ ω ∈ L, obsProj obs ω = obsProj obs (s ++ t) → HasFault faultEvents ω := by
  obtain ⟨n, hn⟩ := h
  exact ⟨max n n₀, le_max_right n n₀,
    fun s hsL hs t hst ht => hn s hsL hs t hst (le_trans (le_max_left n n₀) ht)⟩

lemma IsCoDiagnosable.mono_bound {E O : Type*} {m : ℕ} {L : Set (List E)}
    {faultEvents : Set E} {obs : Fin m → E → Option O}
    (h : IsCoDiagnosable L faultEvents obs) (n₀ : ℕ) :
    ∃ n ≥ n₀, ∀ s ∈ L, EndsInFault faultEvents s →
      ∀ t : List E, s ++ t ∈ L → n ≤ t.length →
        ∃ i : Fin m, ∀ ω ∈ L,
          obsProj (obs i) ω = obsProj (obs i) (s ++ t) → HasFault faultEvents ω := by
  obtain ⟨n, hn⟩ := h
  exact ⟨max n n₀, le_max_right n n₀,
    fun s hsL hs t hst ht => hn s hsL hs t hst (le_trans (le_max_left n n₀) ht)⟩

private lemma obsProj_reindex_map {E₁ E₂ O₁ O₂ : Type*} (obs : E₁ → Option O₁)
    (eE : E₁ ≃ E₂) (eO : O₁ ≃ O₂) (w : List E₂) :
    obsProj (fun e₂ => (obs (eE.symm e₂)).map eO) w = (obsProj obs (w.map eE.symm)).map eO := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [obsProj_cons, List.map_cons]
    cases h : obs (eE.symm a) <;> simp [ih]

private lemma endsInFault_image_iff {E₁ E₂ : Type*} (faultEvents : Set E₁) (eE : E₁ ≃ E₂)
    (s : List E₂) :
    EndsInFault (eE '' faultEvents) s ↔ EndsInFault faultEvents (s.map eE.symm) := by
  constructor
  · rintro ⟨s₀, a₂, ⟨a₁, ha₁, rfl⟩, rfl⟩
    exact ⟨s₀.map eE.symm, a₁, ha₁, by simp⟩
  · rintro ⟨s₀, a₁, ha₁, hmap⟩
    have hs : s = (s.map eE.symm).map eE := by simp
    rw [hs, hmap]
    exact ⟨s₀.map eE, eE a₁, ⟨a₁, ha₁, rfl⟩, by simp⟩

private lemma hasFault_image_iff {E₁ E₂ : Type*} (faultEvents : Set E₁) (eE : E₁ ≃ E₂)
    (w : List E₂) :
    HasFault (eE '' faultEvents) w ↔ HasFault faultEvents (w.map eE.symm) := by
  simp only [HasFault, List.mem_map, Set.mem_image]
  constructor
  · rintro ⟨a₂, ha₂, a₁, ha₁, rfl⟩
    exact ⟨eE.symm (eE a₁), ⟨eE a₁, ha₂, rfl⟩, by simpa using ha₁⟩
  · rintro ⟨a₁, ⟨a₂, ha₂, rfl⟩, ha₁⟩
    exact ⟨a₂, ha₂, eE.symm a₂, ha₁, by simp⟩

lemma IsCoDiagnosable.reindex {E₁ E₂ O₁ O₂ : Type*} {m : ℕ}
    {L : Set (List E₁)} {faultEvents : Set E₁} {obs : Fin m → E₁ → Option O₁}
    (h : IsCoDiagnosable L faultEvents obs) (eE : E₁ ≃ E₂) (eO : O₁ ≃ O₂) :
    IsCoDiagnosable ((List.map eE) '' L) (eE '' faultEvents)
      (fun i e₂ => (obs i (eE.symm e₂)).map eO) := by
  have hmem : ∀ w : List E₂, w ∈ (List.map eE) '' L ↔ w.map eE.symm ∈ L := by
    intro w
    constructor
    · rintro ⟨w₁, hw₁, rfl⟩; simpa using hw₁
    · intro hw; exact ⟨w.map eE.symm, hw, by simp⟩
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun s hsL hs t hst ht => ?_⟩
  rw [hmem] at hsL hst
  rw [List.map_append] at hst
  rw [endsInFault_image_iff] at hs
  obtain ⟨i, hi⟩ := hn (s.map eE.symm) hsL hs (t.map eE.symm) hst (by simpa using ht)
  refine ⟨i, fun ω hωL hobs => ?_⟩
  rw [hmem] at hωL
  rw [obsProj_reindex_map, obsProj_reindex_map, List.map_append] at hobs
  rw [hasFault_image_iff]
  exact hi (ω.map eE.symm) hωL (List.map_injective_iff.mpr eO.injective hobs)

lemma isCoDiagnosable_reindex_iff {E₁ E₂ O₁ O₂ : Type*} {m : ℕ}
    (L : Set (List E₁)) (faultEvents : Set E₁) (obs : Fin m → E₁ → Option O₁)
    (eE : E₁ ≃ E₂) (eO : O₁ ≃ O₂) :
    IsCoDiagnosable ((List.map eE) '' L) (eE '' faultEvents)
      (fun i e₂ => (obs i (eE.symm e₂)).map eO) ↔
    IsCoDiagnosable L faultEvents obs := by
  refine ⟨fun h => ?_, fun h => h.reindex eE eO⟩
  have hback := h.reindex eE.symm eO.symm
  have hL : (List.map eE.symm) '' ((List.map eE) '' L) = L := by
    ext w
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
    · intro hw; exact ⟨w.map eE, ⟨w, hw, rfl⟩, by simp⟩
  have hF : eE.symm '' (eE '' faultEvents) = faultEvents := by
    ext e; simp
  have hO : (fun i e₁ => ((obs i (eE.symm (eE.symm.symm e₁))).map eO).map eO.symm) = obs := by
    funext i e₁; simp
  rwa [hL, hF, hO] at hback

lemma IsCoDiagnosable.reindex_lfsa {E₁ E₂ O₁ O₂ X₁ X₂ : Type*} {m : ℕ}
    {G : LFSA E₁ X₁} {faultEvents : Set E₁} {obs : Fin m → E₁ → Option O₁}
    (h : IsCoDiagnosable G.language faultEvents obs) (eE : E₁ ≃ E₂) (eX : X₁ ≃ X₂)
    (eO : O₁ ≃ O₂) :
    IsCoDiagnosable (G.reindex eE eX).language (eE '' faultEvents)
      (fun i e₂ => (obs i (eE.symm e₂)).map eO) := by
  rw [G.language_reindex]
  exact h.reindex eE eO

lemma IsQiuKumarCoDiagnosable.isCoDiagnosable {E O X : Type*} {m : ℕ}
    {G : LFSA E X} {faultEvents : Set E} {obs : Fin m → E → Option O}
    (h : IsQiuKumarCoDiagnosable G faultEvents obs) :
    IsCoDiagnosable G.language faultEvents obs := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun s hsL hs t hst ht => hn s hsL hs t hst (Or.inl ht)⟩

/-- On deadlock-free `LFSA`s, co-diagnosability coincides with Qiu–Kumar co-diagnosability. -/
theorem isCoDiagnosable_iff_isQiuKumarCoDiagnosable_of_isDeadlockFree {E O X : Type*} {m : ℕ}
    {G : LFSA E X} (hdf : G.IsDeadlockFree) (faultEvents : Set E)
    (obs : Fin m → E → Option O) :
    IsCoDiagnosable G.language faultEvents obs ↔ IsQiuKumarCoDiagnosable G faultEvents obs := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h
    refine ⟨n, fun s hsL hs t hst hor => ?_⟩
    rcases hor with ht | ⟨x, hx, hdead⟩
    · exact hn s hsL hs t hst ht
    · exact absurd hdead (hdf x ⟨s ++ t, hx⟩)
  · exact IsQiuKumarCoDiagnosable.isCoDiagnosable

/-! ### Dead-State Self-Loop Completion -/

namespace LFSA

variable {E : Type u} {X : Type v} (G : LFSA E X)

/-- Complete `G` by adding a self-loop labeled with `u` at every dead state of `G`. -/
def addDeadStateLoops (u : E) : LFSA E X where
  step x e := {y | y ∈ G.step x e ∨ (G.IsDeadState x ∧ e = u ∧ y = x)}
  init := G.init

@[simp]
lemma mem_addDeadStateLoops_step {u : E} {x y : X} {e : E} :
    y ∈ (G.addDeadStateLoops u).step x e ↔
      y ∈ G.step x e ∨ (G.IsDeadState x ∧ e = u ∧ y = x) :=
  Iff.rfl

@[simp]
lemma addDeadStateLoops_init (u : E) : (G.addDeadStateLoops u).init = G.init := rfl

lemma step_subset_addDeadStateLoops (u : E) (x : X) (e : E) :
    G.step x e ⊆ (G.addDeadStateLoops u).step x e :=
  fun _ hy => Or.inl hy

lemma evalFrom_subset_addDeadStateLoops (u : E) {S₁ S₂ : Set X} (hS : S₁ ⊆ S₂) (w : List E) :
    G.toNFA.evalFrom S₁ w ⊆ (G.addDeadStateLoops u).toNFA.evalFrom S₂ w := by
  induction w generalizing S₁ S₂ with
  | nil => simpa using hS
  | cons e w ih =>
    rw [NFA.evalFrom_cons, NFA.evalFrom_cons]
    apply ih
    intro y hy
    rw [NFA.mem_stepSet, toNFA_step] at hy ⊢
    obtain ⟨x, hx, hy⟩ := hy
    exact ⟨x, hS hx, Or.inl hy⟩

lemma eval_subset_addDeadStateLoops (u : E) (w : List E) :
    G.toNFA.eval w ⊆ (G.addDeadStateLoops u).toNFA.eval w :=
  G.evalFrom_subset_addDeadStateLoops u subset_rfl w

lemma language_subset_addDeadStateLoops (u : E) :
    G.language ⊆ (G.addDeadStateLoops u).language := by
  intro w hw
  rw [mem_language_iff_exists_eval] at hw ⊢
  obtain ⟨x, hx⟩ := hw
  exact ⟨x, G.eval_subset_addDeadStateLoops u w hx⟩

/-- The dead-state self-loop completion `G.addDeadStateLoops u` is always deadlock-free. -/
theorem isDeadlockFree_addDeadStateLoops (u : E) :
    (G.addDeadStateLoops u).IsDeadlockFree := by
  intro x _ hdead
  by_cases hx : G.IsDeadState x
  · have hmem : x ∈ (G.addDeadStateLoops u).step x u := Or.inr ⟨hx, rfl, rfl⟩
    rw [hdead u] at hmem
    exact hmem
  · rw [isDeadState_iff_forall_not_mem] at hx
    push Not at hx
    obtain ⟨e, y, hy⟩ := hx
    have hmem : y ∈ (G.addDeadStateLoops u).step x e := Or.inl hy
    rw [hdead e] at hmem
    exact hmem

private lemma evalFrom_mono_set {E' : Type*} {X' : Type*} (M : NFA E' X') {S₁ S₂ : Set X'}
    (hS : S₁ ⊆ S₂) (w : List E') : M.evalFrom S₁ w ⊆ M.evalFrom S₂ w := by
  induction w generalizing S₁ S₂ with
  | nil => simpa using hS
  | cons e w ih =>
    rw [NFA.evalFrom_cons, NFA.evalFrom_cons]
    apply ih
    intro y hy
    rw [NFA.mem_stepSet] at hy ⊢
    obtain ⟨x, hx, hy⟩ := hy
    exact ⟨x, hS hx, hy⟩

private lemma self_mem_evalFrom_addDeadStateLoops_replicate (u : E) {x : X}
    (hx : G.IsDeadState x) (k : ℕ) :
    x ∈ (G.addDeadStateLoops u).toNFA.evalFrom {x} (List.replicate k u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, NFA.evalFrom_cons, NFA.stepSet_singleton]
    have hstep : x ∈ (G.addDeadStateLoops u).toNFA.step x u := Or.inr ⟨hx, rfl, rfl⟩
    exact evalFrom_mono_set _ (Set.singleton_subset_iff.mpr hstep) _ ih

lemma eval_addDeadStateLoops_iff (u : E) (w : List E) (x : X) :
    x ∈ (G.addDeadStateLoops u).toNFA.eval w ↔
      x ∈ G.toNFA.eval w ∨
        ∃ (w₀ : List E) (k : ℕ),
          w = w₀ ++ List.replicate (k + 1) u ∧ x ∈ G.toNFA.eval w₀ ∧ G.IsDeadState x := by
  constructor
  · intro hx
    induction w using List.reverseRecOn generalizing x with
    | nil =>
      left
      simpa using hx
    | append_singleton w₁ e ih =>
      rw [NFA.eval_append_singleton, NFA.mem_stepSet, toNFA_step] at hx
      obtain ⟨z, hz, hzy⟩ := hx
      rcases ih z hz with hzG | ⟨w₀, k, rfl, hw₀, hzdead⟩
      · rcases hzy with hzy | ⟨hzdead, rfl, rfl⟩
        · left
          rw [NFA.eval_append_singleton, NFA.mem_stepSet, toNFA_step]
          exact ⟨z, hzG, hzy⟩
        · right
          exact ⟨w₁, 0, by simp, hzG, hzdead⟩
      · rcases hzy with hzy | ⟨_, rfl, rfl⟩
        · rw [hzdead e] at hzy
          exact absurd hzy (Set.notMem_empty _)
        · right
          refine ⟨w₀, k + 1, ?_, hw₀, hzdead⟩
          simp [List.replicate_succ', List.append_assoc]
  · rintro (hx | ⟨w₀, k, rfl, hw₀, hxdead⟩)
    · exact G.eval_subset_addDeadStateLoops u w hx
    · rw [NFA.eval, NFA.evalFrom_append]
      have hw₀' : x ∈ (G.addDeadStateLoops u).toNFA.eval w₀ :=
        G.eval_subset_addDeadStateLoops u w₀ hw₀
      exact evalFrom_mono_set _ (Set.singleton_subset_iff.mpr hw₀') _
        (G.self_mem_evalFrom_addDeadStateLoops_replicate u hxdead (k + 1))

lemma mem_language_addDeadStateLoops_iff (u : E) (w : List E) :
    w ∈ (G.addDeadStateLoops u).language ↔
      w ∈ G.language ∨
        ∃ (w₀ : List E) (k : ℕ),
          w = w₀ ++ List.replicate (k + 1) u ∧ ∃ x ∈ G.toNFA.eval w₀, G.IsDeadState x := by
  simp only [mem_language_iff_exists_eval, G.eval_addDeadStateLoops_iff u w]
  constructor
  · rintro ⟨x, hx | ⟨w₀, k, rfl, hw₀, hxdead⟩⟩
    · exact Or.inl ⟨x, hx⟩
    · exact Or.inr ⟨w₀, k, rfl, x, hw₀, hxdead⟩
  · rintro (⟨x, hx⟩ | ⟨w₀, k, rfl, x, hw₀, hxdead⟩)
    · exact ⟨x, Or.inl hx⟩
    · exact ⟨x, Or.inr ⟨w₀, k, rfl, hw₀, hxdead⟩⟩

private lemma ne_replicate_append_of_endsInFault {E' : Type*} {faultEvents : Set E'} {u : E'}
    (hu : u ∉ faultEvents) {s : List E'} (hs : EndsInFault faultEvents s) (w₀ : List E')
    (k : ℕ) : s ≠ w₀ ++ List.replicate (k + 1) u := by
  intro heq
  obtain ⟨s₀, e, he, rfl⟩ := hs
  have hrep : List.replicate (k + 1) u = List.replicate k u ++ [u] := List.replicate_succ'
  rw [hrep, ← List.append_assoc] at heq
  have hlast : (s₀ ++ [e]).getLast? = ((w₀ ++ List.replicate k u) ++ [u]).getLast? :=
    congrArg List.getLast? heq
  simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
    Option.some.injEq] at hlast
  exact hu (hlast ▸ he)

private lemma prefix_of_append_eq_append_replicate {E' : Type*} {faultEvents : Set E'} {u : E'}
    (hu : u ∉ faultEvents) {s t w₀ : List E'} (hs : EndsInFault faultEvents s) (k : ℕ)
    (heq : s ++ t = w₀ ++ List.replicate (k + 1) u) :
    ∃ t₀ : List E', w₀ = s ++ t₀ ∧ t = t₀ ++ List.replicate (k + 1) u := by
  obtain ⟨s₀, e, he, rfl⟩ := hs
  have hlen : (s₀ ++ [e]).length ≤ w₀.length := by
    by_contra hlt
    push Not at hlt
    have hidx : s₀.length < ((s₀ ++ [e]) ++ t).length := by simp
    have hidx' : s₀.length < (w₀ ++ List.replicate (k + 1) u).length := by
      rw [← heq]; exact hidx
    have h1 : ((s₀ ++ [e]) ++ t)[s₀.length]'hidx = e := by
      rw [List.getElem_append_left (by simp)]; simp
    have h2 : (w₀ ++ List.replicate (k + 1) u)[s₀.length]'hidx' = u := by
      have hw₀_le : w₀.length ≤ s₀.length := by simp at hlt; omega
      rw [List.getElem_append_right hw₀_le, List.getElem_replicate]
    have heu : e = u := by
      rw [← h1, ← h2]
      exact List.getElem_of_eq heq hidx
    exact hu (heu ▸ he)
  have htake : s₀ ++ [e] = w₀.take (s₀ ++ [e]).length := by
    have ht := congrArg (List.take (s₀ ++ [e]).length) heq
    rwa [List.take_append_of_le_length (le_refl _), List.take_length,
      List.take_append_of_le_length hlen] at ht
  have hw₀ : w₀ = (s₀ ++ [e]) ++ w₀.drop (s₀ ++ [e]).length := by
    conv_lhs => rw [← List.take_append_drop (s₀ ++ [e]).length w₀, ← htake]
  refine ⟨w₀.drop (s₀ ++ [e]).length, hw₀, ?_⟩
  rw [hw₀, List.append_assoc (s₀ ++ [e])] at heq
  exact List.append_cancel_left heq

/-- Adding unobservable non-fault `u`-loops at dead states matches Qiu–Kumar co-diagnosability. -/
theorem isCoDiagnosable_addDeadStateLoops_iff {O : Type*} {m : ℕ}
    (faultEvents : Set E) (obs : Fin m → E → Option O) (u : E)
    (hu_fault : u ∉ faultEvents) (hu_obs : ∀ i : Fin m, obs i u = none) :
    IsCoDiagnosable (G.addDeadStateLoops u).language faultEvents obs ↔
      IsQiuKumarCoDiagnosable G faultEvents obs := by
  have hobs_rep : ∀ (i : Fin m) (w : List E) (k : ℕ),
      obsProj (obs i) (w ++ List.replicate k u) = obsProj (obs i) w := by
    intro i w k
    have hrep : obsProj (obs i) (List.replicate k u) = [] := by
      apply obsProj_eq_nil_of_forall_none
      intro e he
      rw [(List.mem_replicate.mp he).2]
      exact hu_obs i
    rw [obsProj_append, hrep, List.append_nil]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun s hsL hs t hst hor => ?_⟩
    rcases hor with ht | ⟨x, hx, hdead⟩
    · obtain ⟨i, hi⟩ := hn s (G.language_subset_addDeadStateLoops u hsL) hs t
        (G.language_subset_addDeadStateLoops u hst) ht
      exact ⟨i, fun ω hω => hi ω (G.language_subset_addDeadStateLoops u hω)⟩
    · let t' := t ++ List.replicate n u
      have ht' : n ≤ t'.length := by simp [t']
      have hst' : s ++ t' ∈ (G.addDeadStateLoops u).language := by
        by_cases hn0 : n = 0
        · subst hn0
          simpa [t'] using G.language_subset_addDeadStateLoops u hst
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
          rw [G.mem_language_addDeadStateLoops_iff u]
          right
          exact ⟨s ++ t, k, by simp [t', List.append_assoc], x, hx, hdead⟩
      obtain ⟨i, hi⟩ := hn s (G.language_subset_addDeadStateLoops u hsL) hs t' hst' ht'
      refine ⟨i, fun ω hω hobs => hi ω (G.language_subset_addDeadStateLoops u hω) ?_⟩
      simpa [t', List.append_assoc, hobs_rep] using hobs
  · rintro ⟨n, hn⟩
    refine ⟨n, fun s hsL hs t hst ht => ?_⟩
    have hsG : s ∈ G.language := by
      rw [G.mem_language_addDeadStateLoops_iff u] at hsL
      rcases hsL with hsG | ⟨w₀, k, heq, _⟩
      · exact hsG
      · exact absurd heq (ne_replicate_append_of_endsInFault hu_fault hs w₀ k)
    have hcases :
        (s ++ t ∈ G.language ∧ n ≤ t.length) ∨
          ∃ t₀ k, t = t₀ ++ List.replicate (k + 1) u ∧
            s ++ t₀ ∈ G.language ∧ ∃ x ∈ G.toNFA.eval (s ++ t₀), G.IsDeadState x := by
      rw [G.mem_language_addDeadStateLoops_iff u] at hst
      rcases hst with hstG | ⟨w₀, k, heq, x, hx, hdead⟩
      · exact Or.inl ⟨hstG, ht⟩
      · obtain ⟨t₀, rfl, rfl⟩ := prefix_of_append_eq_append_replicate hu_fault hs k heq
        exact Or.inr ⟨t₀, k, rfl, ⟨x, Set.mem_univ _, hx⟩, x, hx, hdead⟩
    rcases hcases with ⟨hstG, htG⟩ | ⟨t₀, k, rfl, hst₀, x, hx, hdead⟩
    · obtain ⟨i, hi⟩ := hn s hsG hs t hstG (Or.inl htG)
      refine ⟨i, fun ω hω hobs => ?_⟩
      rw [G.mem_language_addDeadStateLoops_iff u] at hω
      rcases hω with hωG | ⟨ω₀, k, rfl, x', hx', _⟩
      · exact hi ω hωG hobs
      · have hω₀ : ω₀ ∈ G.language := ⟨x', Set.mem_univ _, hx'⟩
        rw [hobs_rep] at hobs
        exact (hi ω₀ hω₀ hobs).append_right _
    · obtain ⟨i, hi⟩ := hn s hsG hs t₀ hst₀ (Or.inr ⟨x, hx, hdead⟩)
      refine ⟨i, fun ω hω hobs => ?_⟩
      rw [← List.append_assoc, hobs_rep] at hobs
      rw [G.mem_language_addDeadStateLoops_iff u] at hω
      rcases hω with hωG | ⟨ω₀, r, rfl, x', hx', _⟩
      · exact hi ω hωG hobs
      · have hω₀ : ω₀ ∈ G.language := ⟨x', Set.mem_univ _, hx'⟩
        rw [hobs_rep] at hobs
        exact (hi ω₀ hω₀ hobs).append_right _

end LFSA

/-! ### Finite `Fin`-Indexed Co-Diagnosability Instances -/

/-- A concrete finite-state decentralized co-diagnosability instance indexed by `Fin` types,
suitable for decision-problem formulations and computability/complexity reductions. -/
structure FinCoDiagInstance where
  /-- Number of states in the automaton. -/
  stateCount : ℕ
  /-- Number of events in the alphabet. -/
  eventCount : ℕ
  /-- Number of decentralized observation agents. -/
  numAgents : ℕ
  /-- Boolean transition relation `step x e y = true` iff `x —e→ y`. -/
  step : Fin stateCount → Fin eventCount → Fin stateCount → Bool
  /-- Initial state (witnessing `0 < stateCount`). -/
  init : Fin stateCount
  /-- Boolean fault-event indicator. -/
  isFault : Fin eventCount → Bool
  /-- Boolean per-agent observability indicator. -/
  isObs : Fin numAgents → Fin eventCount → Bool

namespace FinCoDiagInstance

/-- Convert a `FinCoDiagInstance` into an `LFSA (Fin I.eventCount) (Fin I.stateCount)`. -/
def toLFSA (I : FinCoDiagInstance) : LFSA (Fin I.eventCount) (Fin I.stateCount) where
  step x e := {y | I.step x e y = true}
  init := I.init

@[simp]
lemma toLFSA_step (I : FinCoDiagInstance) (x : Fin I.stateCount) (e : Fin I.eventCount) :
    I.toLFSA.step x e = {y | I.step x e y = true} := rfl

@[simp]
lemma toLFSA_init (I : FinCoDiagInstance) : I.toLFSA.init = I.init := rfl

/-- The set of fault events of `I`. -/
def faultEvents (I : FinCoDiagInstance) : Set (Fin I.eventCount) :=
  {e | I.isFault e = true}

@[simp, grind =]
lemma mem_faultEvents_iff (I : FinCoDiagInstance) (e : Fin I.eventCount) :
    e ∈ I.faultEvents ↔ I.isFault e = true := Iff.rfl

/-- The partial observation map of agent `i` in `I`, revealing observable events `e`
(`isObs i e = true`) and erasing unobservable events (`isObs i e = false`). -/
def obs (I : FinCoDiagInstance) (i : Fin I.numAgents) (e : Fin I.eventCount) :
    Option (Fin I.eventCount) :=
  if I.isObs i e then some e else none

@[simp]
lemma obs_eq_none_iff (I : FinCoDiagInstance) (i : Fin I.numAgents) (e : Fin I.eventCount) :
    I.obs i e = none ↔ I.isObs i e = false := by
  simp [obs]

@[simp]
lemma obs_eq_some_iff (I : FinCoDiagInstance) (i : Fin I.numAgents) (e e' : Fin I.eventCount) :
    I.obs i e = some e' ↔ I.isObs i e = true ∧ e = e' := by
  simp [obs]

/-- Deadlock-freeness and per-agent unobservable divergence-freeness for a `FinCoDiagInstance`. -/
def IsDeadlockFreeAndDivergenceFree (I : FinCoDiagInstance) : Prop :=
  I.toLFSA.IsDeadlockFree ∧
    ∀ i : Fin I.numAgents, I.toLFSA.IsDivergenceFree {e | I.isObs i e = false}

/-- Definitional unfolding of `FinCoDiagInstance.IsDeadlockFreeAndDivergenceFree`. -/
lemma isDeadlockFreeAndDivergenceFree_def (I : FinCoDiagInstance) :
    I.IsDeadlockFreeAndDivergenceFree =
      (I.toLFSA.IsDeadlockFree ∧
        ∀ i : Fin I.numAgents, I.toLFSA.IsDivergenceFree {e | I.isObs i e = false}) := rfl

end FinCoDiagInstance

/-- The language (set of positive instances) of co-diagnosable `FinCoDiagInstance`s. -/
def coDiagnosableLanguage : Set FinCoDiagInstance :=
  {I | IsCoDiagnosable I.toLFSA.language I.faultEvents I.obs}

/-- The language of deadlock-free and divergence-free co-diagnosable `FinCoDiagInstance`s. -/
def deadlockDivergenceFreeCoDiagnosableLanguage : Set FinCoDiagInstance :=
  {I | I.IsDeadlockFreeAndDivergenceFree ∧ IsCoDiagnosable I.toLFSA.language I.faultEvents I.obs}

@[simp, grind =]
lemma mem_coDiagnosableLanguage_iff {I : FinCoDiagInstance} :
    I ∈ coDiagnosableLanguage ↔ IsCoDiagnosable I.toLFSA.language I.faultEvents I.obs :=
  Iff.rfl

@[simp, grind =]
lemma mem_deadlockDivergenceFreeCoDiagnosableLanguage_iff {I : FinCoDiagInstance} :
    I ∈ deadlockDivergenceFreeCoDiagnosableLanguage ↔
      I.IsDeadlockFreeAndDivergenceFree ∧ IsCoDiagnosable I.toLFSA.language I.faultEvents I.obs :=
  Iff.rfl

lemma deadlockDivergenceFreeCoDiagnosableLanguage_subset :
    deadlockDivergenceFreeCoDiagnosableLanguage ⊆ coDiagnosableLanguage :=
  fun _ h => h.2

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Transition table for a 4-state, 4-event automaton with two fault branches (`0 —3→ 1 —0→ 2`
and `0 —3→ 3 —1→ 2`) and one normal branch (`0 —2→ 2`), with a `2`-self-loop on state `2`.
Event `3` is the fault event, event `0` is observed only by agent `0`, event `1` is observed only
by agent `1`, and event `2` is observed by both agents. -/
def coDiagWitnessStep (x e y : Fin 4) : Bool :=
  (x == 0 && e == 3 && y == 1) ||
  (x == 1 && e == 0 && y == 2) ||
  (x == 0 && e == 3 && y == 3) ||
  (x == 3 && e == 1 && y == 2) ||
  (x == 0 && e == 2 && y == 2) ||
  (x == 2 && e == 2 && y == 2)

private def witnessLFSA : LFSA (Fin 4) (Fin 4) where
  step x e := {y | coDiagWitnessStep x e y = true}
  init := 0

/-- A concrete 2-agent `FinCoDiagInstance` that is deadlock-free, divergence-free, and
co-diagnosable (`∈ deadlockDivergenceFreeCoDiagnosableLanguage`), while neither agent alone can
diagnose the fault. -/
def coDiagWitness : FinCoDiagInstance where
  stateCount := 4
  eventCount := 4
  numAgents := 2
  step := coDiagWitnessStep
  init := 0
  isFault e := e == 3
  isObs i e := if i == 0 then (e == 0 || e == 2) else (e == 1 || e == 2)

/-- A concrete 1-agent `FinCoDiagInstance` obtained from `coDiagWitness` by restricting to agent
`0`; its language is not diagnosable (`∉ coDiagnosableLanguage`). -/
def nonDiagWitness : FinCoDiagInstance where
  stateCount := 4
  eventCount := 4
  numAgents := 1
  step := coDiagWitnessStep
  init := 0
  isFault e := e == 3
  isObs _ e := e == 0 || e == 2

/-- A concrete 1-agent diagnosable `FinCoDiagInstance` obtained from `coDiagWitness` by equipping
the single agent with all non-fault observations (`{0, 1, 2}`). -/
def diagWitness : FinCoDiagInstance where
  stateCount := 4
  eventCount := 4
  numAgents := 1
  step := coDiagWitnessStep
  init := 0
  isFault e := e == 3
  isObs _ e := e != 3

/-- A concrete `EpsLFSA` with an explicit silent ε-transition `0 —none→ 1` followed by a
labeled self-loop `1 —some ()→ 1`. -/
def epsLFSAWitness : EpsLFSA Unit (Fin 2) where
  step x a :=
    match x.val, a with
    | 0, none => {1}
    | 1, some () => {1}
    | _, _ => ∅
  init := 0

private lemma witnessLFSA_eval_subset (w : List (Fin 4)) :
    ∀ x ∈ witnessLFSA.toNFA.eval w,
      (x = 0 ∧ w = []) ∨
      ((x = 1 ∨ x = 3) ∧ w = [3]) ∨
      (x = 2 ∧ ∃ k : ℕ,
        w = [3, 0] ++ List.replicate k 2 ∨
        w = [3, 1] ++ List.replicate k 2 ∨
        w = [2] ++ List.replicate k 2) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro x hx
    simp only [NFA.eval_nil, LFSA.toNFA_start, witnessLFSA, Set.mem_singleton_iff] at hx
    exact Or.inl ⟨hx, rfl⟩
  | append_singleton w e ih =>
    intro y hy
    rw [NFA.eval_append_singleton, NFA.mem_stepSet, LFSA.toNFA_step] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    have hstep : coDiagWitnessStep x e y = true := hxy
    rcases ih x hx with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ | ⟨rfl, k, hw⟩
    · fin_cases e <;> fin_cases y <;> simp [coDiagWitnessStep] at hstep
      · exact Or.inr (Or.inr ⟨by decide, 0, Or.inr (Or.inr rfl)⟩)
      · exact Or.inr (Or.inl ⟨Or.inl (by decide), rfl⟩)
      · exact Or.inr (Or.inl ⟨Or.inr (by decide), rfl⟩)
    · fin_cases e <;> fin_cases y <;> simp [coDiagWitnessStep] at hstep
      exact Or.inr (Or.inr ⟨by decide, 0, Or.inl rfl⟩)
    · fin_cases e <;> fin_cases y <;> simp [coDiagWitnessStep] at hstep
      exact Or.inr (Or.inr ⟨by decide, 0, Or.inr (Or.inl rfl)⟩)
    · fin_cases e <;> fin_cases y <;> simp [coDiagWitnessStep] at hstep
      refine Or.inr (Or.inr ⟨by decide, k + 1, ?_⟩)
      rcases hw with rfl | rfl | rfl
      · exact Or.inl (by simp [List.replicate_succ'])
      · exact Or.inr (Or.inl (by simp [List.replicate_succ']))
      · exact Or.inr (Or.inr (by simp [List.replicate_succ']))

private lemma witnessLFSA_eval_replicate_two {w : List (Fin 4)}
    (hx : 2 ∈ witnessLFSA.toNFA.eval w) (k : ℕ) :
    2 ∈ witnessLFSA.toNFA.eval (w ++ List.replicate k 2) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, NFA.eval_append_singleton,
      NFA.mem_stepSet, LFSA.toNFA_step]
    exact ⟨2, ih, by change coDiagWitnessStep 2 2 2 = true; decide⟩

private lemma witnessLFSA_fault1_mem (k : ℕ) :
    [3, 1] ++ List.replicate k 2 ∈ witnessLFSA.language := by
  rw [LFSA.mem_language_iff_exists_eval]
  refine ⟨2, witnessLFSA_eval_replicate_two ?_ k⟩
  change 2 ∈ witnessLFSA.toNFA.eval ([3] ++ [1])
  rw [NFA.eval_append_singleton, NFA.mem_stepSet, LFSA.toNFA_step]
  refine ⟨3, ?_, by change coDiagWitnessStep 3 1 2 = true; decide⟩
  rw [NFA.eval_singleton, LFSA.toNFA_start, witnessLFSA, NFA.stepSet_singleton]
  change coDiagWitnessStep 0 3 3 = true; decide

private lemma witnessLFSA_normal_mem (k : ℕ) :
    List.replicate k 2 ∈ witnessLFSA.language := by
  cases k with
  | zero => simp
  | succ k =>
    rw [LFSA.mem_language_iff_exists_eval]
    refine ⟨2, ?_⟩
    have heq : List.replicate (k + 1) (2 : Fin 4) = [2] ++ List.replicate k 2 := by
      simp [List.replicate_succ]
    rw [heq]
    refine witnessLFSA_eval_replicate_two ?_ k
    rw [NFA.eval_singleton, LFSA.toNFA_start, witnessLFSA, NFA.stepSet_singleton]
    change coDiagWitnessStep 0 2 2 = true; decide

private lemma getLast?_append_replicate_two (p : List (Fin 4)) (hp : p.getLast? ≠ some 3)
    (k : ℕ) : (p ++ List.replicate k 2).getLast? ≠ some 3 := by
  cases k with
  | zero => simpa using hp
  | succ k =>
    rw [List.replicate_succ', ← List.append_assoc,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
    decide

private lemma witnessLFSA_eq_three_of_endsInFault {s : List (Fin 4)}
    (hsL : s ∈ witnessLFSA.language) (hs : EndsInFault {e : Fin 4 | (e == 3) = true} s) :
    s = [3] := by
  obtain ⟨s₀, e, he, rfl⟩ := hs
  have he3 : e = 3 := by fin_cases e <;> simp at he ⊢
  subst he3
  rw [LFSA.mem_language_iff_exists_eval] at hsL
  obtain ⟨x, hx⟩ := hsL
  have hlast3 : (s₀ ++ [3]).getLast? = some 3 := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
  rcases witnessLFSA_eval_subset (s₀ ++ [3]) x hx with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, k, hw⟩
  · cases s₀ <;> simp at h
  · exact h
  · rcases hw with h | h | h
    · exact absurd (h ▸ hlast3) (getLast?_append_replicate_two [3, 0] (by decide) k)
    · exact absurd (h ▸ hlast3) (getLast?_append_replicate_two [3, 1] (by decide) k)
    · exact absurd (h ▸ hlast3) (getLast?_append_replicate_two [2] (by decide) k)

private lemma obsProj_two_replicate (obs : Fin 4 → Option (Fin 4)) (h2 : obs 2 = some 2) (m : ℕ) :
    obsProj obs ([2] ++ List.replicate m 2) = List.replicate (m + 1) 2 := by
  induction m with
  | zero => simp [obsProj, h2]
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc, obsProj_append, ih, List.replicate_succ']
    simp [obsProj, h2, List.replicate_succ', List.append_assoc]

private lemma not_mem_two_replicate_of_mem_obsProj {obs : Fin 4 → Option (Fin 4)}
    (h2 : obs 2 = some 2) {e : Fin 4} (he2 : e ≠ 2) {m : ℕ}
    (hmem : e ∈ obsProj obs ([2] ++ List.replicate m 2)) : False := by
  rw [obsProj_two_replicate obs h2 m, List.mem_replicate] at hmem
  exact he2 hmem.2

private def witnessRank (i : Fin 2) (x : Fin 4) : ℕ :=
  if i == 0 then
    match x.val with | 0 => 2 | 3 => 1 | _ => 0
  else
    match x.val with | 0 => 2 | 1 => 1 | _ => 0

private lemma witnessRank_lt_of_step {i : Fin 2} {x y : Fin 4} {e : Fin 4}
    (hstep : coDiagWitnessStep x e y = true) (hunobs : coDiagWitness.isObs i e = false) :
    witnessRank i y < witnessRank i x := by
  fin_cases i <;> fin_cases x <;> fin_cases e <;> fin_cases y <;>
    simp [coDiagWitness, coDiagWitnessStep, witnessRank] at hunobs hstep ⊢

private lemma coDiagWitness_isDeadlockFree : coDiagWitness.toLFSA.IsDeadlockFree := by
  dsimp only [coDiagWitness, FinCoDiagInstance.toLFSA]
  rw [LFSA.isDeadlockFree_iff]
  intro w x _
  fin_cases x
  · exact ⟨2, 2, by change coDiagWitnessStep 0 2 2 = true; decide⟩
  · exact ⟨0, 2, by change coDiagWitnessStep 1 0 2 = true; decide⟩
  · exact ⟨2, 2, by change coDiagWitnessStep 2 2 2 = true; decide⟩
  · exact ⟨1, 2, by change coDiagWitnessStep 3 1 2 = true; decide⟩

private lemma coDiagWitness_isDivergenceFree (i : Fin coDiagWitness.numAgents) :
    coDiagWitness.toLFSA.IsDivergenceFree {e | coDiagWitness.isObs i e = false} := by
  have hdec : ∀ (x y : Fin 4) (u : List (Fin 4)), u ≠ [] →
      (∀ e ∈ u, coDiagWitness.isObs i e = false) →
      y ∈ witnessLFSA.toNFA.evalFrom {x} u → witnessRank i y < witnessRank i x := by
    intro x y u hu hunobs hy
    induction u using List.reverseRecOn generalizing y with
    | nil => exact absurd rfl hu
    | append_singleton u' e ih =>
      rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet, LFSA.toNFA_step] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      have he : coDiagWitness.isObs i e = false := hunobs e (by simp)
      have hlt : witnessRank i y < witnessRank i z := witnessRank_lt_of_step hzy he
      by_cases hu' : u' = []
      · subst hu'
        simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at hz
        rwa [hz] at hlt
      · exact Nat.lt_trans hlt (ih z hu' (fun a ha => hunobs a (by simp [ha])) hz)
  intro x _ u hu hunobs hx_loop
  change x ∈ witnessLFSA.toNFA.evalFrom {x} u at hx_loop
  exact Nat.lt_irrefl _ (hdec x x u hu hunobs hx_loop)

private lemma witnessLFSA_isCoDiagnosable {m : ℕ} (obs : Fin m → Fin 4 → Option (Fin 4))
    (h3 : ∀ i, obs i 3 = none) (h2 : ∀ i, obs i 2 = some 2)
    (h0 : ∃ i₀, obs i₀ 0 = some 0) (h1 : ∃ i₁, obs i₁ 1 = some 1) :
    IsCoDiagnosable witnessLFSA.language {e : Fin 4 | (e == 3) = true} obs := by
  refine ⟨1, fun s hsL hs t hst ht => ?_⟩
  have hs_eq : s = [3] := witnessLFSA_eq_three_of_endsInFault hsL hs
  subst hs_eq
  rw [LFSA.mem_language_iff_exists_eval] at hst
  obtain ⟨x, hx⟩ := hst
  have hdisj : ∀ (i : Fin m) (a : Fin 4), a ≠ 2 → obs i a = some a →
      a ∈ obsProj (obs i) ([3] ++ t) →
      ∀ ω ∈ witnessLFSA.language, obsProj (obs i) ω = obsProj (obs i) ([3] ++ t) →
        HasFault {e : Fin 4 | (e == 3) = true} ω := by
    intro i a ha2 hia ha_mem ω hω hobs
    rw [← hobs] at ha_mem
    rw [LFSA.mem_language_iff_exists_eval] at hω
    obtain ⟨y, hy⟩ := hω
    rcases witnessLFSA_eval_subset ω y hy with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, k, hw⟩
    · simp at ha_mem
    · exact ⟨3, by simp, by decide⟩
    · rcases hw with rfl | rfl | rfl
      · exact ⟨3, by simp, by decide⟩
      · exact ⟨3, by simp, by decide⟩
      · exact absurd ha_mem (not_mem_two_replicate_of_mem_obsProj (h2 i) ha2)
  rcases witnessLFSA_eval_subset ([3] ++ t) x hx with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, k, hw⟩
  · simp at h
  · rw [List.singleton_append, List.cons.injEq] at h
    rcases h with ⟨_, rfl⟩
    simp at ht
  · rcases hw with h | h | h
    · obtain ⟨i₀, hi₀⟩ := h0
      refine ⟨i₀, hdisj i₀ 0 (by decide) hi₀ ?_⟩
      rw [h]; simp [obsProj, h3 i₀, hi₀]
    · obtain ⟨i₁, hi₁⟩ := h1
      refine ⟨i₁, hdisj i₁ 1 (by decide) hi₁ ?_⟩
      rw [h]; simp [obsProj, h3 i₁, hi₁]
    · have h0' := congrArg (·[0]?) h
      simp at h0'

/-- `coDiagWitness` belongs to `deadlockDivergenceFreeCoDiagnosableLanguage`. -/
theorem coDiagWitness_mem_deadlockDivergenceFreeCoDiagnosableLanguage :
    coDiagWitness ∈ deadlockDivergenceFreeCoDiagnosableLanguage := by
  refine ⟨⟨coDiagWitness_isDeadlockFree, coDiagWitness_isDivergenceFree⟩, ?_⟩
  dsimp only [coDiagWitness, FinCoDiagInstance.toLFSA, FinCoDiagInstance.faultEvents,
    FinCoDiagInstance.obs]
  exact witnessLFSA_isCoDiagnosable _
    (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide)
    ⟨0, by decide⟩ ⟨1, by decide⟩

/-- `coDiagWitness` belongs to `coDiagnosableLanguage`. -/
theorem coDiagWitness_mem_coDiagnosableLanguage :
    coDiagWitness ∈ coDiagnosableLanguage :=
  deadlockDivergenceFreeCoDiagnosableLanguage_subset
    coDiagWitness_mem_deadlockDivergenceFreeCoDiagnosableLanguage

/-- Single-agent projection (`0`) cannot diagnose `nonDiagWitness`. -/
theorem nonDiagWitness_not_isDiagnosable :
    ¬ IsDiagnosable nonDiagWitness.toLFSA.language nonDiagWitness.faultEvents
      (nonDiagWitness.obs (0 : Fin 1)) := by
  dsimp only [nonDiagWitness, FinCoDiagInstance.toLFSA, FinCoDiagInstance.faultEvents,
    FinCoDiagInstance.obs]
  rintro ⟨n, hn⟩
  have hs : ([3] : List (Fin 4)) ∈ witnessLFSA.language :=
    witnessLFSA.mem_language_of_prefix
      (List.prefix_append [3] ([1] ++ List.replicate n 2)) (witnessLFSA_fault1_mem n)
  have hsend : EndsInFault {e : Fin 4 | (e == 3) = true} [3] := ⟨[], 3, by decide, rfl⟩
  have hst : ([3] : List (Fin 4)) ++ (1 :: List.replicate n 2) ∈ witnessLFSA.language := by
    simpa using witnessLFSA_fault1_mem n
  have hω : List.replicate n (2 : Fin 4) ∈ witnessLFSA.language := witnessLFSA_normal_mem n
  have hobs :
      obsProj (fun e : Fin 4 => if (e == 0 || e == 2) = true then some e else none)
        (List.replicate n 2) =
      obsProj (fun e : Fin 4 => if (e == 0 || e == 2) = true then some e else none)
        ([3] ++ (1 :: List.replicate n 2)) := by
    simp [obsProj]
  have hfault := hn [3] hs hsend (1 :: List.replicate n 2) hst (by simp)
    (List.replicate n 2) hω hobs
  obtain ⟨e, he, hfe⟩ := hfault
  rw [List.mem_replicate] at he
  rw [he.2] at hfe
  exact absurd hfe (by decide)

/-- `nonDiagWitness` does not belong to `coDiagnosableLanguage`. -/
theorem nonDiagWitness_not_mem_coDiagnosableLanguage :
    nonDiagWitness ∉ coDiagnosableLanguage := by
  rw [mem_coDiagnosableLanguage_iff]
  have h := nonDiagWitness_not_isDiagnosable
  dsimp only [nonDiagWitness, FinCoDiagInstance.toLFSA, FinCoDiagInstance.faultEvents,
    FinCoDiagInstance.obs] at h ⊢
  rwa [isCoDiagnosable_one_iff]

/-- Equipped with all non-fault events, `diagWitness` is diagnosable. -/
theorem diagWitness_isDiagnosable :
    IsDiagnosable diagWitness.toLFSA.language diagWitness.faultEvents
      (diagWitness.obs (0 : Fin 1)) := by
  dsimp only [diagWitness, FinCoDiagInstance.toLFSA, FinCoDiagInstance.faultEvents,
    FinCoDiagInstance.obs]
  rw [← isCoDiagnosable_one_iff]
  exact witnessLFSA_isCoDiagnosable _
    (fun i => by fin_cases i; decide)
    (fun i => by fin_cases i; decide)
    ⟨0, by decide⟩ ⟨0, by decide⟩

/-- The trace `[()]` belongs to `epsLFSAWitness.language`. -/
theorem singleton_unit_mem_epsLFSAWitness : [()] ∈ epsLFSAWitness.language := by
  rw [EpsLFSA.mem_language_iff_exists_path]
  refine ⟨1, [none, some ()], rfl, ?_⟩
  exact εNFA.IsPath.cons 1 0 1 none [some ()]
    (by simp [epsLFSAWitness, EpsLFSA.toEpsNFA])
    (εNFA.IsPath.singleton epsLFSAWitness.toEpsNFA
      (by simp [epsLFSAWitness, EpsLFSA.toEpsNFA]))

end Witnesses

end Diagnosability
