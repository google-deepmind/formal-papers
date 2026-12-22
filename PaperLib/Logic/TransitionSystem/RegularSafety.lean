module

public import PaperLib.Logic.Temporal.Syntax
public import PaperLib.Logic.TransitionSystem.Defs
public import Mathlib.Computability.NFA

/-!
# Regular Safety Properties, Product Transition Systems, and Reachability

This module develops state- and action-labeled transition systems (`LabelledTS`), finite paths and
traces, synchronous products with nondeterministic finite automata (`LabelledTS.prodNFA`),
reachability reduction for regular safety verification, two-state invariant-violation automata
(`NFA.invariantViolation`, `NFA.invariantFirstViolation`) with propositional LTL state invariants
(`LTL.Formula.always`), and a sound and complete computable finite-state forward depth-first search
(`LabelledTS.dfsFindPath`).

## Main declarations

- `LabelledTS`, `LabelledTS.Path`, `LabelledTS.Path.trace`, `LabelledTS.Path.states`,
  `LabelledTS.Path.append`, `LabelledTS.Path.take`, `LabelledTS.tracesFin`, `LabelledTS.Reachable`.
- `LabelledTS.prodNFA`, `LabelledTS.prodNFAPathEquiv`, `LabelledTS.prodNFA_path_iff`,
  `LabelledTS.exists_prodNFA_path_iff`, `LabelledTS.prodNFA_reachable_iff`,
  `LabelledTS.exists_trace_mem_accepts_iff_reachable_accept`,
  `LabelledTS.disjoint_tracesFin_accepts_iff`.
- `NFA.invariantViolation`, `NFA.mem_accepts_invariantViolation_iff`,
  `NFA.invariantFirstViolation`, `NFA.mem_accepts_invariantFirstViolation_iff`,
  `LabelledTS.exists_trace_mem_invariantFirstViolation_iff`.
- `LTL.Formula.IsStateFormula`, `LTL.Formula.IsStateFormula.satisfiesSet_iff`,
  `LTL.Formula.IsStateFormula.satisfiesSet_always_iff`,
  `LTL.Formula.IsStateFormula.forall_concat_not_satisfiesSet_always_iff`,
  `LabelledTS.IsInfRun`, `LabelledTS.IsInfRun.satisfiesSet_always_of_disjoint_invariantViolation`,
  `LabelledTS.forall_isInfRun_satisfiesSet_always_iff`.
- `LabelledTS.dfsFindPath`, `LabelledTS.dfsFindPath_sound`,
  `LabelledTS.dfsFindPath_sound_of_target_false`, `LabelledTS.dfsFindPath_complete`,
  `LabelledTS.dfsFindPath_isSome_iff`, `LabelledTS.dfsFindPath_eq_none_iff`,
  `LabelledTS.prodInvariantSucc`, `LabelledTS.mem_prodInvariantSucc_iff`,
  `LabelledTS.prodInvariantInits`, `LabelledTS.mem_prodInvariantInits_iff`,
  `LabelledTS.dfsFindPath_prodInvariant_sound`, `LabelledTS.dfsFindPath_prodInvariant_eq_none_iff`.

## References

* Related mechanization: Isabelle/HOL (Archive of Formal Proofs): Esparza, Lammich, Neumann, &
  Nipkow (2013/2014), CAVA LTL Model Checker (CAVA_LTL_Modelchecker / DFS_Framework)
* Christopher Chandler, Bernd Porr, Alice Miller, Giulia Lafratta, *Model Checking for
  Closed-Loop Robot Reactive Planning*, arXiv:2311.09780 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

universe u v w r

/-! ### Labeled transition systems with atomic-proposition state labelings -/

/-- A state-labeled and action-labeled transition system over states `S`, actions `Act`, and
atomic propositions `AP`. Finiteness is not baked into the structure. -/
@[ext]
structure LabelledTS (S : Type u) (Act : Type v) (AP : Type w) where
  /-- Action-indexed binary transition relations on states. -/
  trans : Act → SetRel S S
  /-- Set of initial states. -/
  init : Set S
  /-- State labeling assigning atomic propositions to each state. -/
  label : S → Set AP

namespace LabelledTS

/-- Default empty transition system instance for `LabelledTS`. -/
instance (S : Type u) (Act : Type v) (AP : Type w) : Inhabited (LabelledTS S Act AP) :=
  ⟨⟨fun _ => ∅, ∅, fun _ => ∅⟩⟩

section PathsAndTraces

variable {S : Type u} {Act : Type v} {AP : Type w}

/-- Concrete finite action-labeled path from `s` to `t` along `acts` in a `LabelledTS`. -/
inductive Path (TS : LabelledTS S Act AP) : S → S → List Act → Type (max u v) where
  /-- Empty path of length zero at state `s`. -/
  | nil (s : S) : Path TS s s []
  /-- Prepend a single `a`-transition `(s, t) ∈ TS.trans a` to a path from `t` to `u`. -/
  | cons {s t u : S} (a : Act) {acts : List Act} :
      (s, t) ∈ TS.trans a → Path TS t u acts → Path TS s u (a :: acts)

section PathAPI

variable {TS : LabelledTS S Act AP}

/-- Destination state labels along a path, excluding the starting state. -/
def Path.stepLabels : ∀ {s t : S} {acts : List Act}, TS.Path s t acts → List (Set AP)
  | _, _, _, .nil _ => []
  | _, _, _, .cons (t := t) _ _ p => TS.label t :: p.stepLabels

@[simp, grind =] theorem Path.stepLabels_nil (s : S) :
    (Path.nil s : TS.Path s s []).stepLabels = [] := rfl

@[simp, grind =] theorem Path.stepLabels_cons {s t u : S} (a : Act) {acts : List Act}
    (h : (s, t) ∈ TS.trans a) (p : TS.Path t u acts) :
    (Path.cons a h p).stepLabels = TS.label t :: p.stepLabels := rfl

/-- Finite trace of a path, starting at `TS.label s` and recording `TS.label` along the path. -/
def Path.trace {s t : S} {acts : List Act} (p : TS.Path s t acts) : List (Set AP) :=
  TS.label s :: p.stepLabels

/-- Definitional unfolding of `LabelledTS.Path.trace`. -/
lemma Path.trace_def {s t : S} {acts : List Act} (p : TS.Path s t acts) :
    p.trace = TS.label s :: p.stepLabels := rfl

@[simp, grind =] theorem Path.trace_nil (s : S) :
    (Path.nil s : TS.Path s s []).trace = [TS.label s] := rfl

@[simp, grind =] theorem Path.trace_cons {s t u : S} (a : Act) {acts : List Act}
    (h : (s, t) ∈ TS.trans a) (p : TS.Path t u acts) :
    (Path.cons a h p).trace = TS.label s :: p.trace := rfl

@[simp, grind =] theorem Path.length_stepLabels {s t : S} {acts : List Act}
    (p : TS.Path s t acts) : p.stepLabels.length = acts.length := by induction p <;> simp [*]

@[simp, grind =] theorem Path.length_trace {s t : S} {acts : List Act} (p : TS.Path s t acts) :
    p.trace.length = acts.length + 1 := by simp [Path.trace]

@[simp] theorem Path.trace_ne_nil {s t : S} {acts : List Act} (p : TS.Path s t acts) :
    p.trace ≠ [] := by simp [Path.trace]

/-- Complete sequence of states visited along a path from `s` to `t`. -/
def Path.states : ∀ {s t : S} {acts : List Act}, TS.Path s t acts → List S
  | s, _, _, .nil _ => [s]
  | s, _, _, .cons _ _ p => s :: p.states

/-- Definitional unfolding of `LabelledTS.Path.states` on `nil`. -/
lemma Path.states_def (s : S) : (Path.nil s : TS.Path s s []).states = [s] := rfl

@[simp, grind =] theorem Path.states_nil (s : S) :
    (Path.nil s : TS.Path s s []).states = [s] := rfl

@[simp, grind =] theorem Path.states_cons {s t u : S} (a : Act) {acts : List Act}
    (h : (s, t) ∈ TS.trans a) (p : TS.Path t u acts) :
    (Path.cons a h p).states = s :: p.states := rfl

@[simp, grind =] theorem Path.length_states {s t : S} {acts : List Act} (p : TS.Path s t acts) :
    p.states.length = acts.length + 1 := by induction p <;> simp [*]

@[simp] theorem Path.states_ne_nil {s t : S} {acts : List Act} (p : TS.Path s t acts) :
    p.states ≠ [] := by cases p <;> simp

@[simp] theorem Path.target_mem_states {s t : S} {acts : List Act} (p : TS.Path s t acts) :
    t ∈ p.states := by induction p <;> simp [*]

@[simp, grind =] theorem Path.map_label_states {s t : S} {acts : List Act}
    (p : TS.Path s t acts) : p.states.map TS.label = p.trace := by induction p <;> simp [*]

@[simp] theorem Path.getLast_states {s t : S} {acts : List Act} (p : TS.Path s t acts) :
    p.states.getLast p.states_ne_nil = t := by
  induction p with
  | nil _ => rfl
  | cons _ _ p' ih => simp [List.getLast_cons p'.states_ne_nil, ih]

@[simp] theorem Path.trace_getLast {s t : S} {acts : List Act} (p : TS.Path s t acts) :
    p.trace.getLast p.trace_ne_nil = TS.label t := by
  induction p with
  | nil _ => rfl
  | cons _ _ p' ih => simp [List.getLast_cons p'.trace_ne_nil, ih]

/-- Concatenation of compatible finite paths. -/
def Path.append {s t u : S} {acts₁ acts₂ : List Act} :
    TS.Path s t acts₁ → TS.Path t u acts₂ → TS.Path s u (acts₁ ++ acts₂)
  | .nil _, q => q
  | .cons a h p, q => .cons a h (p.append q)

@[simp, grind =] theorem Path.append_nil_left {s t : S} {acts : List Act} (p : TS.Path s t acts) :
    (Path.nil s).append p = p := rfl

@[simp, grind =] theorem Path.append_cons {s t u v : S} (a : Act) {acts₁ acts₂ : List Act}
    (h : (s, t) ∈ TS.trans a) (p : TS.Path t u acts₁) (q : TS.Path u v acts₂) :
    (Path.cons a h p).append q = Path.cons a h (p.append q) := rfl

@[simp, grind =] theorem Path.stepLabels_append {s t u : S} {acts₁ acts₂ : List Act}
    (p : TS.Path s t acts₁) (q : TS.Path t u acts₂) :
    (p.append q).stepLabels = p.stepLabels ++ q.stepLabels := by induction p <;> simp [*]

@[simp, grind =] theorem Path.trace_append {s t u : S} {acts₁ acts₂ : List Act}
    (p : TS.Path s t acts₁) (q : TS.Path t u acts₂) :
    (p.append q).trace = p.trace ++ q.stepLabels := by simp [Path.trace]

/-- Prefix truncation of a finite path to at most `k` transitions. -/
def Path.take {s t : S} :
    ∀ {acts : List Act}, TS.Path s t acts → (k : ℕ) → Σ t' : S, TS.Path s t' (acts.take k)
  | _, _, 0 => ⟨s, .nil s⟩
  | _, .nil s, _ + 1 => ⟨s, .nil s⟩
  | _, .cons a h p, k + 1 => let res := p.take k; ⟨res.1, .cons a h res.2⟩

@[simp, grind =] theorem Path.trace_take {s t : S} {acts : List Act} (p : TS.Path s t acts)
    (k : ℕ) : (p.take k).2.trace = p.trace.take (k + 1) := by
  induction p generalizing k with
  | nil _ => cases k <;> rfl
  | cons _ _ _ ih => cases k with | zero => rfl | succ k => simp [Path.take, ih]

end PathAPI

variable (TS : LabelledTS S Act AP)

/-- Finite traces realized by initial finite path fragments of `TS` (all have length `≥ 1`). -/
def tracesFin : Set (List (Set AP)) :=
  {w | ∃ s ∈ TS.init, ∃ t : S, ∃ acts : List Act, ∃ p : TS.Path s t acts, p.trace = w}

/-- Definitional unfolding of `LabelledTS.tracesFin`. -/
lemma tracesFin_def : TS.tracesFin =
    {w | ∃ s ∈ TS.init, ∃ t : S, ∃ acts : List Act, ∃ p : TS.Path s t acts, p.trace = w} := rfl

theorem mem_tracesFin_iff {w : List (Set AP)} :
    w ∈ TS.tracesFin ↔
      ∃ s ∈ TS.init, ∃ t : S, ∃ acts : List Act, ∃ p : TS.Path s t acts, p.trace = w := Iff.rfl

/-- Every finite trace of `TS` is nonempty. -/
theorem mem_tracesFin_ne_nil {w : List (Set AP)} (hw : w ∈ TS.tracesFin) : w ≠ [] := by
  rcases hw with ⟨_, _, _, _, p, rfl⟩; exact p.trace_ne_nil

/-- Nonempty prefixes of finite traces in `TS.tracesFin` remain in `TS.tracesFin`. -/
theorem tracesFin_take_succ {w : List (Set AP)} (hw : w ∈ TS.tracesFin) (k : ℕ) :
    w.take (k + 1) ∈ TS.tracesFin := by
  rcases hw with ⟨s, hs, t, acts, p, rfl⟩
  exact ⟨s, hs, (p.take k).1, acts.take k, (p.take k).2, p.trace_take k⟩

/-- Reachability of state `t` in `TS` from some initial state in `TS.init`. -/
def Reachable (t : S) : Prop := ∃ s ∈ TS.init, ∃ acts : List Act, Nonempty (TS.Path s t acts)

/-- Definitional unfolding of `LabelledTS.Reachable`. -/
lemma reachable_def (t : S) :
    TS.Reachable t = (∃ s ∈ TS.init, ∃ acts : List Act, Nonempty (TS.Path s t acts)) := rfl

theorem reachable_iff {t : S} :
    TS.Reachable t ↔ ∃ s ∈ TS.init, ∃ acts : List Act, Nonempty (TS.Path s t acts) := Iff.rfl

/-- Any initial state of `TS` is reachable. -/
theorem Reachable.of_init {s : S} (hs : s ∈ TS.init) : TS.Reachable s := ⟨s, hs, [], ⟨.nil s⟩⟩

/-- Any target of a finite path starting in `TS.init` is reachable. -/
theorem Reachable.of_path {s t : S} {acts : List Act} (hs : s ∈ TS.init)
    (p : TS.Path s t acts) : TS.Reachable t := ⟨s, hs, acts, ⟨p⟩⟩

/-- One-step forward closure of reachability along any `a`-transition `(s, t) ∈ TS.trans a`. -/
theorem Reachable.step {s t : S} {a : Act} (hs : TS.Reachable s) (hst : (s, t) ∈ TS.trans a) :
    TS.Reachable t := by
  rcases hs with ⟨s₀, hs₀, acts, ⟨p⟩⟩
  exact ⟨s₀, hs₀, acts ++ [a], ⟨p.append (.cons a hst (.nil t))⟩⟩

private lemma exists_path_of_reflTransGen {s t : S}
    (h : Relation.ReflTransGen (fun u v => ∃ a : Act, (u, v) ∈ TS.trans a) s t) :
    ∃ acts : List Act, Nonempty (TS.Path s t acts) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], ⟨.nil t⟩⟩
  | head hstep _ ih =>
    rcases hstep with ⟨a, ha⟩; rcases ih with ⟨acts, ⟨p⟩⟩; exact ⟨a :: acts, ⟨.cons a ha p⟩⟩

/-- Unlabeled reflexive-transitive closure characterization of `LabelledTS.Reachable`. -/
theorem reachable_iff_exists_reflTransGen (t : S) :
    TS.Reachable t ↔
      ∃ s ∈ TS.init, Relation.ReflTransGen (fun u v => ∃ a : Act, (u, v) ∈ TS.trans a) s t := by
  constructor
  · rintro ⟨s, hs, acts, ⟨p⟩⟩; refine ⟨s, hs, ?_⟩; clear hs
    induction p with | nil _ => exact .refl | cons a h _ ih => exact .head ⟨a, h⟩ ih
  · rintro ⟨s, hs, hrtg⟩; obtain ⟨acts, hp⟩ := exists_path_of_reflTransGen TS hrtg
    exact ⟨s, hs, acts, hp⟩

/-- Every state visited along a path from a reachable state is reachable. -/
theorem mem_states_reachable_of_reachable {s t : S} {acts : List Act} (hs : TS.Reachable s)
    (p : TS.Path s t acts) : ∀ u ∈ p.states, TS.Reachable u := by
  induction p with
  | nil _ => intro u hu; simp only [Path.states_nil, List.mem_singleton] at hu; rwa [hu]
  | cons _ h _ ih =>
    intro u hu; simp only [Path.states_cons, List.mem_cons] at hu
    exact hu.elim (· ▸ hs) (ih (hs.step TS h) u)

/-- Every state visited by an initial path is reachable. -/
theorem mem_states_reachable {s t : S} {acts : List Act} (hs : s ∈ TS.init)
    (p : TS.Path s t acts) : ∀ u ∈ p.states, TS.Reachable u :=
  mem_states_reachable_of_reachable TS (Reachable.of_init TS hs) p

end PathsAndTraces

/-! ### Product transition system with an NFA and regular safety reduction -/

section ProductNFA

variable {S : Type u} {Act : Type v} {AP : Type w} {Q : Type r}

/-- Synchronous product `TS ⊗ A` of a labeled transition system `TS` and an `NFA` `A` over
`Set AP`. -/
def prodNFA (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q) : LabelledTS (S × Q) Act Q where
  trans α := {r | (r.1.1, r.2.1) ∈ TS.trans α ∧ r.2.2 ∈ A.step r.1.2 (TS.label r.2.1)}
  init := {p | p.1 ∈ TS.init ∧ ∃ q₀ ∈ A.start, p.2 ∈ A.step q₀ (TS.label p.1)}
  label p := {p.2}

/-- Definitional unfolding of `LabelledTS.prodNFA`. -/
lemma prodNFA_def (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q) :
    TS.prodNFA A =
      { trans := fun α =>
          {r | (r.1.1, r.2.1) ∈ TS.trans α ∧ r.2.2 ∈ A.step r.1.2 (TS.label r.2.1)}
        init := {p | p.1 ∈ TS.init ∧ ∃ q₀ ∈ A.start, p.2 ∈ A.step q₀ (TS.label p.1)}
        label := fun p => {p.2} } := rfl

@[simp, grind =] theorem mem_prodNFA_trans_iff (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q)
    {a : Act} {x y : S × Q} :
    (x, y) ∈ (TS.prodNFA A).trans a ↔
      (x.1, y.1) ∈ TS.trans a ∧ y.2 ∈ A.step x.2 (TS.label y.1) := Iff.rfl

@[simp, grind =] theorem mem_prodNFA_init_iff (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q)
    {x : S × Q} :
    x ∈ (TS.prodNFA A).init ↔
      x.1 ∈ TS.init ∧ ∃ q₀ ∈ A.start, x.2 ∈ A.step q₀ (TS.label x.1) := Iff.rfl

@[simp, grind =] theorem prodNFA_label (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q)
    (x : S × Q) : (TS.prodNFA A).label x = {x.2} := rfl

/-- Decompose a product path `(TS.prodNFA A).Path x y acts` into a `TS`-path and an `A`-path. -/
def prodNFAPathToPair (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q) :
    ∀ {x y : S × Q} {acts : List Act},
      (TS.prodNFA A).Path x y acts → Σ p : TS.Path x.1 y.1 acts, A.Path x.2 y.2 p.stepLabels
  | _, _, _, .nil x => ⟨.nil x.1, .nil x.2⟩
  | _, _, _, .cons (s := x) (t := z) (u := y) a h pp =>
    let res := prodNFAPathToPair TS A pp
    ⟨.cons a h.1 res.1, NFA.Path.cons z.2 x.2 y.2 (TS.label z.1) res.1.stepLabels h.2 res.2⟩

/-- Helper combining a zero-step NFA path with a `TS`-state into a product path. -/
def castProdNil (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q) (s : S) {q q' : Q} :
    A.Path q q' [] → (TS.prodNFA A).Path (s, q) (s, q') []
  | .nil q => .nil (s, q)

/-- Helper combining a single product step with a recursive builder. -/
def castProdCons (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q) {s s₁ t : S} (a : Act)
    {acts : List Act} (h : (s, s₁) ∈ TS.trans a) {hd : Set AP} {tl : List (Set AP)}
    (hhd : hd = TS.label s₁) {q' : Q}
    (sub : ∀ {q₁ : Q}, A.Path q₁ q' tl → (TS.prodNFA A).Path (s₁, q₁) (t, q') acts) {q : Q} :
    A.Path q q' (hd :: tl) → (TS.prodNFA A).Path (s, q) (t, q') (a :: acts)
  | .cons _ _ _ _ _ h₂ ap' => .cons a ⟨h, hhd ▸ h₂⟩ (sub ap')

@[simp] theorem castProdCons_cons (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q) {s s₁ t : S}
    (a : Act) {acts : List Act} (h : (s, s₁) ∈ TS.trans a) {hd : Set AP} {tl : List (Set AP)}
    (hhd : hd = TS.label s₁) {q₁ q q' : Q}
    (sub : ∀ {q₁ : Q}, A.Path q₁ q' tl → (TS.prodNFA A).Path (s₁, q₁) (t, q') acts)
    (h₂ : q₁ ∈ A.step q hd) (ap' : A.Path q₁ q' tl) :
    castProdCons TS A a h hhd sub (NFA.Path.cons q₁ q q' hd tl h₂ ap') =
      .cons a ⟨h, hhd ▸ h₂⟩ (sub ap') := rfl

/-- Combine a `TS`-path `p` and an `A`-path along `p.stepLabels` into a product path. -/
def pairToProdNFAPath (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q) :
    ∀ {s t : S} {acts : List Act} (p : TS.Path s t acts) {q q' : Q},
      A.Path q q' p.stepLabels → (TS.prodNFA A).Path (s, q) (t, q') acts
  | _, _, _, .nil s, _, _, ap => castProdNil TS A s ap
  | _, _, _, .cons a h p', _, _, ap => castProdCons TS A a h rfl (pairToProdNFAPath TS A p') ap

/-- Left inverse relating `pairToProdNFAPath` and `prodNFAPathToPair`. -/
theorem pairToProdNFAPath_prodNFAPathToPair (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q)
    {x y : S × Q} {acts : List Act} (pp : (TS.prodNFA A).Path x y acts) :
    pairToProdNFAPath TS A (prodNFAPathToPair TS A pp).1 (prodNFAPathToPair TS A pp).2 = pp := by
  induction pp with
  | nil _ => rfl
  | cons _ _ _ ih =>
    dsimp only [prodNFAPathToPair, pairToProdNFAPath]; rw [castProdCons_cons, ih]

/-- Right inverse relating `prodNFAPathToPair` and `pairToProdNFAPath`. -/
theorem prodNFAPathToPair_pairToProdNFAPath (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q)
    {s t : S} {acts : List Act} (p : TS.Path s t acts) {q q' : Q} (ap : A.Path q q' p.stepLabels) :
    prodNFAPathToPair TS A (pairToProdNFAPath TS A p ap) = ⟨p, ap⟩ := by
  induction p generalizing q with
  | nil _ => cases ap; rfl
  | cons _ _ _ ih =>
    cases ap with | cons _ _ _ _ _ _ ap' =>
      dsimp only [pairToProdNFAPath]; rw [castProdCons_cons]; dsimp only [prodNFAPathToPair]
      rw [ih ap']

/-- Explicit bijection between `(TS.prodNFA A).Path x y acts` and compatible `TS`/`A` path pairs. -/
def prodNFAPathEquiv (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q) (x y : S × Q)
    (acts : List Act) :
    (TS.prodNFA A).Path x y acts ≃ Σ p : TS.Path x.1 y.1 acts, A.Path x.2 y.2 p.stepLabels where
  toFun := prodNFAPathToPair TS A
  invFun pr := pairToProdNFAPath TS A pr.1 pr.2
  left_inv := pairToProdNFAPath_prodNFAPathToPair TS A
  right_inv pr := prodNFAPathToPair_pairToProdNFAPath TS A pr.1 pr.2

@[simp] theorem prodNFAPathEquiv_apply (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q)
    (x y : S × Q) (acts : List Act) (pp : (TS.prodNFA A).Path x y acts) :
    prodNFAPathEquiv TS A x y acts pp = prodNFAPathToPair TS A pp := rfl

@[simp] theorem prodNFAPathEquiv_symm_apply (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q)
    (x y : S × Q) (acts : List Act)
    (pr : Σ p : TS.Path x.1 y.1 acts, A.Path x.2 y.2 p.stepLabels) :
    (prodNFAPathEquiv TS A x y acts).symm pr = pairToProdNFAPath TS A pr.1 pr.2 := rfl

/-- Nonemptiness equivalence between product paths and compatible `TS`/`A` path pairs. -/
theorem prodNFA_path_iff (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q) (x y : S × Q)
    (acts : List Act) :
    Nonempty ((TS.prodNFA A).Path x y acts) ↔
      ∃ p : TS.Path x.1 y.1 acts, Nonempty (A.Path x.2 y.2 p.stepLabels) :=
  ⟨fun ⟨pp⟩ => let r := prodNFAPathToPair TS A pp; ⟨r.1, ⟨r.2⟩⟩,
   fun ⟨p, ⟨ap⟩⟩ => ⟨pairToProdNFAPath TS A p ap⟩⟩

/-- Initial product paths from `(TS.prodNFA A).init` to `(t, qf)` along `acts` correspond to
initial `TS`-paths `p` with an `A`-path from some `q₀ ∈ A.start` to `qf` along `p.trace`. -/
theorem exists_prodNFA_path_iff (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q)
    {t : S} {qf : Q} {acts : List Act} :
    (∃ x₀ ∈ (TS.prodNFA A).init, Nonempty ((TS.prodNFA A).Path x₀ (t, qf) acts)) ↔
      ∃ s₀ ∈ TS.init, ∃ p : TS.Path s₀ t acts, ∃ q₀ ∈ A.start, Nonempty (A.Path q₀ qf p.trace) := by
  constructor
  · rintro ⟨⟨s₀, q₁⟩, ⟨hs₀, q₀, hq₀, hstep⟩, ⟨pp⟩⟩
    obtain ⟨p, ap⟩ := prodNFAPathToPair TS A pp
    exact ⟨s₀, hs₀, p, q₀, hq₀, ⟨NFA.Path.cons q₁ q₀ qf (TS.label s₀) p.stepLabels hstep ap⟩⟩
  · rintro ⟨s₀, hs₀, p, q₀, hq₀, ⟨ap⟩⟩
    change A.Path q₀ qf (TS.label s₀ :: p.stepLabels) at ap
    cases ap with | cons q₁ _ _ _ _ hstep ap' =>
      exact ⟨(s₀, q₁), ⟨hs₀, q₀, hq₀, hstep⟩, ⟨pairToProdNFAPath TS A p ap'⟩⟩

/-- Reachability characterization in `TS.prodNFA A`. -/
theorem prodNFA_reachable_iff (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q) {t : S} {qf : Q} :
    (TS.prodNFA A).Reachable (t, qf) ↔
      ∃ s₀ ∈ TS.init, ∃ acts : List Act, ∃ p : TS.Path s₀ t acts,
        ∃ q₀ ∈ A.start, Nonempty (A.Path q₀ qf p.trace) := by
  constructor
  · rintro ⟨x₀, hx₀, acts, hpp⟩
    obtain ⟨s₀, hs₀, p, q₀, hq₀, hap⟩ := (exists_prodNFA_path_iff TS A).mp ⟨x₀, hx₀, hpp⟩
    exact ⟨s₀, hs₀, acts, p, q₀, hq₀, hap⟩
  · rintro ⟨s₀, hs₀, acts, p, q₀, hq₀, hap⟩
    obtain ⟨x₀, hx₀, hpp⟩ := (exists_prodNFA_path_iff TS A).mpr ⟨s₀, hs₀, p, q₀, hq₀, hap⟩
    exact ⟨x₀, hx₀, acts, hpp⟩

/-- Counterexample-trace characterization for regular safety via reachability in `TS.prodNFA A`:
a finite trace of `TS` is accepted by `A` iff an accepting product state is reachable. -/
theorem exists_trace_mem_accepts_iff_reachable_accept (TS : LabelledTS S Act AP)
    (A : NFA (Set AP) Q) :
    (∃ w ∈ TS.tracesFin, w ∈ A.accepts) ↔
      ∃ x : S × Q, (TS.prodNFA A).Reachable x ∧ x.2 ∈ A.accept := by
  constructor
  · rintro ⟨w, ⟨s₀, hs₀, t, acts, p, rfl⟩, hw⟩
    obtain ⟨q₀, hq₀, qf, hqf, hap⟩ := NFA.accepts_iff_exists_path.mp hw
    exact ⟨(t, qf), (prodNFA_reachable_iff TS A).mpr ⟨s₀, hs₀, acts, p, q₀, hq₀, hap⟩, hqf⟩
  · rintro ⟨⟨t, qf⟩, hreach, hqf⟩
    obtain ⟨s₀, hs₀, acts, p, q₀, hq₀, hap⟩ := (prodNFA_reachable_iff TS A).mp hreach
    exact ⟨p.trace, ⟨s₀, hs₀, t, acts, p, rfl⟩,
      NFA.accepts_iff_exists_path.mpr ⟨q₀, hq₀, qf, hqf, hap⟩⟩

/-- Product-automaton characterization of regular safety: `TS.tracesFin` is disjoint from
`A.accepts` iff no accepting product state is reachable in `TS.prodNFA A`. -/
theorem disjoint_tracesFin_accepts_iff (TS : LabelledTS S Act AP) (A : NFA (Set AP) Q) :
    Disjoint TS.tracesFin A.accepts ↔
      ∀ x : S × Q, (TS.prodNFA A).Reachable x → x.2 ∉ A.accept := by
  have hdisj : Disjoint TS.tracesFin A.accepts ↔ ∀ w ∈ TS.tracesFin, w ∉ A.accepts :=
    Set.disjoint_left (s := TS.tracesFin) (t := (A.accepts : Set (List (Set AP))))
  rw [hdisj]
  constructor
  · intro h x hx ha
    obtain ⟨w, hw, hwa⟩ := (exists_trace_mem_accepts_iff_reachable_accept TS A).mpr ⟨x, hx, ha⟩
    exact h w hw hwa
  · intro h w hw hwa
    obtain ⟨x, hx, hqf⟩ := (exists_trace_mem_accepts_iff_reachable_accept TS A).mp ⟨w, hw, hwa⟩
    exact h x hx hqf

end ProductNFA

end LabelledTS

/-! ### Two-state invariant-violation NFAs and LTL state-invariant safety -/

namespace NFA

section InvariantViolation

variable {AP : Type w}

/-- Shared two-state invariant-violation transition function parameterized by `true`-state
outgoing transitions `onTrue`. -/
noncomputable def invStep (inv : Set AP → Prop) (onTrue : Set Bool) : Bool → Set AP → Set Bool :=
  fun q a => by
    classical
    exact match q with | false => if inv a then {false} else {true} | true => onTrue

private lemma invStep_false_of_pos (inv : Set AP → Prop) (onTrue : Set Bool) {a : Set AP}
    (ha : inv a) : invStep inv onTrue false a = {false} := by
  classical
  change (if inv a then ({false} : Set Bool) else {true}) = {false}
  simp [ha]

private lemma invStep_false_of_neg (inv : Set AP → Prop) (onTrue : Set Bool) {a : Set AP}
    (ha : ¬ inv a) : invStep inv onTrue false a = {true} := by
  classical
  change (if inv a then ({false} : Set Bool) else {true}) = {true}
  simp [ha]

/-- Two-state NFA recognizing finite words containing at least one state label violating `inv`. -/
noncomputable def invariantViolation (inv : Set AP → Prop) : NFA (Set AP) Bool where
  step := invStep inv {true}
  start := {false}
  accept := {true}

/-- Definitional unfolding of `NFA.invariantViolation`. -/
lemma invariantViolation_def (inv : Set AP → Prop) :
    invariantViolation inv = { step := invStep inv {true}, start := {false}, accept := {true} } :=
  rfl

@[simp, grind =] theorem invariantViolation_start (inv : Set AP → Prop) :
    (invariantViolation inv).start = {false} := rfl

@[simp, grind =] theorem invariantViolation_accept (inv : Set AP → Prop) :
    (invariantViolation inv).accept = {true} := rfl

@[simp, grind =] theorem invariantViolation_step_true (inv : Set AP → Prop) (a : Set AP) :
    (invariantViolation inv).step true a = {true} := rfl

@[simp, grind =] theorem invariantViolation_step_false_of_pos (inv : Set AP → Prop)
    {a : Set AP} (ha : inv a) : (invariantViolation inv).step false a = {false} :=
  invStep_false_of_pos inv {true} ha

@[simp, grind =] theorem invariantViolation_step_false_of_neg (inv : Set AP → Prop)
    {a : Set AP} (ha : ¬ inv a) : (invariantViolation inv).step false a = {true} :=
  invStep_false_of_neg inv {true} ha

private theorem mem_evalFrom_invariantViolation_iff (inv : Set AP → Prop) (q : Bool)
    (w : List (Set AP)) :
    true ∈ (invariantViolation inv).evalFrom {q} w ↔ q = true ∨ ∃ a ∈ w, ¬ inv a := by
  induction w generalizing q with
  | nil => cases q <;> simp
  | cons a w ih =>
    cases q with
    | true => simp [NFA.evalFrom_cons, ih true]
    | false =>
      by_cases ha : inv a
      · simp [NFA.evalFrom_cons, invariantViolation_step_false_of_pos inv ha, ih false, ha]
      · simp [NFA.evalFrom_cons, invariantViolation_step_false_of_neg inv ha, ih true, ha]

/-- Exact language accepted by `NFA.invariantViolation inv`. -/
theorem mem_accepts_invariantViolation_iff (inv : Set AP → Prop)
    (w : List (Set AP)) : w ∈ (invariantViolation inv).accepts ↔ ∃ a ∈ w, ¬ inv a := by
  rw [NFA.mem_accepts, invariantViolation_start, invariantViolation_accept]
  simpa using mem_evalFrom_invariantViolation_iff inv false w

/-- Terminating two-state invariant-violation NFA with `step true _ = ∅`. -/
noncomputable def invariantFirstViolation (inv : Set AP → Prop) : NFA (Set AP) Bool where
  step := invStep inv ∅
  start := {false}
  accept := {true}

/-- Definitional unfolding of `NFA.invariantFirstViolation`. -/
lemma invariantFirstViolation_def (inv : Set AP → Prop) :
    invariantFirstViolation inv = { step := invStep inv ∅, start := {false}, accept := {true} } :=
  rfl

@[simp, grind =] theorem invariantFirstViolation_start (inv : Set AP → Prop) :
    (invariantFirstViolation inv).start = {false} := rfl

@[simp, grind =] theorem invariantFirstViolation_accept (inv : Set AP → Prop) :
    (invariantFirstViolation inv).accept = {true} := rfl

@[simp, grind =] theorem invariantFirstViolation_step_true (inv : Set AP → Prop) (a : Set AP) :
    (invariantFirstViolation inv).step true a = ∅ := rfl

@[simp, grind =] theorem invariantFirstViolation_step_false_of_pos (inv : Set AP → Prop)
    {a : Set AP} (ha : inv a) : (invariantFirstViolation inv).step false a = {false} :=
  invStep_false_of_pos inv ∅ ha

@[simp, grind =] theorem invariantFirstViolation_step_false_of_neg (inv : Set AP → Prop)
    {a : Set AP} (ha : ¬ inv a) : (invariantFirstViolation inv).step false a = {true} :=
  invStep_false_of_neg inv ∅ ha

/-- Evaluating `NFA.invariantFirstViolation inv` starting from `{true}`. -/
theorem evalFrom_invariantFirstViolation_true (inv : Set AP → Prop) (w : List (Set AP)) :
    (invariantFirstViolation inv).evalFrom {true} w = if w = [] then {true} else ∅ := by
  cases w with
  | nil => simp
  | cons a w =>
    simp only [NFA.evalFrom_cons, NFA.stepSet_singleton, invariantFirstViolation_step_true,
      List.cons_ne_nil, ↓reduceIte]
    induction w with | nil => rfl | cons _ _ ih => simp [NFA.evalFrom_cons, ih]

/-- Exact language accepted by `NFA.invariantFirstViolation inv`: words `xs ++ [a]` with `inv` on
`xs` and `¬ inv a`. -/
theorem mem_accepts_invariantFirstViolation_iff (inv : Set AP → Prop) (w : List (Set AP)) :
    w ∈ (invariantFirstViolation inv).accepts ↔
      ∃ xs : List (Set AP), ∃ a : Set AP, w = xs ++ [a] ∧ (∀ b ∈ xs, inv b) ∧ ¬ inv a := by
  rw [NFA.mem_accepts, invariantFirstViolation_start, invariantFirstViolation_accept]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  induction w with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, Bool.true_eq_false, false_iff]
    rintro ⟨xs, a, hnil, -⟩
    exact List.append_ne_nil_of_right_ne_nil xs (List.cons_ne_nil a []) hnil.symm
  | cons b w ih =>
    by_cases hb : inv b
    · rw [NFA.evalFrom_cons, NFA.stepSet_singleton,
        invariantFirstViolation_step_false_of_pos inv hb, ih]
      constructor
      · rintro ⟨xs, a, rfl, hxs, hna⟩
        exact ⟨b :: xs, a, rfl, fun c hc => (List.mem_cons.mp hc).elim (· ▸ hb) (hxs c), hna⟩
      · rintro ⟨xs, a, heq, hxs, hna⟩; cases xs with
        | nil => simp only [List.nil_append, List.cons.injEq] at heq; exact absurd (heq.1 ▸ hb) hna
        | cons x xs' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact ⟨xs', a, heq.2, fun c hc => hxs c (List.mem_cons_of_mem x hc), hna⟩
    · rw [NFA.evalFrom_cons, NFA.stepSet_singleton,
        invariantFirstViolation_step_false_of_neg inv hb, evalFrom_invariantFirstViolation_true]
      constructor
      · intro h; split_ifs at h with hw
        · subst hw; exact ⟨[], b, rfl, (fun _ hm => by cases hm), hb⟩
        · cases h
      · rintro ⟨xs, a, heq, hxs, _⟩; cases xs with
        | nil => simp only [List.nil_append, List.cons.injEq] at heq; simp [heq.2]
        | cons x _ =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact absurd (heq.1 ▸ hxs x List.mem_cons_self) hb

/-- Every word accepted by `NFA.invariantFirstViolation inv` is accepted by
`NFA.invariantViolation inv`. -/
theorem accepts_invariantFirstViolation_le (inv : Set AP → Prop) :
    (invariantFirstViolation inv).accepts ≤ (invariantViolation inv).accepts := by
  intro w hw; obtain ⟨_, a, rfl, _, hna⟩ := (mem_accepts_invariantFirstViolation_iff inv w).mp hw
  exact (mem_accepts_invariantViolation_iff inv _).mpr ⟨a, by simp, hna⟩

end InvariantViolation

end NFA

namespace LTL

namespace Formula

section StateFormula

variable {AP : Type w}

/-- Propositional state formulas in LTL: formulas without `next` or `untilOp`. -/
def IsStateFormula : Formula AP → Prop
  | .top | .bot | .atom _ => True
  | .and φ ψ | .or φ ψ => IsStateFormula φ ∧ IsStateFormula ψ
  | .neg φ => IsStateFormula φ
  | .next _ | .untilOp _ _ => False

/-- Definitional unfolding of `LTL.Formula.IsStateFormula`. -/
lemma isStateFormula_def (φ : Formula AP) :
    φ.IsStateFormula = match φ with
      | .top | .bot | .atom _ => True
      | .and ψ₁ ψ₂ | .or ψ₁ ψ₂ => ψ₁.IsStateFormula ∧ ψ₂.IsStateFormula
      | .neg ψ => ψ.IsStateFormula
      | .next _ | .untilOp _ _ => False := by cases φ <;> rfl

@[simp, grind =] theorem isStateFormula_top : (Formula.top : Formula AP).IsStateFormula ↔ True :=
  Iff.rfl

@[simp, grind =] theorem isStateFormula_bot : (Formula.bot : Formula AP).IsStateFormula ↔ True :=
  Iff.rfl

@[simp, grind =] theorem isStateFormula_atom (p : AP) : (Formula.atom p).IsStateFormula ↔ True :=
  Iff.rfl

@[simp, grind =] theorem isStateFormula_and (φ ψ : Formula AP) :
    (φ.and ψ).IsStateFormula ↔ φ.IsStateFormula ∧ ψ.IsStateFormula := Iff.rfl

@[simp, grind =] theorem isStateFormula_or (φ ψ : Formula AP) :
    (φ.or ψ).IsStateFormula ↔ φ.IsStateFormula ∧ ψ.IsStateFormula := Iff.rfl

@[simp, grind =] theorem isStateFormula_neg (φ : Formula AP) :
    φ.neg.IsStateFormula ↔ φ.IsStateFormula := Iff.rfl

@[simp, grind =] theorem isStateFormula_next (φ : Formula AP) :
    φ.next.IsStateFormula ↔ False := Iff.rfl

@[simp, grind =] theorem isStateFormula_untilOp (φ ψ : Formula AP) :
    (φ.untilOp ψ).IsStateFormula ↔ False := Iff.rfl

@[simp, grind =] theorem isStateFormula_imp (φ ψ : Formula AP) :
    (φ.imp ψ).IsStateFormula ↔ φ.IsStateFormula ∧ ψ.IsStateFormula := Iff.rfl

/-- Satisfaction of a propositional state formula on `u : ℕ → Set AP` depends only on `u 0`. -/
theorem IsStateFormula.satisfiesSet_iff {φ : Formula AP} (hφ : φ.IsStateFormula)
    (u : ℕ → Set AP) : SatisfiesSet u φ ↔ SatisfiesSet (fun _ => u 0) φ := by
  induction φ with
  | top | bot | atom _ => rfl
  | and _ _ ih₁ ih₂ =>
    simp only [satisfiesSet_def, satisfies_and] at *
    exact and_congr (ih₁ hφ.1) (ih₂ hφ.2)
  | or _ _ ih₁ ih₂ =>
    simp only [satisfiesSet_def, satisfies_or] at *
    exact or_congr (ih₁ hφ.1) (ih₂ hφ.2)
  | neg _ ih =>
    simp only [satisfiesSet_def, satisfies_neg] at *
    exact not_congr (ih hφ)
  | next _ | untilOp _ _ => exact False.elim hφ

/-- A trace `u` satisfies `□ φ` for a state formula `φ` iff `φ` holds at every `u i`. -/
theorem IsStateFormula.satisfiesSet_always_iff {φ : Formula AP} (hφ : φ.IsStateFormula)
    (u : ℕ → Set AP) : SatisfiesSet u φ.always ↔ ∀ i : ℕ, SatisfiesSet (fun _ => u i) φ := by
  rw [satisfiesSet_def, satisfies_always]
  exact ⟨fun h i => by simpa [suffix_apply] using (hφ.satisfiesSet_iff (suffix u i)).mp (h i),
    fun h i => (hφ.satisfiesSet_iff (suffix u i)).mpr (by simpa [suffix_apply] using h i)⟩

/-- A nonempty finite trace `w` is a bad prefix for `□ φ` iff `w` is accepted by
`NFA.invariantViolation (fun s => SatisfiesSet (fun _ => s) φ)`. -/
theorem IsStateFormula.forall_concat_not_satisfiesSet_always_iff {φ : Formula AP}
    (hφ : φ.IsStateFormula) {w : List (Set AP)} (hw : w ≠ []) :
    (∀ v : ℕ → Set AP, ¬ SatisfiesSet (LTL.concat w v) φ.always) ↔
      w ∈ (NFA.invariantViolation (fun s => SatisfiesSet (fun _ => s) φ)).accepts := by
  rw [NFA.mem_accepts_invariantViolation_iff]
  constructor
  · intro hbad; by_contra hnone; push Not at hnone
    let s₀ := w.head hw
    have hs₀ : SatisfiesSet (fun _ => s₀) φ := hnone s₀ (List.head_mem hw)
    refine hbad (fun _ => s₀) ((hφ.satisfiesSet_always_iff _).mpr fun i => ?_)
    by_cases hi : i < w.length
    · rw [LTL.concat_get_of_lt hi]; exact hnone _ (List.getElem_mem hi)
    · rw [LTL.concat_get_of_le (Nat.le_of_not_lt hi)]; exact hs₀
  · rintro ⟨a, ha, hna⟩ v hsat; rw [hφ.satisfiesSet_always_iff] at hsat
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hna (by simpa [LTL.concat_get_of_lt hi] using hsat i)

/-- An infinite trace fails `□ φ` iff some nonempty prefix is accepted by
`NFA.invariantViolation`. -/
theorem IsStateFormula.not_satisfiesSet_always_iff_exists_take {φ : Formula AP}
    (hφ : φ.IsStateFormula) (u : ℕ → Set AP) :
    ¬ SatisfiesSet u φ.always ↔
      ∃ n : ℕ, LTL.take u (n + 1) ∈
        (NFA.invariantViolation (fun s => SatisfiesSet (fun _ => s) φ)).accepts := by
  simp only [hφ.satisfiesSet_always_iff, NFA.mem_accepts_invariantViolation_iff]; push Not
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, u i, List.mem_iff_getElem.mpr ⟨i, by simp, by simp⟩, hi⟩
  · rintro ⟨n, a, ha, hna⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact ⟨i, by simpa [LTL.getElem_take] using hna⟩

end StateFormula

end Formula

end LTL

namespace LabelledTS

section InvariantSafety

variable {S : Type u} {Act : Type v} {AP : Type w}

private lemma exists_first_violation_path {TS : LabelledTS S Act AP} (inv : Set AP → Prop) :
    ∀ {s t : S} {acts : List Act} (p : TS.Path s t acts),
      (∃ a ∈ p.trace, ¬ inv a) →
      ∃ t' : S, ∃ acts' : List Act, ∃ p' : TS.Path s t' acts',
        p'.trace ∈ (NFA.invariantFirstViolation inv).accepts
  | s, _, _, .nil _, hex => by
    rw [Path.trace_nil] at hex; rcases hex with ⟨a, ha, hna⟩
    simp only [List.mem_singleton] at ha; subst ha
    refine ⟨s, [], .nil s, (NFA.mem_accepts_invariantFirstViolation_iff inv _).mpr ?_⟩
    exact ⟨[], TS.label s, rfl, (fun _ hm => by cases hm), hna⟩
  | s, _, _, .cons a h p₁, hex => by
    classical
    by_cases h0 : inv (TS.label s)
    · have hex₁ : ∃ c ∈ p₁.trace, ¬ inv c := by
        rcases hex with ⟨c, hc, hnc⟩; rw [Path.trace_cons, List.mem_cons] at hc
        exact hc.elim (fun he => absurd (he ▸ h0) hnc) (fun hc₁ => ⟨c, hc₁, hnc⟩)
      obtain ⟨t', acts', p₁', hp₁'⟩ := exists_first_violation_path inv p₁ hex₁
      rw [NFA.mem_accepts_invariantFirstViolation_iff] at hp₁'
      rcases hp₁' with ⟨xs, b, heq, hxs, hnb⟩
      refine ⟨t', a :: acts', .cons a h p₁',
        (NFA.mem_accepts_invariantFirstViolation_iff inv _).mpr ?_⟩
      exact ⟨TS.label s :: xs, b, by rw [Path.trace_cons, heq, List.cons_append],
        fun c hc => (List.mem_cons.mp hc).elim (· ▸ h0) (hxs c), hnb⟩
    · refine ⟨s, [], .nil s, (NFA.mem_accepts_invariantFirstViolation_iff inv _).mpr ?_⟩
      exact ⟨[], TS.label s, rfl, (fun _ hm => by cases hm), h0⟩

/-- On finite traces of `TS`, `NFA.invariantFirstViolation inv` accepts some trace iff
`NFA.invariantViolation inv` accepts some trace. -/
theorem exists_trace_mem_invariantFirstViolation_iff (TS : LabelledTS S Act AP)
    (inv : Set AP → Prop) :
    (∃ w ∈ TS.tracesFin, w ∈ (NFA.invariantFirstViolation inv).accepts) ↔
      (∃ w ∈ TS.tracesFin, w ∈ (NFA.invariantViolation inv).accepts) := by
  constructor
  · rintro ⟨w, hw, hacc⟩; exact ⟨w, hw, NFA.accepts_invariantFirstViolation_le inv hacc⟩
  · rintro ⟨w, ⟨s₀, hs₀, t, acts, p, rfl⟩, hacc⟩
    rw [NFA.mem_accepts_invariantViolation_iff] at hacc
    obtain ⟨t', acts', p', hp'⟩ := exists_first_violation_path inv p hacc
    refine ⟨p'.trace, ?_, hp'⟩; exact ⟨s₀, hs₀, t', acts', p', rfl⟩

/-- `TS.tracesFin` is disjoint from `(NFA.invariantViolation inv).accepts` iff every reachable
state of `TS` satisfies `inv (TS.label s)`. -/
theorem disjoint_tracesFin_invariantViolation_iff_reachable (TS : LabelledTS S Act AP)
    (inv : Set AP → Prop) :
    Disjoint TS.tracesFin (NFA.invariantViolation inv).accepts ↔
      ∀ s : S, TS.Reachable s → inv (TS.label s) := by
  have hdisj : Disjoint TS.tracesFin (NFA.invariantViolation inv).accepts ↔
      ∀ w ∈ TS.tracesFin, w ∉ (NFA.invariantViolation inv).accepts :=
    Set.disjoint_left (s := TS.tracesFin)
      (t := ((NFA.invariantViolation inv).accepts : Set (List (Set AP))))
  rw [hdisj]
  constructor
  · intro hd t ⟨s₀, hs₀, acts, ⟨p⟩⟩; by_contra hnt
    apply hd p.trace ⟨s₀, hs₀, t, acts, p, rfl⟩
    rw [NFA.mem_accepts_invariantViolation_iff, ← Path.map_label_states]
    exact ⟨TS.label t, List.mem_map_of_mem p.target_mem_states, hnt⟩
  · intro hinv w hw hacc; rcases hw with ⟨s₀, hs₀, t, acts, p, rfl⟩
    rw [NFA.mem_accepts_invariantViolation_iff, ← Path.map_label_states] at hacc
    rcases hacc with ⟨a, ha, hna⟩; rw [List.mem_map] at ha; rcases ha with ⟨u, hu, rfl⟩
    exact hna (hinv u (mem_states_reachable TS hs₀ p u hu))

/-- Product-automaton characterization of invariant safety. -/
theorem disjoint_tracesFin_invariantViolation_iff_prodNFA (TS : LabelledTS S Act AP)
    (inv : Set AP → Prop) :
    Disjoint TS.tracesFin (NFA.invariantViolation inv).accepts ↔
      ∀ x : S × Bool, (TS.prodNFA (NFA.invariantViolation inv)).Reachable x → x.2 = false := by
  rw [disjoint_tracesFin_accepts_iff]
  exact ⟨fun h x hx => Bool.eq_false_iff.mpr (by simpa using h x hx),
    fun h x hx hacc => Bool.false_ne_true ((h x hx).symm.trans (by simpa using hacc))⟩

/-- Infinite execution sequence of states in `TS` starting in `TS.init`. -/
def IsInfRun (TS : LabelledTS S Act AP) (r : ℕ → S) : Prop :=
  r 0 ∈ TS.init ∧ ∀ i : ℕ, ∃ a : Act, (r i, r (i + 1)) ∈ TS.trans a

/-- Definitional unfolding of `LabelledTS.IsInfRun`. -/
lemma isInfRun_def (TS : LabelledTS S Act AP) (r : ℕ → S) :
    TS.IsInfRun r = (r 0 ∈ TS.init ∧ ∀ i : ℕ, ∃ a : Act, (r i, r (i + 1)) ∈ TS.trans a) := rfl

private theorem isInfRun_exists_prefix_path (TS : LabelledTS S Act AP) {r : ℕ → S}
    (hr : TS.IsInfRun r) (n : ℕ) :
    ∃ acts : List Act, ∃ p : TS.Path (r 0) (r n) acts,
      p.trace = LTL.take (fun i => TS.label (r i)) (n + 1) := by
  induction n with
  | zero =>
    refine ⟨[], .nil (r 0), ?_⟩
    apply List.ext_getElem (by simp)
    intro i hi _
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp [LTL.getElem_take]
  | succ k ih =>
    rcases ih with ⟨acts, p, hp⟩; obtain ⟨a, ha⟩ := hr.2 k
    refine ⟨acts ++ [a], p.append (.cons a ha (.nil (r (k + 1)))), ?_⟩
    rw [Path.trace_append, hp, Path.stepLabels_cons, Path.stepLabels_nil]
    apply List.ext_getElem (by simp)
    intro i h₁ _; simp only [List.length_append, LTL.length_take, List.length_singleton] at h₁
    by_cases hik : i < k + 1
    · have hlt : i < (LTL.take (fun j => TS.label (r j)) (k + 1)).length := by simpa using hik
      rw [List.getElem_append_left hlt, LTL.getElem_take, LTL.getElem_take]
    · have hi : i = k + 1 := by omega
      subst hi; rw [List.getElem_append_right (by simp), LTL.getElem_take]; simp

/-- Every finite prefix of an infinite run's label trace belongs to `TS.tracesFin`. -/
theorem IsInfRun.take_trace_mem_tracesFin (TS : LabelledTS S Act AP) {r : ℕ → S}
    (hr : TS.IsInfRun r) (n : ℕ) :
    LTL.take (fun i => TS.label (r i)) (n + 1) ∈ TS.tracesFin := by
  obtain ⟨acts, p, hp⟩ := isInfRun_exists_prefix_path TS hr n; exact ⟨r 0, hr.1, r n, acts, p, hp⟩

/-- Soundness of finite-trace invariant checking for `LTL.Formula.always`. -/
theorem IsInfRun.satisfiesSet_always_of_disjoint_invariantViolation (TS : LabelledTS S Act AP)
    {φ : LTL.Formula AP} (hφ : φ.IsStateFormula)
    (hdisj : Disjoint TS.tracesFin
      (NFA.invariantViolation (fun s => LTL.Formula.SatisfiesSet (fun _ => s) φ)).accepts)
    {r : ℕ → S} (hr : TS.IsInfRun r) :
    LTL.Formula.SatisfiesSet (fun i => TS.label (r i)) φ.always := by
  by_contra hnot
  obtain ⟨n, hn⟩ := (hφ.not_satisfiesSet_always_iff_exists_take _).mp hnot
  exact Set.disjoint_left.mp hdisj (hr.take_trace_mem_tracesFin TS n) hn

private lemma Path.getElem_states_last {TS : LabelledTS S Act AP} :
    ∀ {s t : S} {acts : List Act} (p : TS.Path s t acts), p.states[acts.length]'(by simp) = t
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ _ p => by simpa using p.getElem_states_last

private lemma Path.getElem_states_step {TS : LabelledTS S Act AP} :
    ∀ {s t : S} {acts : List Act} (p : TS.Path s t acts) (k : ℕ) (hk : k < acts.length),
      ∃ a : Act, (p.states[k]'(by simp; omega), p.states[k + 1]'(by simp; omega)) ∈ TS.trans a
  | _, _, _, .nil _, _, hk => by simp at hk
  | _, _, _, .cons a h p', 0, _ => ⟨a, by cases p' <;> simpa using h⟩
  | _, _, _, .cons _ _ p', k + 1, hk => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
    simpa using p'.getElem_states_step k hk

/-- For any transition system without reachable terminal states, all infinite runs satisfy `□ φ`
for a state formula `φ` iff `TS.tracesFin` is disjoint from
`(NFA.invariantViolation ...).accepts`. -/
theorem forall_isInfRun_satisfiesSet_always_iff (TS : LabelledTS S Act AP)
    (hserial : ∀ s : S, TS.Reachable s → ∃ a : Act, ∃ t : S, (s, t) ∈ TS.trans a)
    {φ : LTL.Formula AP} (hφ : φ.IsStateFormula) :
    (∀ r : ℕ → S, TS.IsInfRun r →
        LTL.Formula.SatisfiesSet (fun i => TS.label (r i)) φ.always) ↔
      Disjoint TS.tracesFin
        (NFA.invariantViolation (fun s => LTL.Formula.SatisfiesSet (fun _ => s) φ)).accepts := by
  classical
  constructor
  · intro hinf; rw [disjoint_tracesFin_invariantViolation_iff_reachable]
    intro t ⟨s₀, hs₀, acts, ⟨p⟩⟩
    let seq : ℕ → {x : S // TS.Reachable x} :=
      Nat.rec ⟨t, Reachable.of_path TS hs₀ p⟩ fun _ prev =>
        ⟨(hserial prev.val prev.property).choose_spec.choose,
          prev.property.step TS (hserial prev.val prev.property).choose_spec.choose_spec⟩
    have hseq : ∀ k : ℕ, ∃ a : Act, ((seq k).val, (seq (k + 1)).val) ∈ TS.trans a := fun k =>
      ⟨(hserial (seq k).val (seq k).property).choose, (hserial (seq k).val
          (seq k).property).choose_spec.choose_spec⟩
    let r : ℕ → S := fun i =>
      if hi : i < p.states.length then p.states[i] else (seq (i - acts.length)).val
    have hr_len (k : ℕ) (hk : k ≤ acts.length) : r k = p.states[k]'(by simp; omega) := by
      have hlt : k < p.states.length := by rw [Path.length_states]; omega
      dsimp only [r]; split_ifs; rfl
    have hr_init : r 0 ∈ TS.init := by
      have h0 : p.states[0]'(by simp) = s₀ := by cases p <;> rfl
      simpa [hr_len 0 (Nat.zero_le _), h0] using hs₀
    have hr_step : ∀ i : ℕ, ∃ a : Act, (r i, r (i + 1)) ∈ TS.trans a := by
      intro i
      by_cases hi : i < acts.length
      · rw [hr_len i (Nat.le_of_lt hi), hr_len (i + 1) hi]; exact p.getElem_states_step i hi
      · have hge : acts.length ≤ i := Nat.le_of_not_lt hi
        by_cases heq : i = acts.length
        · subst heq; rw [hr_len acts.length le_rfl, p.getElem_states_last]
          have hge1 : ¬ (acts.length + 1 < p.states.length) := by simp
          dsimp only [r]; split_ifs
          have h0 : ∃ a : Act, (t, (seq 1).val) ∈ TS.trans a := hseq 0
          have hsub : acts.length + 1 - acts.length = 1 := by omega
          simpa [hsub] using h0
        · have hni : ¬ (i < p.states.length) := by rw [Path.length_states]; omega
          have hni1 : ¬ (i + 1 < p.states.length) := by rw [Path.length_states]; omega
          dsimp only [r]; split_ifs
          have hsub : i + 1 - acts.length = (i - acts.length) + 1 := by omega
          simpa [hsub] using hseq (i - acts.length)
    have hsat := hinf r ⟨hr_init, hr_step⟩; rw [hφ.satisfiesSet_always_iff] at hsat
    have ht_eq : r acts.length = t := by rw [hr_len acts.length le_rfl, p.getElem_states_last]
    simpa [ht_eq] using hsat acts.length
  · intro hdisj r hr; exact hr.satisfiesSet_always_of_disjoint_invariantViolation TS hφ hdisj

end InvariantSafety

/-! ### Computable finite-state forward depth-first search -/

section DFS

variable {S : Type u} {Act : Type v} {AP : Type w}

/-- Computable DFS edge-list iterator parameterized by a node exploration callback `step`. -/
def dfsEdges (step : S → List S → Option (S × List Act) × List S) :
    List (Act × S) → List S → Option (S × List Act) × List S
  | [], vis => (none, vis)
  | (a, s') :: rest, vis =>
    match step s' vis with
    | (some (t, acts), vis') => (some (t, a :: acts), vis')
    | (none, vis') => dfsEdges step rest vis'

/-- Fuel-bounded forward DFS node visitor maintaining the visited state list `vis`. -/
def dfsNode [DecidableEq S] (succ : S → List (Act × S)) (target : S → Bool) :
    ℕ → S → List S → Option (S × List Act) × List S
  | 0, _, vis => (none, vis)
  | fuel + 1, s, vis =>
    if s ∈ vis then (none, vis)
    else if target s then (some (s, []), s :: vis)
    else dfsEdges (dfsNode succ target fuel) (succ s) (s :: vis)

/-- Sequential DFS driver iterating over initial states `inits` while sharing `vis`. -/
def dfsInits [DecidableEq S] (succ : S → List (Act × S)) (target : S → Bool) (fuel : ℕ) :
    List S → List S → Option (S × S × List Act) × List S
  | [], vis => (none, vis)
  | s :: rest, vis =>
    match dfsNode succ target fuel s vis with
    | (some (t, acts), vis') => (some (s, t, acts), vis')
    | (none, vis') => dfsInits succ target fuel rest vis'

/-- Computable finite-state forward depth-first search from `inits`, expanding `succ` until a
state satisfying `target s = true` is reached, returning `some (s₀, t, acts)` or `none`. -/
def dfsFindPath [Fintype S] [DecidableEq S]
    (succ : S → List (Act × S)) (inits : List S) (target : S → Bool) :
    Option (S × S × List Act) :=
  (dfsInits succ target (Fintype.card S) inits []).1

/-- Definitional unfolding of `LabelledTS.dfsFindPath`. -/
lemma dfsFindPath_def [Fintype S] [DecidableEq S]
    (succ : S → List (Act × S)) (inits : List S) (target : S → Bool) :
    dfsFindPath succ inits target = (dfsInits succ target (Fintype.card S) inits []).1 := rfl

private def VisClosed (TS : LabelledTS S Act AP) (target : S → Bool) (vis vis' : List S) : Prop :=
  ∀ x ∈ vis', x ∉ vis → target x = false ∧ ∀ a y, (x, y) ∈ TS.trans a → y ∈ vis'

private lemma visClosed_trans {TS : LabelledTS S Act AP} {target : S → Bool}
    {vis vis₁ vis₂ : List S} (hsub : vis₁ ⊆ vis₂) (h1 : VisClosed TS target vis vis₁)
    (h2 : VisClosed TS target vis₁ vis₂) : VisClosed TS target vis vis₂ := by
  classical
  intro x hx hnx
  if hx1 : x ∈ vis₁ then
    let ⟨htx, htxs⟩ := h1 x hx1 hnx
    exact ⟨htx, fun a y hxy => hsub (htxs a y hxy)⟩
  else exact h2 x hx hx1

private lemma length_le_of_nodup_subset {l₁ l₂ : List S}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hsub : l₁ ⊆ l₂) : l₁.length ≤ l₂.length := by
  classical
  rw [← List.toFinset_card_of_nodup h1, ← List.toFinset_card_of_nodup h2]
  exact Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))

private lemma dfsEdges_spec (TS : LabelledTS S Act AP) [Fintype S] (target : S → Bool) (fuel : ℕ)
    {step : S → List S → Option (S × List Act) × List S}
    (hns : ∀ s vis, vis.Nodup → (step s vis).2.Nodup ∧ vis ⊆ (step s vis).2)
    (es : List (Act × S)) (vis : List S) :
    (vis.Nodup → (dfsEdges step es vis).2.Nodup ∧ vis ⊆ (dfsEdges step es vis).2) ∧
    ((∀ s vis t acts vis', step s vis = (some (t, acts), vis') →
        target t = true ∧ Nonempty (TS.Path s t acts)) →
      ∀ t acts vis', dfsEdges step es vis = (some (t, acts), vis') →
        target t = true ∧ ∃ a s' acts', (a, s') ∈ es ∧ acts = a :: acts' ∧
          Nonempty (TS.Path s' t acts')) ∧
    ((∀ s vis vis', vis.Nodup → Fintype.card S ≤ vis.length + fuel →
        step s vis = (none, vis') → s ∈ vis' ∧ VisClosed TS target vis vis') →
      ∀ vis', vis.Nodup → Fintype.card S ≤ vis.length + fuel →
        dfsEdges step es vis = (none, vis') →
        (∀ e ∈ es, e.2 ∈ vis') ∧ VisClosed TS target vis vis') := by
  induction es generalizing vis with
  | nil =>
    refine ⟨fun h => ⟨h, List.Subset.refl _⟩, fun _ _ _ _ h => by simp [dfsEdges] at h,
      fun _ vis' _ _ h => ?_⟩
    simp only [dfsEdges, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
    exact ⟨(fun _ hm => by cases hm), fun _ hx hnx => absurd hx hnx⟩
  | cons e rest ih =>
    rcases e with ⟨a, s'⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hnd; simp only [dfsEdges]
      rcases heq : step s' vis with ⟨opt, vis₁⟩
      have h1 := hns s' vis hnd; rw [heq] at h1
      cases opt with
      | some _ => exact h1
      | none => have h2 := (ih vis₁).1 h1.1; exact ⟨h2.1, List.Subset.trans h1.2 h2.2⟩
    · intro hsnd t acts vis' h; simp only [dfsEdges] at h
      rcases heq : step s' vis with ⟨opt, vis₁⟩; rw [heq] at h
      cases opt with
      | some p =>
        rcases p with ⟨t', acts'⟩; simp only [Prod.mk.injEq, Option.some.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, _⟩; obtain ⟨ht, hp⟩ := hsnd s' vis t' acts' vis₁ heq
        exact ⟨ht, a, s', acts', List.mem_cons_self, rfl, hp⟩
      | none =>
        obtain ⟨ht, b, u, acts', hm, rfl, hp⟩ := (ih vis₁).2.1 hsnd t acts vis' h
        exact ⟨ht, b, u, acts', List.mem_cons_of_mem _ hm, rfl, hp⟩
    · intro hcl vis' hnd hlen h; simp only [dfsEdges] at h
      rcases heq : step s' vis with ⟨opt, vis₁⟩; rw [heq] at h
      cases opt with
      | some _ => simp at h
      | none =>
        have h1 := hns s' vis hnd; rw [heq] at h1; dsimp only at h1
        have hle1 := length_le_of_nodup_subset hnd h1.1 h1.2
        obtain ⟨hs', hcl1⟩ := hcl s' vis vis₁ hnd hlen heq
        obtain ⟨hrest, hcl2⟩ := (ih vis₁).2.2 hcl vis' h1.1 (by omega) h
        have hsub2 : vis₁ ⊆ vis' := by simpa [h] using ((ih vis₁).1 h1.1).2
        exact ⟨fun u hu => (List.mem_cons.mp hu).elim (· ▸ hsub2 hs') (hrest u),
          visClosed_trans hsub2 hcl1 hcl2⟩

private lemma dfsNode_spec (TS : LabelledTS S Act AP) [Fintype S] [DecidableEq S]
    (succ : S → List (Act × S)) (target : S → Bool) (fuel : ℕ) (s : S) (vis : List S) :
    (vis.Nodup → (dfsNode succ target fuel s vis).2.Nodup ∧
      vis ⊆ (dfsNode succ target fuel s vis).2) ∧
    ((∀ s a t, target s = false → (a, t) ∈ succ s → (s, t) ∈ TS.trans a) →
      ∀ t acts vis', dfsNode succ target fuel s vis = (some (t, acts), vis') →
        target t = true ∧ Nonempty (TS.Path s t acts)) ∧
    ((∀ s a t, (s, t) ∈ TS.trans a → ∃ a', (a', t) ∈ succ s) →
      ∀ vis', vis.Nodup → Fintype.card S ≤ vis.length + fuel →
        dfsNode succ target fuel s vis = (none, vis') →
        s ∈ vis' ∧ VisClosed TS target vis vis') := by
  induction fuel generalizing s vis with
  | zero =>
    refine ⟨fun h => ⟨h, List.Subset.refl _⟩, fun _ _ _ _ h => by simp [dfsNode] at h,
      fun _ vis' hnd hlen h => ?_⟩
    simp only [dfsNode, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
    have huniv : vis.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
      have hle := Finset.card_le_univ vis.toFinset
      rw [List.toFinset_card_of_nodup hnd] at hle ⊢; omega)
    exact ⟨List.mem_toFinset.mp (huniv ▸ Finset.mem_univ s), fun _ hx hnx => absurd hx hnx⟩
  | succ fuel ih =>
    have hedges := fun es v => dfsEdges_spec TS target fuel (fun u w => (ih u w).1) es v
    refine ⟨?_, ?_, ?_⟩
    · intro hnd; simp only [dfsNode]; split_ifs with hs ht
      · exact ⟨hnd, List.Subset.refl _⟩
      · exact ⟨List.nodup_cons.mpr ⟨hs, hnd⟩, List.subset_cons_self s vis⟩
      · have h1 := (hedges (succ s) (s :: vis)).1 (List.nodup_cons.mpr ⟨hs, hnd⟩)
        exact ⟨h1.1, List.Subset.trans (List.subset_cons_self s vis) h1.2⟩
    · intro hsnd t acts vis' h; simp only [dfsNode] at h; split_ifs at h with hs ht
      · simp at h
      · simp only [Prod.mk.injEq, Option.some.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, _⟩; exact ⟨ht, ⟨.nil s⟩⟩
      · obtain ⟨htarget, a, s', acts', hm, rfl, ⟨p⟩⟩ :=
          (hedges (succ s) (s :: vis)).2.1 (fun u w => (ih u w).2.1 hsnd) t acts vis' h
        exact ⟨htarget, ⟨.cons a (hsnd s a s' (Bool.eq_false_iff.mpr ht) hm) p⟩⟩
    · intro hcmp vis' hnd hlen h; simp only [dfsNode] at h; split_ifs at h with hs ht
      · simp only [Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        exact ⟨hs, fun _ hx hnx => absurd hx hnx⟩
      · simp at h
      · have hnd0 : (s :: vis).Nodup := List.nodup_cons.mpr ⟨hs, hnd⟩
        obtain ⟨hed, hcl⟩ :=
          (hedges (succ s) (s :: vis)).2.2 (fun u w => (ih u w).2.2 hcmp) vis' hnd0
            (by simp; omega) h
        have hsub : s :: vis ⊆ vis' := by simpa [h] using ((hedges (succ s) (s :: vis)).1 hnd0).2
        refine ⟨hsub List.mem_cons_self, fun x hx hnx => ?_⟩
        by_cases hxs : x = s
        · subst hxs; refine ⟨Bool.eq_false_iff.mpr ht, fun a y hxy => ?_⟩
          obtain ⟨a', ha'⟩ := hcmp x a y hxy; exact hed (a', y) ha'
        · exact hcl x hx (by simp [hxs, hnx])

private lemma dfsInits_spec (TS : LabelledTS S Act AP) [Fintype S] [DecidableEq S]
    (succ : S → List (Act × S)) (target : S → Bool) (fuel : ℕ) (inits vis : List S) :
    (vis.Nodup → (dfsInits succ target fuel inits vis).2.Nodup ∧
      vis ⊆ (dfsInits succ target fuel inits vis).2) ∧
    ((∀ s a t, target s = false → (a, t) ∈ succ s → (s, t) ∈ TS.trans a) →
      ∀ s₀ t acts vis', dfsInits succ target fuel inits vis = (some (s₀, t, acts), vis') →
        s₀ ∈ inits ∧ target t = true ∧ Nonempty (TS.Path s₀ t acts)) ∧
    ((∀ s a t, (s, t) ∈ TS.trans a → ∃ a', (a', t) ∈ succ s) →
      ∀ vis', vis.Nodup → Fintype.card S ≤ vis.length + fuel →
        dfsInits succ target fuel inits vis = (none, vis') →
        (∀ s ∈ inits, s ∈ vis') ∧ VisClosed TS target vis vis') := by
  induction inits generalizing vis with
  | nil =>
    refine ⟨fun h => ⟨h, List.Subset.refl _⟩, fun _ _ _ _ _ h => by simp [dfsInits] at h,
      fun _ vis' _ _ h => ?_⟩
    simp only [dfsInits, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
    exact ⟨(fun _ hs => by cases hs), fun _ hx hnx => absurd hx hnx⟩
  | cons s rest ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro hnd; simp only [dfsInits]
      rcases heq : dfsNode succ target fuel s vis with ⟨opt, vis₁⟩
      have h1 := (dfsNode_spec TS succ target fuel s vis).1 hnd; rw [heq] at h1
      cases opt with
      | some _ => exact h1
      | none => have h2 := (ih vis₁).1 h1.1; exact ⟨h2.1, List.Subset.trans h1.2 h2.2⟩
    · intro hsnd s₀ t acts vis' h; simp only [dfsInits] at h
      rcases heq : dfsNode succ target fuel s vis with ⟨opt, vis₁⟩; rw [heq] at h
      cases opt with
      | some p =>
        rcases p with ⟨t', acts'⟩; simp only [Prod.mk.injEq, Option.some.injEq] at h
        rcases h with ⟨⟨rfl, rfl, rfl⟩, _⟩
        obtain ⟨ht, hp⟩ := (dfsNode_spec TS succ target fuel s vis).2.1 hsnd t' acts' vis₁ heq
        exact ⟨List.mem_cons_self, ht, hp⟩
      | none =>
        obtain ⟨hs₀, ht, hp⟩ := (ih vis₁).2.1 hsnd s₀ t acts vis' h
        exact ⟨List.mem_cons_of_mem s hs₀, ht, hp⟩
    · intro hcmp vis' hnd hlen h; simp only [dfsInits] at h
      rcases heq : dfsNode succ target fuel s vis with ⟨opt, vis₁⟩; rw [heq] at h
      cases opt with
      | some _ => simp at h
      | none =>
        have hnode := dfsNode_spec TS succ target fuel s vis
        have h1 := hnode.1 hnd; rw [heq] at h1; dsimp only at h1
        have hle1 := length_le_of_nodup_subset hnd h1.1 h1.2
        obtain ⟨hs₁, hcl1⟩ := hnode.2.2 hcmp vis₁ hnd hlen heq
        obtain ⟨hrest, hcl2⟩ := (ih vis₁).2.2 hcmp vis' h1.1 (by omega) h
        have hsub2 : vis₁ ⊆ vis' := by simpa [h] using ((ih vis₁).1 h1.1).2
        exact ⟨fun u hu => (List.mem_cons.mp hu).elim (· ▸ hsub2 hs₁) (hrest u),
          visClosed_trans hsub2 hcl1 hcl2⟩

/-- Soundness of `LabelledTS.dfsFindPath` requiring transition validity only when
`target s = false`. -/
theorem dfsFindPath_sound_of_target_false (TS : LabelledTS S Act AP) [Fintype S] [DecidableEq S]
    (succ : S → List (Act × S)) (target : S → Bool)
    (hsucc : ∀ s a t, target s = false → (a, t) ∈ succ s → (s, t) ∈ TS.trans a)
    (inits : List S) {s₀ t : S} {acts : List Act}
    (h : dfsFindPath succ inits target = some (s₀, t, acts)) :
    s₀ ∈ inits ∧ target t = true ∧ Nonempty (TS.Path s₀ t acts) := by
  rw [dfsFindPath_def] at h
  rcases heq : dfsInits succ target (Fintype.card S) inits [] with ⟨opt, vis'⟩
  rw [heq] at h; dsimp only at h; subst h
  exact (dfsInits_spec TS succ target (Fintype.card S) inits []).2.1 hsucc s₀ t acts vis' heq

/-- Soundness of `LabelledTS.dfsFindPath`. -/
theorem dfsFindPath_sound (TS : LabelledTS S Act AP) [Fintype S] [DecidableEq S]
    (succ : S → List (Act × S)) (hsucc : ∀ s a t, (a, t) ∈ succ s → (s, t) ∈ TS.trans a)
    (inits : List S) (target : S → Bool) {s₀ t : S} {acts : List Act}
    (h : dfsFindPath succ inits target = some (s₀, t, acts)) :
    s₀ ∈ inits ∧ target t = true ∧ Nonempty (TS.Path s₀ t acts) :=
  dfsFindPath_sound_of_target_false TS succ target (fun s a t _ hm => hsucc s a t hm) inits h

/-- Completeness of `LabelledTS.dfsFindPath`. -/
theorem dfsFindPath_complete (TS : LabelledTS S Act AP) [Fintype S] [DecidableEq S]
    (succ : S → List (Act × S)) (hsucc : ∀ s a t, (s, t) ∈ TS.trans a → ∃ a', (a', t) ∈ succ s)
    (inits : List S) (target : S → Bool)
    {s₀ t : S} {acts : List Act} (hs₀ : s₀ ∈ inits) (hp : Nonempty (TS.Path s₀ t acts))
    (ht : target t = true) :
    dfsFindPath succ inits target ≠ none := by
  intro hnone; rw [dfsFindPath_def] at hnone
  rcases heq : dfsInits succ target (Fintype.card S) inits [] with ⟨opt, vis'⟩
  rw [heq] at hnone; dsimp only at hnone; subst hnone
  obtain ⟨hinits, hcl⟩ := (dfsInits_spec TS succ target (Fintype.card S) inits []).2.2 hsucc
    vis' List.nodup_nil (by simp) heq
  have hs₀v : s₀ ∈ vis' := hinits s₀ hs₀
  have htv : t ∈ vis' := by
    rcases hp with ⟨p⟩; clear hs₀ ht
    induction p with
    | nil _ => exact hs₀v
    | cons a h _ ih => exact ih ((hcl _ hs₀v (by simp)).2 a _ h)
  have htf := (hcl t htv (by simp)).1; simp [ht] at htf

/-- Exact equivalence for `dfsFindPath` returning `some`. -/
theorem dfsFindPath_isSome_iff (TS : LabelledTS S Act AP) [Fintype S] [DecidableEq S]
    (succ : S → List (Act × S)) (hsucc : ∀ s a t, (a, t) ∈ succ s ↔ (s, t) ∈ TS.trans a)
    (inits : List S) (target : S → Bool) :
    (dfsFindPath succ inits target).isSome ↔
      ∃ s₀ ∈ inits, ∃ t : S, ∃ acts : List Act,
        target t = true ∧ Nonempty (TS.Path s₀ t acts) := by
  constructor
  · intro h; obtain ⟨⟨s₀, t, acts⟩, heq⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hs₀, ht, hp⟩ :=
      dfsFindPath_sound TS succ (fun s a t => (hsucc s a t).mp) inits target heq
    exact ⟨s₀, hs₀, t, acts, ht, hp⟩
  · rintro ⟨s₀, hs₀, t, acts, ht, hp⟩; rw [Option.isSome_iff_ne_none]
    exact dfsFindPath_complete TS succ (fun s a t h => ⟨a, (hsucc s a t).mpr h⟩)
      inits target hs₀ hp ht

/-- Exact equivalence for `dfsFindPath` returning `none`. -/
theorem dfsFindPath_eq_none_iff (TS : LabelledTS S Act AP) [Fintype S] [DecidableEq S]
    (succ : S → List (Act × S)) (hsucc : ∀ s a t, (a, t) ∈ succ s ↔ (s, t) ∈ TS.trans a)
    (inits : List S) (target : S → Bool) :
    dfsFindPath succ inits target = none ↔
      ∀ s₀ ∈ inits, ∀ t : S, ∀ acts : List Act,
        Nonempty (TS.Path s₀ t acts) → target t = false := by
  rw [← Option.not_isSome_iff_eq_none, dfsFindPath_isSome_iff TS succ hsucc inits target]
  push Not
  exact ⟨fun h s₀ hs₀ t acts ⟨p⟩ => Bool.eq_false_iff.mpr fun ht => (h s₀ hs₀ t acts ht).false p,
    fun h s₀ hs₀ t acts ht => ⟨fun p => Bool.false_ne_true ((h s₀ hs₀ t acts ⟨p⟩).symm.trans ht)⟩⟩

/-- Computable successor list for `TS.prodNFA (NFA.invariantViolation inv)`. -/
def prodInvariantSucc (succ : S → List (Act × S)) (invBool : S → Bool) :
    S × Bool → List (Act × (S × Bool))
  | (s, b) => (succ s).map fun (a, s') =>
      (a, (s', match b with | false => !(invBool s') | true => true))

/-- Definitional unfolding of `LabelledTS.prodInvariantSucc`. -/
lemma prodInvariantSucc_def (succ : S → List (Act × S)) (invBool : S → Bool) (x : S × Bool) :
    prodInvariantSucc succ invBool x =
      (succ x.1).map fun (a, s') =>
        (a, (s', match x.2 with | false => !(invBool s') | true => true)) := rfl

/-- Membership characterization for `LabelledTS.prodInvariantSucc`. -/
@[simp, grind =]
theorem mem_prodInvariantSucc_iff (succ : S → List (Act × S)) (invBool : S → Bool)
    {s s' : S} {b b' : Bool} {a : Act} :
    (a, (s', b')) ∈ prodInvariantSucc succ invBool (s, b) ↔
      (a, s') ∈ succ s ∧ b' = (match b with | false => !(invBool s') | true => true) := by
  simp only [prodInvariantSucc, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨⟨a', u⟩, hu, haeq, hseq, hb⟩ => by subst haeq hseq; exact ⟨hu, hb.symm⟩,
    fun ⟨hu, hb⟩ => ⟨(a, s'), hu, rfl, rfl, hb.symm⟩⟩

/-- Computable initial state list for `TS.prodNFA (NFA.invariantViolation inv)`. -/
def prodInvariantInits (inits : List S) (invBool : S → Bool) : List (S × Bool) :=
  inits.map fun s => (s, !(invBool s))

/-- Definitional unfolding of `LabelledTS.prodInvariantInits`. -/
lemma prodInvariantInits_def (inits : List S) (invBool : S → Bool) :
    prodInvariantInits inits invBool = inits.map fun s => (s, !(invBool s)) := rfl

/-- Membership characterization for `LabelledTS.prodInvariantInits`. -/
@[simp, grind =]
theorem mem_prodInvariantInits_iff (inits : List S) (invBool : S → Bool) {s : S} {b : Bool} :
    (s, b) ∈ prodInvariantInits inits invBool ↔ s ∈ inits ∧ b = !(invBool s) := by
  simp only [prodInvariantInits, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨u, hu, heq, hb⟩ => by subst heq; exact ⟨hu, hb.symm⟩,
    fun ⟨hu, hb⟩ => ⟨s, hu, rfl, hb.symm⟩⟩

private lemma mem_step_invariantViolation_false_iff {inv : Set AP → Prop} {a : Set AP}
    {b invB : Bool} (hinv : invB = true ↔ inv a) :
    b ∈ (NFA.invariantViolation inv).step false a ↔ b = !invB := by
  by_cases ha : inv a
  · simp [NFA.invariantViolation_step_false_of_pos inv ha, hinv.mpr ha]
  · have hb : invB = false := Bool.eq_false_iff.mpr (mt hinv.mp ha)
    simp [NFA.invariantViolation_step_false_of_neg inv ha, hb]

private lemma mem_step_invariantFirstViolation_false_iff {inv : Set AP → Prop} {a : Set AP}
    {b invB : Bool} (hinv : invB = true ↔ inv a) :
    b ∈ (NFA.invariantFirstViolation inv).step false a ↔ b = !invB := by
  by_cases ha : inv a
  · simp [NFA.invariantFirstViolation_step_false_of_pos inv ha, hinv.mpr ha]
  · have hb : invB = false := Bool.eq_false_iff.mpr (mt hinv.mp ha)
    simp [NFA.invariantFirstViolation_step_false_of_neg inv ha, hb]

/-- Soundness of invariant checking via `dfsFindPath` on the computable product system: any
returned witness yields an initial path of `TS` reaching a target state `t` violating `inv`,
whose trace is accepted by `NFA.invariantFirstViolation inv` (and `NFA.invariantViolation inv`). -/
theorem dfsFindPath_prodInvariant_sound (TS : LabelledTS S Act AP) [Fintype S] [DecidableEq S]
    (succ : S → List (Act × S)) (hsucc : ∀ s a t, (a, t) ∈ succ s → (s, t) ∈ TS.trans a)
    (inits : List S) (hinits : ∀ s, s ∈ inits → s ∈ TS.init)
    (inv : Set AP → Prop) (invBool : S → Bool)
    (hinv : ∀ s, invBool s = true ↔ inv (TS.label s))
    {s₀ t : S} {b₀ b : Bool} {acts : List Act}
    (h : dfsFindPath (prodInvariantSucc succ invBool) (prodInvariantInits inits invBool)
      Prod.snd = some ((s₀, b₀), (t, b), acts)) :
    s₀ ∈ TS.init ∧ b = true ∧ ¬ inv (TS.label t) ∧
      ∃ p : TS.Path s₀ t acts,
        p.trace ∈ (NFA.invariantFirstViolation inv).accepts ∧
          p.trace ∈ (NFA.invariantViolation inv).accepts := by
  have hsuccFirst : ∀ x a y, Prod.snd x = false →
      (a, y) ∈ prodInvariantSucc succ invBool x →
      (x, y) ∈ (TS.prodNFA (NFA.invariantFirstViolation inv)).trans a := by
    rintro ⟨s, bs⟩ a ⟨s', bs'⟩ hbs hm
    change bs = false at hbs
    subst hbs
    rw [mem_prodInvariantSucc_iff] at hm
    rcases hm with ⟨ha, rfl⟩
    exact ⟨hsucc s a s' ha, (mem_step_invariantFirstViolation_false_iff (hinv s')).mpr rfl⟩
  obtain ⟨hx₀, hb, ⟨pp⟩⟩ :=
    dfsFindPath_sound_of_target_false (TS.prodNFA (NFA.invariantFirstViolation inv))
      (prodInvariantSucc succ invBool) Prod.snd hsuccFirst
      (prodInvariantInits inits invBool) h
  have hbt : b = true := hb
  subst hbt
  rcases (mem_prodInvariantInits_iff inits invBool).mp hx₀ with ⟨hs₀_inits, rfl⟩
  have hstep₀ : (!invBool s₀) ∈ (NFA.invariantFirstViolation inv).step false (TS.label s₀) :=
    (mem_step_invariantFirstViolation_false_iff (hinv s₀)).mpr rfl
  obtain ⟨p, ap⟩ := prodNFAPathToPair TS (NFA.invariantFirstViolation inv) pp
  have hacc1 : p.trace ∈ (NFA.invariantFirstViolation inv).accepts :=
    NFA.accepts_iff_exists_path.mpr ⟨false, rfl, true, rfl,
      ⟨NFA.Path.cons (!invBool s₀) false true (TS.label s₀) p.stepLabels hstep₀ ap⟩⟩
  have hacc2 : p.trace ∈ (NFA.invariantViolation inv).accepts :=
    NFA.accepts_invariantFirstViolation_le inv hacc1
  obtain ⟨xs, a, heq, _, hna⟩ := (NFA.mem_accepts_invariantFirstViolation_iff inv _).mp hacc1
  have ha_eq : a = TS.label t := by
    have hl := congrArg (fun l : List (Set AP) => l.getLast?) heq
    simpa [List.getLast?_eq_some_getLast p.trace_ne_nil] using hl.symm
  exact ⟨hinits s₀ hs₀_inits, rfl, ha_eq ▸ hna, p, hacc1, hacc2⟩

/-- Executable invariant safety verification via `dfsFindPath` on the product system. -/
theorem dfsFindPath_prodInvariant_eq_none_iff (TS : LabelledTS S Act AP) [Fintype S] [DecidableEq S]
    (succ : S → List (Act × S)) (hsucc : ∀ s a t, (a, t) ∈ succ s ↔ (s, t) ∈ TS.trans a)
    (inits : List S) (hinits : ∀ s, s ∈ inits ↔ s ∈ TS.init)
    (inv : Set AP → Prop) (invBool : S → Bool)
    (hinv : ∀ s, invBool s = true ↔ inv (TS.label s)) :
    dfsFindPath (prodInvariantSucc succ invBool) (prodInvariantInits inits invBool) Prod.snd =
        none ↔
      Disjoint TS.tracesFin (NFA.invariantViolation inv).accepts := by
  have hsuccP : ∀ x a y, (a, y) ∈ prodInvariantSucc succ invBool x ↔
      (x, y) ∈ (TS.prodNFA (NFA.invariantViolation inv)).trans a := by
    rintro ⟨s, b⟩ a ⟨s', b'⟩
    simp only [mem_prodInvariantSucc_iff, mem_prodNFA_trans_iff]
    constructor
    · rintro ⟨hu, rfl⟩; refine ⟨(hsucc s a s').mp hu, ?_⟩
      cases b with
      | true => simp
      | false => exact (mem_step_invariantViolation_false_iff (hinv s')).mpr rfl
    · rintro ⟨htr, hstep⟩; refine ⟨(hsucc s a s').mpr htr, ?_⟩
      cases b with
      | true => simpa using hstep.symm
      | false => exact (mem_step_invariantViolation_false_iff (hinv s')).mp hstep
  have hinitsP : ∀ x, x ∈ prodInvariantInits inits invBool ↔
      x ∈ (TS.prodNFA (NFA.invariantViolation inv)).init := by
    rintro ⟨s, b⟩
    simp only [mem_prodInvariantInits_iff, mem_prodNFA_init_iff]
    constructor
    · rintro ⟨hu, rfl⟩
      exact ⟨(hinits s).mp hu, false, rfl, (mem_step_invariantViolation_false_iff (hinv s)).mpr rfl⟩
    · rintro ⟨hs, q₀, hq₀, hstep⟩
      rw [NFA.invariantViolation_start, Set.mem_singleton_iff] at hq₀; subst hq₀
      exact ⟨(hinits s).mpr hs, (mem_step_invariantViolation_false_iff (hinv s)).mp hstep⟩
  rw [dfsFindPath_eq_none_iff (TS.prodNFA (NFA.invariantViolation inv))
      (prodInvariantSucc succ invBool) hsuccP,
    disjoint_tracesFin_invariantViolation_iff_prodNFA]
  exact ⟨fun h ⟨t, b⟩ ⟨x₀, hx₀, acts, ⟨pp⟩⟩ => h x₀ ((hinitsP x₀).mpr hx₀) (t, b) acts ⟨pp⟩,
    fun h x₀ hx₀ x acts ⟨pp⟩ => h x ⟨x₀, (hinitsP x₀).mp hx₀, acts, ⟨pp⟩⟩⟩

end DFS

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Non-vacuity witness on `ℕ`: an infinite transition system with even reachable states and
unreachable unsafe odd states satisfies the safety invariant via product reachability. -/
theorem exists_infinite_safe_prodNFA :
    ∃ (S Act AP : Type) (_ : Infinite S) (TS : LabelledTS S Act AP) (inv : Set AP → Prop),
      (∃ s : S, ¬ inv (TS.label s)) ∧
      Disjoint TS.tracesFin (NFA.invariantViolation inv).accepts ∧
      ∀ x : S × Bool, (TS.prodNFA (NFA.invariantViolation inv)).Reachable x → x.2 = false := by
  let TS : LabelledTS ℕ Unit Unit :=
    { trans := fun _ => {r : ℕ × ℕ | r.2 = r.1 + 2}
      init := {0}
      label := fun n => if Even n then {()} else ∅ }
  let inv : Set Unit → Prop := fun s => () ∈ s
  have hsafe : Disjoint TS.tracesFin (NFA.invariantViolation inv).accepts := by
    rw [disjoint_tracesFin_invariantViolation_iff_reachable]
    intro t ⟨s₀, hs₀, acts, ⟨p⟩⟩
    have hs₀_even : Even s₀ := by
      simp only [TS, Set.mem_singleton_iff] at hs₀; subst hs₀; exact Even.zero
    have ht_even : Even t := by
      clear hs₀
      induction p with
      | nil _ => exact hs₀_even
      | cons _ h _ ih =>
        have hstep : _ = _ + 2 := h; dsimp only at hstep
        exact ih (by rw [hstep]; exact hs₀_even.add ⟨1, rfl⟩)
    simp [TS, inv, ht_even]
  refine ⟨ℕ, Unit, Unit, inferInstance, TS, inv, ⟨1, by simp [TS, inv]⟩, hsafe, ?_⟩
  rwa [← disjoint_tracesFin_invariantViolation_iff_prodNFA]

/-- Separation witness on `ℤ`: an infinite unsafe system produces traces accepted by both
`NFA.invariantViolation` and `NFA.invariantFirstViolation`, while `NFA.invariantFirstViolation`
strictly rejects repeated post-violation letters accepted by `NFA.invariantViolation`. -/
theorem exists_infinite_unsafe_and_nfa_separation :
    ∃ (S Act AP : Type) (_ : Infinite S) (TS : LabelledTS S Act AP) (inv : Set AP → Prop),
      (∃ w ∈ TS.tracesFin, w ∈ (NFA.invariantViolation inv).accepts) ∧
      (∃ w ∈ TS.tracesFin, w ∈ (NFA.invariantFirstViolation inv).accepts) ∧
      ∃ w : List (Set AP), w ∈ (NFA.invariantViolation inv).accepts ∧
        w ∉ (NFA.invariantFirstViolation inv).accepts := by
  let TS : LabelledTS ℤ Unit Unit :=
    { trans := fun _ => {r : ℤ × ℤ | r.2 = r.1 + 1}
      init := {0}
      label := fun n => if n < 3 then {()} else ∅ }
  let inv : Set Unit → Prop := fun s => () ∈ s
  have h1 : (0, (1 : ℤ)) ∈ TS.trans () := rfl
  have h2 : (1, (2 : ℤ)) ∈ TS.trans () := rfl
  have h3 : (2, (3 : ℤ)) ∈ TS.trans () := rfl
  let p : TS.Path 0 3 [(), (), ()] := .cons () h1 (.cons () h2 (.cons () h3 (.nil 3)))
  have hw : p.trace ∈ TS.tracesFin := ⟨0, rfl, 3, [(), (), ()], p, rfl⟩
  have hacc : p.trace ∈ (NFA.invariantViolation inv).accepts := by
    rw [NFA.mem_accepts_invariantViolation_iff]
    exact ⟨TS.label 3, by simp [p, Path.trace, Path.stepLabels], by simp [TS, inv]⟩
  refine ⟨ℤ, Unit, Unit, inferInstance, TS, inv, ⟨p.trace, hw, hacc⟩, ?_, ?_⟩
  · exact (exists_trace_mem_invariantFirstViolation_iff TS inv).mpr ⟨p.trace, hw, hacc⟩
  · refine ⟨[∅, ∅], ?_, ?_⟩
    · rw [NFA.mem_accepts_invariantViolation_iff]; exact ⟨∅, List.mem_cons_self, by simp [inv]⟩
    · rw [NFA.mem_accepts_invariantFirstViolation_iff]
      rintro ⟨xs, a, heq, hxs, _⟩
      cases xs with
      | nil => simp at heq
      | cons x xs' =>
        cases xs' with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
          have hx := hxs x List.mem_cons_self; rw [← heq.1] at hx; simp [inv] at hx
        | cons _ _ => simp at heq

/-- Finite cyclic benchmark for `dfsFindPath` on a 3-state transition system with cycle `0 ↔ 1`
and unreachable state `2`. -/
theorem finite_cyclic_dfsFindPath_witness :
    let succ : Fin 3 → List (Unit × Fin 3) := fun
      | 0 => [((), 1)]
      | 1 => [((), 0)]
      | 2 => []
    dfsFindPath succ [0] (fun s => decide (s = 2)) = none ∧
      dfsFindPath succ [0] (fun s => decide (s = 1)) = some (0, 1, [()]) := by
  decide

end Witnesses

end LabelledTS
