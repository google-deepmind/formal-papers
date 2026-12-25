module

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

/-!
# Deterministic Pushdown Automata and Context-Free Equivalence

This module develops deterministic pushdown automata
(`Computability.DeterministicPushdownAutomaton`) over arbitrary input alphabets, state types, and
stack alphabets, together with their small-step operational semantics
(`Computability.DeterministicPushdownAutomaton.Step`), multi-step reachability, deterministic
transition uniqueness (`Computability.DeterministicPushdownAutomaton.step_deterministic`),
recognized languages (`Computability.DeterministicPushdownAutomaton.language`), and the class of
deterministic context-free languages (`Language.IsDeterministicContextFree`).

We construct an explicit triple-nonterminal context-free grammar translation
`Computability.DeterministicPushdownAutomaton.toCFG` over `Option (Q × Option Γ × Option Q)` for
any deterministic pushdown automaton over a finite alphabet, prove language equality
`Computability.DeterministicPushdownAutomaton.language_toCFG` under standard Lean axioms, deduce
`Language.IsDeterministicContextFree.isContextFree`, and exhibit the concrete witness
`Computability.balancedBoolDPDA` recognizing
`{w : List Bool | ∃ n, w = List.replicate n true ++ List.replicate n false}` together with
positive and negative word membership proofs.

## Main declarations

- `Computability.StackOp`, `Computability.StackOp.apply?`: elementary stack operations (`stay`,
  `push`, `pop`) and their partial action on stack lists.
- `Computability.DeterministicPushdownAutomaton`,
  `Computability.DeterministicPushdownAutomaton.Cfg`,
  `Computability.DeterministicPushdownAutomaton.Step`,
  `Computability.DeterministicPushdownAutomaton.step_deterministic`,
  `Computability.DeterministicPushdownAutomaton.Steps`,
  `Computability.DeterministicPushdownAutomaton.Accepts`,
  `Computability.DeterministicPushdownAutomaton.language`: deterministic pushdown automata and
  their operational semantics.
- `Language.IsDeterministicContextFree`: deterministic context-free language predicate.
- `Computability.DeterministicPushdownAutomaton.toCFG`,
  `Computability.DeterministicPushdownAutomaton.language_toCFG`,
  `Language.IsDeterministicContextFree.isContextFree`: triple-nonterminal context-free grammar
  construction and proof that every deterministic context-free language is context-free.
- `Computability.balancedBoolDPDA`, `Computability.balancedBoolDPDA_language`,
  `Computability.mem_balancedBoolDPDA_language`, `Computability.not_mem_balancedBoolDPDA_language`,
  `Computability.isDeterministicContextFree_balancedBool`,
  `Computability.isContextFree_balancedBool`: concrete witness for `{true^n false^n | n ∈ ℕ}`.

## References

* Gabriel Istrate, *A Language-Theoretic Approach to the Heapability of Signed Permutations*,
  arXiv:2405.14275 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

/-! ### Stack Operations and Deterministic Pushdown Automata -/

/-- Elementary stack operation performed by a pushdown automaton transition. -/
inductive StackOp (Γ : Type*)
  /-- Leave the stack unchanged. -/
  | stay
  /-- Push a symbol `x` onto the top of the stack. -/
  | push (x : Γ)
  /-- Pop the top symbol from a nonempty stack. -/
  | pop
  deriving DecidableEq, Repr, Fintype

namespace StackOp

variable {Γ : Type*}

/-- Partial action of a stack operation on a stack list, returning `none` when attempting to pop
an empty stack. -/
@[expose]
def apply? : StackOp Γ → List Γ → Option (List Γ)
  | .stay, stk => some stk
  | .push x, stk => some (x :: stk)
  | .pop, [] => none
  | .pop, _ :: stk => some stk

/-- Definitional unfolding of `Computability.StackOp.apply?`. -/
lemma apply?_def (op : StackOp Γ) (stk : List Γ) :
    op.apply? stk =
      match op, stk with
      | .stay, stk => some stk
      | .push x, stk => some (x :: stk)
      | .pop, [] => none
      | .pop, _ :: stk => some stk := by
  cases op <;> cases stk <;> rfl

@[simp, grind =]
lemma apply?_stay (stk : List Γ) : (StackOp.stay : StackOp Γ).apply? stk = some stk := by rfl

@[simp, grind =]
lemma apply?_push (x : Γ) (stk : List Γ) : (StackOp.push x).apply? stk = some (x :: stk) := by rfl

@[simp, grind =]
lemma apply?_pop_nil : (StackOp.pop : StackOp Γ).apply? [] = none := by rfl

@[simp, grind =]
lemma apply?_pop_cons (γ : Γ) (stk : List Γ) : StackOp.pop.apply? (γ :: stk) = some stk := by rfl

@[simp, grind =]
lemma apply?_eq_some_iff (op : StackOp Γ) (stk stk' : List Γ) :
    op.apply? stk = some stk' ↔
      (op = .stay ∧ stk' = stk) ∨
      (∃ x, op = .push x ∧ stk' = x :: stk) ∨
      (∃ γ rest, op = .pop ∧ stk = γ :: rest ∧ stk' = rest) := by
  cases op <;> cases stk <;> simp [eq_comm]

end StackOp

/-- A deterministic pushdown automaton over input alphabet `α`, state type `Q`, and stack alphabet
`Γ`, accepting by final state. On state `q` and top-of-stack `stk.head?`, `step q stk.head?`
either returns `.inl (q', op)` for an `ε`-transition or `.inr f` for a deterministic input-reading
transition. -/
@[ext]
structure DeterministicPushdownAutomaton (α Q Γ : Type*) where
  /-- Initial control state. -/
  start : Q
  /-- Boolean acceptance predicate on control states. -/
  accept : Q → Bool
  /-- Deterministic transition function inspecting the current state and top of stack. -/
  step : Q → Option Γ → (Q × StackOp Γ) ⊕ (α → Q × StackOp Γ)

namespace DeterministicPushdownAutomaton

variable {α Q Γ : Type*}

/-- Instantaneous configuration `(q, w, stk)` of a deterministic pushdown automaton, consisting of
control state `q`, remaining unread input `w`, and stack contents `stk` (head at top). -/
abbrev Cfg (α Q Γ : Type*) := Q × List α × List Γ

/-- Single-step operational semantics of `M` on configurations. -/
inductive Step (M : DeterministicPushdownAutomaton α Q Γ) : Cfg α Q Γ → Cfg α Q Γ → Prop
  /-- An `ε`-transition reading no input symbol. -/
  | eps {q : Q} {w : List α} {stk stk' : List Γ} {q' : Q} {op : StackOp Γ}
      (hstep : M.step q stk.head? = .inl (q', op)) (hop : op.apply? stk = some stk') :
      M.Step (q, w, stk) (q', w, stk')
  /-- An input-reading transition consuming the next input symbol `a`. -/
  | read {q : Q} {a : α} {w : List α} {stk stk' : List Γ} {f : α → Q × StackOp Γ}
      (hstep : M.step q stk.head? = .inr f) (hop : (f a).2.apply? stk = some stk') :
      M.Step (q, a :: w, stk) ((f a).1, w, stk')

/-- Definitional characterization of a single transition step of `M`. -/
@[simp, grind =]
theorem step_iff (M : DeterministicPushdownAutomaton α Q Γ) (c₁ c₂ : Cfg α Q Γ) :
    M.Step c₁ c₂ ↔
      (∃ q' op stk', M.step c₁.1 c₁.2.2.head? = .inl (q', op) ∧
        op.apply? c₁.2.2 = some stk' ∧ c₂ = (q', c₁.2.1, stk')) ∨
      (∃ a w' f stk', c₁.2.1 = a :: w' ∧ M.step c₁.1 c₁.2.2.head? = .inr f ∧
        (f a).2.apply? c₁.2.2 = some stk' ∧ c₂ = ((f a).1, w', stk')) := by
  constructor
  · intro h
    cases h with
    | eps hstep hop => exact Or.inl ⟨_, _, _, hstep, hop, rfl⟩
    | read hstep hop => exact Or.inr ⟨_, _, _, _, rfl, hstep, hop, rfl⟩
  · rintro (⟨q', op, stk', hstep, hop, rfl⟩ | ⟨a, w', f, stk', hw, hstep, hop, rfl⟩)
    · exact Step.eps hstep hop
    · rcases c₁ with ⟨q, w, stk⟩
      dsimp at hw hstep hop
      subst hw
      exact Step.read hstep hop

/-- Determinism of the single-step relation `M.Step`. -/
theorem step_deterministic (M : DeterministicPushdownAutomaton α Q Γ)
    {c c₁ c₂ : Cfg α Q Γ} (h₁ : M.Step c c₁) (h₂ : M.Step c c₂) : c₁ = c₂ := by
  rcases h₁ with ⟨hstep₁, hop₁⟩ | ⟨hstep₁, hop₁⟩ <;>
    rcases h₂ with ⟨hstep₂, hop₂⟩ | ⟨hstep₂, hop₂⟩
  · rw [hstep₁] at hstep₂
    obtain ⟨rfl, rfl⟩ := Sum.inl.inj hstep₂
    rw [hop₁] at hop₂
    obtain rfl := Option.some.inj hop₂
    rfl
  · rw [hstep₁] at hstep₂; exact absurd hstep₂ Sum.inl_ne_inr
  · rw [hstep₁] at hstep₂; exact absurd hstep₂ Sum.inr_ne_inl
  · rw [hstep₁] at hstep₂
    obtain rfl := Sum.inr.inj hstep₂
    rw [hop₁] at hop₂
    obtain rfl := Option.some.inj hop₂
    rfl

/-- Multi-step execution relation of `M`. -/
abbrev Steps (M : DeterministicPushdownAutomaton α Q Γ) : Cfg α Q Γ → Cfg α Q Γ → Prop :=
  Relation.ReflTransGen M.Step

/-- Acceptance predicate of `M` on an input word `w`, starting from `(M.start, w, [])` and
reaching some configuration `(q, [], stk)` with `M.accept q = true`. -/
def Accepts (M : DeterministicPushdownAutomaton α Q Γ) (w : List α) : Prop :=
  ∃ q : Q, ∃ stk : List Γ, M.Steps (M.start, w, []) (q, [], stk) ∧ M.accept q = true

/-- Definitional unfolding of `Computability.DeterministicPushdownAutomaton.Accepts`. -/
lemma accepts_def (M : DeterministicPushdownAutomaton α Q Γ) (w : List α) :
    M.Accepts w =
      (∃ q : Q, ∃ stk : List Γ, M.Steps (M.start, w, []) (q, [], stk) ∧ M.accept q = true) := by
  rfl

@[simp, grind =]
lemma accepts_iff (M : DeterministicPushdownAutomaton α Q Γ) (w : List α) :
    M.Accepts w ↔
      ∃ q : Q, ∃ stk : List Γ, M.Steps (M.start, w, []) (q, [], stk) ∧ M.accept q = true := by
  rfl

/-- The formal language recognized by a deterministic pushdown automaton `M`. -/
def language (M : DeterministicPushdownAutomaton α Q Γ) : Language α :=
  { w : List α | M.Accepts w }

/-- Definitional unfolding of `Computability.DeterministicPushdownAutomaton.language`. -/
lemma language_def (M : DeterministicPushdownAutomaton α Q Γ) :
    M.language = { w : List α | M.Accepts w } := by rfl

@[simp, grind =]
lemma mem_language_iff (M : DeterministicPushdownAutomaton α Q Γ) (w : List α) :
    w ∈ M.language ↔ M.Accepts w := by rfl

end DeterministicPushdownAutomaton

end Computability

namespace Language

/-- A language `L` over `α` is deterministic context-free if `α` is finite and `L` is recognized
by some finite-state, finite-stack deterministic pushdown automaton. -/
def IsDeterministicContextFree {α : Type*} (L : Language α) : Prop :=
  ∃ (_ : Finite α) (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q)
    (_ : Fintype Γ) (_ : DecidableEq Γ)
    (M : Computability.DeterministicPushdownAutomaton α Q Γ), M.language = L

/-- Definitional unfolding of `Language.IsDeterministicContextFree`. -/
lemma isDeterministicContextFree_def {α : Type*} (L : Language α) :
    L.IsDeterministicContextFree =
      (∃ (_ : Finite α) (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q)
        (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : Computability.DeterministicPushdownAutomaton α Q Γ), M.language = L) := by rfl

/-- Characterization of `Language.IsDeterministicContextFree`. -/
lemma isDeterministicContextFree_iff {α : Type*} (L : Language α) :
    L.IsDeterministicContextFree ↔
      ∃ (_ : Finite α) (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q)
        (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : Computability.DeterministicPushdownAutomaton α Q Γ), M.language = L := by rfl

/-- Constructor for `Language.IsDeterministicContextFree` from a concrete finite-state DPDA over a
finite alphabet. -/
lemma IsDeterministicContextFree.of_dpda {α : Type*} [Finite α] {Q Γ : Type}
    [Finite Q] [Finite Γ] (M : Computability.DeterministicPushdownAutomaton α Q Γ) :
    M.language.IsDeterministicContextFree := by
  classical
  exact ⟨inferInstance, Q, Γ, Fintype.ofFinite Q, Classical.decEq Q,
    Fintype.ofFinite Γ, Classical.decEq Γ, M, rfl⟩

end Language

/-! ### Execution Invariants and Stack Stripping -/

namespace Computability.DeterministicPushdownAutomaton

variable {α Q Γ : Type*}

private lemma apply?_cons_append (op : StackOp Γ) (γ : Γ) (s rest : List Γ) :
    op.apply? (γ :: (s ++ rest)) = (op.apply? (γ :: s)).map (· ++ rest) := by
  cases op <;> rfl

private lemma Step.append_stack {M : DeterministicPushdownAutomaton α Q Γ}
    {q₁ q₂ : Q} {u₁ u₂ : List α} {stk₁ stk₂ : List Γ}
    (hne : 0 < stk₁.length) (h : M.Step (q₁, u₁, stk₁) (q₂, u₂, stk₂))
    (v : List α) (rest : List Γ) :
    M.Step (q₁, u₁ ++ v, stk₁ ++ rest) (q₂, u₂ ++ v, stk₂ ++ rest) := by
  cases stk₁ with
  | nil => simp at hne
  | cons γ s =>
    cases h with
    | eps hstep hop =>
      have hop' := congrArg (Option.map (· ++ rest)) hop
      rw [← apply?_cons_append] at hop'
      exact Step.eps hstep hop'
    | read hstep hop =>
      have hop' := congrArg (Option.map (· ++ rest)) hop
      rw [← apply?_cons_append] at hop'
      exact Step.read hstep hop'

private inductive StepsWhileN (M : DeterministicPushdownAutomaton α Q Γ)
    (P : Cfg α Q Γ → Prop) : ℕ → Cfg α Q Γ → Cfg α Q Γ → Prop
  | refl (c : Cfg α Q Γ) : M.StepsWhileN P 0 c c
  | step {n : ℕ} {c₁ c₂ c₃ : Cfg α Q Γ} (hP : P c₁) (h12 : M.Step c₁ c₂)
      (h23 : M.StepsWhileN P n c₂ c₃) : M.StepsWhileN P (n + 1) c₁ c₃

private lemma StepsWhileN.to_steps {M : DeterministicPushdownAutomaton α Q Γ}
    {P : Cfg α Q Γ → Prop} {n : ℕ} {c₁ c₂ : Cfg α Q Γ}
    (h : M.StepsWhileN P n c₁ c₂) : M.Steps c₁ c₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | step _ h12 _ ih => exact Relation.ReflTransGen.head h12 ih

private lemma Steps.exists_stepsWhileN {M : DeterministicPushdownAutomaton α Q Γ}
    {c₁ c₂ : Cfg α Q Γ} (h : M.Steps c₁ c₂) :
    ∃ n, M.StepsWhileN (fun _ => True) n c₁ c₂ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, StepsWhileN.refl _⟩
  | @head a b h12 _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, StepsWhileN.step trivial h12 hn⟩

private lemma StepsWhileN.mono {M : DeterministicPushdownAutomaton α Q Γ}
    {P R : Cfg α Q Γ → Prop} (hPR : ∀ c, P c → R c) {n : ℕ} {c₁ c₂ : Cfg α Q Γ}
    (h : M.StepsWhileN P n c₁ c₂) : M.StepsWhileN R n c₁ c₂ := by
  induction h with
  | refl c => exact StepsWhileN.refl c
  | step hP h12 _ ih => exact StepsWhileN.step (hPR _ hP) h12 ih

private lemma StepsWhileN.trans {M : DeterministicPushdownAutomaton α Q Γ}
    {P : Cfg α Q Γ → Prop} {n₁ n₂ : ℕ} {c₁ c₂ c₃ : Cfg α Q Γ}
    (h12 : M.StepsWhileN P n₁ c₁ c₂) (h23 : M.StepsWhileN P n₂ c₂ c₃) :
    M.StepsWhileN P (n₁ + n₂) c₁ c₃ := by
  induction h12 with
  | refl => simpa using h23
  | step hP hstep _ ih =>
    rw [Nat.add_right_comm]
    exact StepsWhileN.step hP hstep (ih h23)

private lemma StepsWhileN.append_stack {M : DeterministicPushdownAutomaton α Q Γ}
    {n : ℕ} {q₁ q₂ : Q} {u₁ u₂ : List α} {s₁ s₂ : List Γ}
    (h : M.StepsWhileN (fun c => 0 < c.2.2.length) n (q₁, u₁, s₁) (q₂, u₂, s₂))
    (v : List α) (rest : List Γ) :
    M.StepsWhileN (fun c => rest.length < c.2.2.length) n
      (q₁, u₁ ++ v, s₁ ++ rest) (q₂, u₂ ++ v, s₂ ++ rest) := by
  suffices ∀ n c₁ c₂,
      M.StepsWhileN (fun c => 0 < c.2.2.length) n c₁ c₂ →
      M.StepsWhileN (fun c => rest.length < c.2.2.length) n
        (c₁.1, c₁.2.1 ++ v, c₁.2.2 ++ rest) (c₂.1, c₂.2.1 ++ v, c₂.2.2 ++ rest) from
    this n (q₁, u₁, s₁) (q₂, u₂, s₂) h
  intro n c₁ c₂ hrun
  induction hrun with
  | refl c => exact StepsWhileN.refl _
  | @step m ca cb cc hP h12 _ ih =>
    rcases ca with ⟨qa, ua, stka⟩
    rcases cb with ⟨qb, ub, stkb⟩
    dsimp at hP
    have hP' : rest.length < (stka ++ rest).length := by simp only [List.length_append]; omega
    exact StepsWhileN.step hP' (Step.append_stack hP h12 v rest) ih

private lemma StepsWhileN.split_first_not {M : DeterministicPushdownAutomaton α Q Γ}
    {P R : Cfg α Q Γ → Prop} {n : ℕ} {c₁ c₃ : Cfg α Q Γ}
    (h : M.StepsWhileN R n c₁ c₃) (hn : ¬ P c₃) :
    ∃ m ≤ n, ∃ c₂,
      M.StepsWhileN (fun c => R c ∧ P c) m c₁ c₂ ∧ ¬ P c₂ ∧ M.StepsWhileN R (n - m) c₂ c₃ := by
  classical
  induction h with
  | refl c => exact ⟨0, Nat.le_refl 0, c, StepsWhileN.refl c, hn, StepsWhileN.refl c⟩
  | @step k a b c hR hab hbc ih =>
    by_cases hPa : P a
    · obtain ⟨m, hm, c₂, h1, h2, h3⟩ := ih hn
      refine ⟨m + 1, Nat.succ_le_succ hm, c₂, StepsWhileN.step ⟨hR, hPa⟩ hab h1, h2, ?_⟩
      simpa [Nat.succ_sub_succ] using h3
    · exact ⟨0, Nat.zero_le _, a, StepsWhileN.refl a, hPa, StepsWhileN.step hR hab hbc⟩

private lemma StepsWhileN.strip_bottom {M : DeterministicPushdownAutomaton α Q Γ}
    {rest : List Γ} {n : ℕ} {q₁ q₂ : Q} {w v : List α} {s₁ stk_end : List Γ}
    (h : M.StepsWhileN (fun c => rest.length < c.2.2.length) n
      (q₁, w, s₁ ++ rest) (q₂, v, stk_end)) :
    ∃ u₁ s₂, w = u₁ ++ v ∧ stk_end = s₂ ++ rest ∧
      M.StepsWhileN (fun c => 0 < c.2.2.length) n (q₁, u₁, s₁) (q₂, [], s₂) := by
  suffices ∀ n c₁ c₂,
      M.StepsWhileN (fun c => rest.length < c.2.2.length) n c₁ c₂ →
      ∀ q₁ w s₁, c₁ = (q₁, w, s₁ ++ rest) →
      ∃ u₁ s₂, w = u₁ ++ c₂.2.1 ∧ c₂.2.2 = s₂ ++ rest ∧
        M.StepsWhileN (fun c => 0 < c.2.2.length) n (q₁, u₁, s₁) (c₂.1, [], s₂) from
    this n (q₁, w, s₁ ++ rest) (q₂, v, stk_end) h q₁ w s₁ rfl
  intro n c₁ c₂ hrun
  induction hrun with
  | refl c =>
    rintro q₁ w s₁ rfl
    exact ⟨[], s₁, rfl, rfl, StepsWhileN.refl _⟩
  | @step k a b c hlen hab _ ih =>
    rintro q₁ w s₁ rfl
    dsimp at hlen
    have hs1 : 0 < s₁.length := by simp only [List.length_append] at hlen; omega
    cases s₁ with
    | nil => simp at hs1
    | cons γ s₁' =>
      cases hab with
      | eps hstep hop =>
        rw [List.cons_append, apply?_cons_append] at hop
        obtain ⟨s_mid, hs_mid, rfl⟩ := Option.map_eq_some_iff.mp hop
        obtain ⟨u₁, s₂, rfl, hstk, hsub⟩ := ih _ w s_mid rfl
        exact ⟨u₁, s₂, rfl, hstk, StepsWhileN.step hs1 (Step.eps hstep hs_mid) hsub⟩
      | read hstep hop =>
        rw [List.cons_append, apply?_cons_append] at hop
        obtain ⟨s_mid, hs_mid, rfl⟩ := Option.map_eq_some_iff.mp hop
        obtain ⟨u₁, s₂, rfl, hstk, hsub⟩ := ih _ _ s_mid rfl
        exact ⟨_ :: u₁, s₂, rfl, hstk, StepsWhileN.step hs1 (Step.read hstep hs_mid) hsub⟩

end Computability.DeterministicPushdownAutomaton

/-! ### Context-Free Derivation Splitting Helpers -/

namespace ContextFreeGrammar

variable {T : Type*}

private inductive DerivesN (g : ContextFreeGrammar T) :
    ℕ → List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | refl (u : List (Symbol T g.NT)) : g.DerivesN 0 u u
  | step {n : ℕ} {u v w : List (Symbol T g.NT)}
      (huv : g.Produces u v) (hvw : g.DerivesN n v w) : g.DerivesN (n + 1) u w

private lemma Derives.exists_derivesN {g : ContextFreeGrammar T}
    {u v : List (Symbol T g.NT)} (h : g.Derives u v) : ∃ n, g.DerivesN n u v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, DerivesN.refl _⟩
  | @head a b hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, DerivesN.step hab hn⟩

private lemma rewrites_append_split {N : Type*} {r : ContextFreeRule T N}
    {s₁ s₂ t : List (Symbol T N)} (h : r.Rewrites (s₁ ++ s₂) t) :
    (∃ s₁', t = s₁' ++ s₂ ∧ r.Rewrites s₁ s₁') ∨
    (∃ s₂', t = s₁ ++ s₂' ∧ r.Rewrites s₂ s₂') := by
  induction s₁ generalizing t with
  | nil => exact Or.inr ⟨t, rfl, h⟩
  | cons x xs ih =>
    cases h with
    | head tail =>
      exact Or.inl ⟨r.output ++ xs, by simp [List.append_assoc], ContextFreeRule.Rewrites.head xs⟩
    | cons _ hrest =>
      obtain ⟨s₁', rfl, hs₁'⟩ | ⟨s₂', rfl, hs₂'⟩ := ih hrest
      · exact Or.inl ⟨x :: s₁', rfl, ContextFreeRule.Rewrites.cons x hs₁'⟩
      · exact Or.inr ⟨s₂', rfl, hs₂'⟩

private lemma DerivesN.append_split {g : ContextFreeGrammar T}
    {n : ℕ} {s₁ s₂ t : List (Symbol T g.NT)} (h : g.DerivesN n (s₁ ++ s₂) t) :
    ∃ n₁ n₂ t₁ t₂, n₁ + n₂ = n ∧ t = t₁ ++ t₂ ∧
      g.DerivesN n₁ s₁ t₁ ∧ g.DerivesN n₂ s₂ t₂ := by
  induction n generalizing s₁ s₂ with
  | zero =>
    cases h
    exact ⟨0, 0, s₁, s₂, rfl, rfl, DerivesN.refl s₁, DerivesN.refl s₂⟩
  | succ k ih =>
    cases h with
    | step huv hvt =>
      rcases huv with ⟨r, hr, hrew⟩
      obtain ⟨s₁', rfl, hs₁'⟩ | ⟨s₂', rfl, hs₂'⟩ := rewrites_append_split hrew
      · obtain ⟨n₁, n₂, t₁, t₂, rfl, rfl, ht₁, ht₂⟩ := ih hvt
        exact ⟨n₁ + 1, n₂, t₁, t₂, Nat.succ_add n₁ n₂, rfl,
          DerivesN.step ⟨r, hr, hs₁'⟩ ht₁, ht₂⟩
      · obtain ⟨n₁, n₂, t₁, t₂, rfl, rfl, ht₁, ht₂⟩ := ih hvt
        exact ⟨n₁, n₂ + 1, t₁, t₂, rfl, rfl, ht₁, DerivesN.step ⟨r, hr, hs₂'⟩ ht₂⟩

private lemma derivesN_terminal_eq {g : ContextFreeGrammar T}
    {n : ℕ} {a : T} {t : List (Symbol T g.NT)}
    (h : g.DerivesN n [.terminal a] t) : n = 0 ∧ t = [.terminal a] := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step huv _ =>
    rcases huv with ⟨r, _, hrew⟩
    cases hrew with
    | cons _ hnil => cases hnil

private lemma derivesN_terminal_cons {g : ContextFreeGrammar T}
    {n : ℕ} {a : T} {s : List (Symbol T g.NT)} {u : List T}
    (h : g.DerivesN n ([.terminal a] ++ s) (u.map Symbol.terminal)) :
    ∃ u', u = a :: u' ∧ g.DerivesN n s (u'.map Symbol.terminal) := by
  obtain ⟨n₁, n₂, t₁, t₂, hsum, heq, ht₁, ht₂⟩ := h.append_split
  obtain ⟨rfl, rfl⟩ := derivesN_terminal_eq ht₁
  simp only [Nat.zero_add] at hsum
  subst hsum
  cases u with
  | nil => simp at heq
  | cons b u' =>
    simp only [List.map_cons, List.singleton_append, List.cons.injEq, Symbol.terminal.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨u', rfl, ht₂⟩

private lemma derivesN_pair_nonterminal {g : ContextFreeGrammar T}
    {n : ℕ} {B₁ B₂ : g.NT} {u : List T}
    (h : g.DerivesN n [.nonterminal B₁, .nonterminal B₂] (u.map Symbol.terminal)) :
    ∃ n₁ n₂ u₁ u₂, n₁ + n₂ = n ∧ u = u₁ ++ u₂ ∧
      g.DerivesN n₁ [.nonterminal B₁] (u₁.map Symbol.terminal) ∧
      g.DerivesN n₂ [.nonterminal B₂] (u₂.map Symbol.terminal) := by
  change g.DerivesN n ([.nonterminal B₁] ++ [.nonterminal B₂]) (u.map Symbol.terminal) at h
  obtain ⟨n₁, n₂, t₁, t₂, hsum, heq, ht₁, ht₂⟩ := h.append_split
  obtain ⟨u₁, u₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp heq
  exact ⟨n₁, n₂, u₁, u₂, hsum, rfl, ht₁, ht₂⟩

private lemma DerivesN.head_nonterminal {g : ContextFreeGrammar T} {n : ℕ} {A : g.NT}
    {t : List (Symbol T g.NT)} (ht : [.nonterminal A] ≠ t)
    (h : g.DerivesN n [.nonterminal A] t) :
    ∃ k r, n = k + 1 ∧ r ∈ g.rules ∧ r.input = A ∧ g.DerivesN k r.output t := by
  cases h with
  | refl => exact absurd rfl ht
  | step huv hvw =>
    rcases huv with ⟨r, hr, hrew⟩
    cases hrew with
    | head _ => exact ⟨_, r, rfl, hr, rfl, by simpa using hvw⟩
    | cons _ hnil => cases hnil

private lemma derivesN_nil_eq {g : ContextFreeGrammar T} {n : ℕ} {u : List T}
    (h : g.DerivesN n [] (u.map Symbol.terminal)) : n = 0 ∧ u = [] := by
  generalize hs : ([] : List (Symbol T g.NT)) = s at h
  cases h with
  | refl =>
    cases u with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ => simp at hs
  | step huv _ =>
    subst hs
    rcases huv with ⟨_, _, hrew⟩
    cases hrew

end ContextFreeGrammar

/-! ### Context-Free Grammar Translation -/

namespace Computability.DeterministicPushdownAutomaton

/-- Context-free rewrite rules generated by a single transition `(q, X) → (q', op)` with output
prefix `pfx`. -/
def cfgTransitionRules {α : Type*} {Q Γ : Type} [Fintype Q] [DecidableEq α]
    [DecidableEq Q] [DecidableEq Γ]
    (q : Q) (X : Option Γ)
    (pfx : List (Symbol α (Option (Q × Option Γ × Option Q))))
    (q' : Q) (op : StackOp Γ) :
    Finset (ContextFreeRule α (Option (Q × Option Γ × Option Q))) :=
  match op with
  | .stay =>
    (Finset.univ : Finset (Option Q)).image fun r =>
      ⟨some (q, X, r), pfx ++ [.nonterminal (some (q', X, r))]⟩
  | .pop =>
    match X with
    | none => ∅
    | some γ => {⟨some (q, some γ, some q'), pfx⟩}
  | .push x =>
    insert
      ⟨some (q, X, none), pfx ++ [.nonterminal (some (q', some x, none))]⟩
      ((Finset.univ : Finset (Q × Option Q)).image fun pr =>
        ⟨some (q, X, pr.2),
          pfx ++ [.nonterminal (some (q', some x, some pr.1)),
            .nonterminal (some (pr.1, X, pr.2))]⟩)

/-- Context-free rewrite rules generated by `M.step q X`. -/
def cfgStepRules {α : Type*} {Q Γ : Type} [Fintype α] [Fintype Q]
    [DecidableEq α] [DecidableEq Q] [DecidableEq Γ]
    (M : DeterministicPushdownAutomaton α Q Γ) (q : Q) (X : Option Γ) :
    Finset (ContextFreeRule α (Option (Q × Option Γ × Option Q))) :=
  match M.step q X with
  | .inl (q', op) => cfgTransitionRules q X [] q' op
  | .inr f => (Finset.univ : Finset α).biUnion fun a =>
      cfgTransitionRules q X [.terminal a] (f a).1 (f a).2

/-- Explicit triple-nonterminal context-free grammar translation of a finite-state DPDA `M` over a
finite alphabet `α`. Nonterminals have type `Option (Q × Option Γ × Option Q)` with `none` as the
start symbol, `some (q, X, none) → []` whenever `M.accept q = true`, and rule families for
`.stay`, `.pop`, and `.push` transitions. -/
@[expose]
def toCFG {α : Type*} {Q Γ : Type} [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ]
    (M : DeterministicPushdownAutomaton α Q Γ) : ContextFreeGrammar α where
  NT := Option (Q × Option Γ × Option Q)
  initial := none
  rules :=
    insert ⟨none, [.nonterminal (some (M.start, none, none))]⟩
      (((Finset.univ : Finset (Q × Option Γ)).filter fun qX => M.accept qX.1 = true).image
        (fun qX => ⟨some (qX.1, qX.2, none), []⟩) ∪
      (Finset.univ : Finset (Q × Option Γ)).biUnion fun qX => cfgStepRules M qX.1 qX.2)

/-- Definitional unfolding of `Computability.DeterministicPushdownAutomaton.toCFG`. -/
lemma toCFG_def {α : Type*} {Q Γ : Type} [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ]
    (M : DeterministicPushdownAutomaton α Q Γ) :
    M.toCFG =
      { NT := Option (Q × Option Γ × Option Q)
        initial := none
        rules :=
          insert ⟨none, [.nonterminal (some (M.start, none, none))]⟩
            (((Finset.univ : Finset (Q × Option Γ)).filter fun qX =>
              M.accept qX.1 = true).image (fun qX => ⟨some (qX.1, qX.2, none), []⟩) ∪
            (Finset.univ : Finset (Q × Option Γ)).biUnion fun qX =>
              cfgStepRules M qX.1 qX.2) } := by rfl

@[simp, grind =]
lemma toCFG_initial {α : Type*} {Q Γ : Type} [Fintype α] [DecidableEq α] [Fintype Q]
    [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : DeterministicPushdownAutomaton α Q Γ) : M.toCFG.initial = none := by rfl

private inductive IsCFGRule {α : Type*} {Q Γ : Type}
    (M : DeterministicPushdownAutomaton α Q Γ) :
    ContextFreeRule α (Option (Q × Option Γ × Option Q)) → Prop
  | start : IsCFGRule M ⟨none, [.nonterminal (some (M.start, none, none))]⟩
  | accept (q : Q) (X : Option Γ) (hq : M.accept q = true) :
      IsCFGRule M ⟨some (q, X, none), []⟩
  | eps_stay (q q' : Q) (X : Option Γ) (r : Option Q)
      (h : M.step q X = .inl (q', .stay)) :
      IsCFGRule M ⟨some (q, X, r), [.nonterminal (some (q', X, r))]⟩
  | read_stay (q q' : Q) (a : α) (X : Option Γ) (r : Option Q)
      {f : α → Q × StackOp Γ} (h : M.step q X = .inr f) (ha : f a = (q', .stay)) :
      IsCFGRule M ⟨some (q, X, r), [.terminal a, .nonterminal (some (q', X, r))]⟩
  | eps_pop (q q' : Q) (γ : Γ)
      (h : M.step q (some γ) = .inl (q', .pop)) :
      IsCFGRule M ⟨some (q, some γ, some q'), []⟩
  | read_pop (q q' : Q) (a : α) (γ : Γ)
      {f : α → Q × StackOp Γ} (h : M.step q (some γ) = .inr f) (ha : f a = (q', .pop)) :
      IsCFGRule M ⟨some (q, some γ, some q'), [.terminal a]⟩
  | eps_push_none (q q' : Q) (X : Option Γ) (x : Γ)
      (h : M.step q X = .inl (q', .push x)) :
      IsCFGRule M ⟨some (q, X, none), [.nonterminal (some (q', some x, none))]⟩
  | read_push_none (q q' : Q) (a : α) (X : Option Γ) (x : Γ)
      {f : α → Q × StackOp Γ} (h : M.step q X = .inr f) (ha : f a = (q', .push x)) :
      IsCFGRule M ⟨some (q, X, none), [.terminal a, .nonterminal (some (q', some x, none))]⟩
  | eps_push_split (q q' p : Q) (X : Option Γ) (x : Γ) (r : Option Q)
      (h : M.step q X = .inl (q', .push x)) :
      IsCFGRule M ⟨some (q, X, r),
        [.nonterminal (some (q', some x, some p)), .nonterminal (some (p, X, r))]⟩
  | read_push_split (q q' p : Q) (a : α) (X : Option Γ) (x : Γ) (r : Option Q)
      {f : α → Q × StackOp Γ} (h : M.step q X = .inr f) (ha : f a = (q', .push x)) :
      IsCFGRule M ⟨some (q, X, r),
        [.terminal a, .nonterminal (some (q', some x, some p)),
         .nonterminal (some (p, X, r))]⟩

/-- Membership characterization for `cfgTransitionRules`. -/
lemma mem_cfgTransitionRules_iff {α : Type*} {Q Γ : Type} [Fintype Q] [DecidableEq α]
    [DecidableEq Q] [DecidableEq Γ] {q : Q} {X : Option Γ}
    {pfx : List (Symbol α (Option (Q × Option Γ × Option Q)))} {q' : Q} {op : StackOp Γ}
    {rule : ContextFreeRule α (Option (Q × Option Γ × Option Q))} :
    rule ∈ cfgTransitionRules q X pfx q' op ↔
      (op = .stay ∧ ∃ r : Option Q,
        rule = ⟨some (q, X, r), pfx ++ [.nonterminal (some (q', X, r))]⟩) ∨
      (op = .pop ∧ ∃ γ : Γ, X = some γ ∧
        rule = ⟨some (q, some γ, some q'), pfx⟩) ∨
      (∃ x : Γ, op = .push x ∧
        (rule = ⟨some (q, X, none), pfx ++ [.nonterminal (some (q', some x, none))]⟩ ∨
         ∃ p : Q, ∃ r : Option Q, rule = ⟨some (q, X, r),
           pfx ++ [.nonterminal (some (q', some x, some p)),
             .nonterminal (some (p, X, r))]⟩)) := by
  cases op with
  | stay => simp [cfgTransitionRules, eq_comm]
  | pop => cases X <;> simp [cfgTransitionRules]
  | push x => simp [cfgTransitionRules, eq_comm]

private lemma mem_toCFG_rules_iff {α : Type*} {Q Γ : Type} [Fintype α] [DecidableEq α]
    [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : DeterministicPushdownAutomaton α Q Γ)
    (rule : ContextFreeRule α (Option (Q × Option Γ × Option Q))) :
    rule ∈ M.toCFG.rules ↔ M.IsCFGRule rule := by
  unfold toCFG
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_biUnion, Prod.exists]
  constructor
  · rintro (rfl | ⟨q, X, hq, rfl⟩ | ⟨q, X, hr⟩)
    · exact IsCFGRule.start
    · exact IsCFGRule.accept q X hq
    · dsimp [cfgStepRules] at hr
      cases hstep : M.step q X with
      | inl qop =>
        rcases qop with ⟨q', op⟩
        rw [hstep, mem_cfgTransitionRules_iff] at hr
        rcases hr with ⟨rfl, r, rfl⟩ | ⟨rfl, γ, rfl, rfl⟩ | ⟨x, rfl, rfl | ⟨p, r, rfl⟩⟩
        · exact IsCFGRule.eps_stay q q' X r hstep
        · exact IsCFGRule.eps_pop q q' γ hstep
        · exact IsCFGRule.eps_push_none q q' X x hstep
        · exact IsCFGRule.eps_push_split q q' p X x r hstep
      | inr f =>
        rw [hstep] at hr
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_cfgTransitionRules_iff] at hr
        obtain ⟨a, hr⟩ := hr
        rcases hr with ⟨hstay, r, rfl⟩ | ⟨hpop, γ, rfl, rfl⟩ | ⟨x, hpush, rfl | ⟨p, r, rfl⟩⟩
        · exact IsCFGRule.read_stay q _ a X r hstep (Prod.ext rfl hstay)
        · exact IsCFGRule.read_pop q _ a γ hstep (Prod.ext rfl hpop)
        · exact IsCFGRule.read_push_none q _ a X x hstep (Prod.ext rfl hpush)
        · exact IsCFGRule.read_push_split q _ p a X x r hstep (Prod.ext rfl hpush)
  · intro h
    cases h with
    | start => exact Or.inl rfl
    | accept q X hq => exact Or.inr (Or.inl ⟨q, X, hq, rfl⟩)
    | eps_stay q q' X r h =>
      exact Or.inr (Or.inr ⟨q, X, by simp [cfgStepRules, h, mem_cfgTransitionRules_iff]⟩)
    | read_stay q q' a X r h ha =>
      refine Or.inr (Or.inr ⟨q, X, ?_⟩)
      simpa [cfgStepRules, h, mem_cfgTransitionRules_iff] using ⟨a, by simp [ha]⟩
    | eps_pop q q' γ h =>
      exact Or.inr (Or.inr ⟨q, some γ, by simp [cfgStepRules, h, mem_cfgTransitionRules_iff]⟩)
    | read_pop q q' a γ h ha =>
      exact Or.inr (Or.inr ⟨q, some γ, by simp [cfgStepRules, h, mem_cfgTransitionRules_iff, ha]⟩)
    | eps_push_none q q' X x h =>
      exact Or.inr (Or.inr ⟨q, X, by simp [cfgStepRules, h, mem_cfgTransitionRules_iff]⟩)
    | read_push_none q q' a X x h ha =>
      refine Or.inr (Or.inr ⟨q, X, ?_⟩)
      simpa [cfgStepRules, h, mem_cfgTransitionRules_iff] using ⟨a, by simp [ha]⟩
    | eps_push_split q q' p X x r h =>
      exact Or.inr (Or.inr ⟨q, X, by simp [cfgStepRules, h, mem_cfgTransitionRules_iff]⟩)
    | read_push_split q q' p a X x r h ha =>
      exact Or.inr (Or.inr ⟨q, X, by simp [cfgStepRules, h, mem_cfgTransitionRules_iff, ha]⟩)

variable {α Q Γ : Type*}

private def initStack : Option Γ → List Γ
  | none => []
  | some γ => [γ]

@[simp]
private lemma head?_initStack (X : Option Γ) : (initStack X).head? = X := by cases X <;> rfl

private def CFGDenotes (M : DeterministicPushdownAutomaton α Q Γ)
    (q : Q) (X : Option Γ) (r : Option Q) (u : List α) : Prop :=
  match X, r with
  | none, none => ∃ qf stk, M.Steps (q, u, []) (qf, [], stk) ∧ M.accept qf = true
  | some γ, none =>
    ∃ n qf stk, M.StepsWhileN (fun c => 0 < c.2.2.length) n (q, u, [γ]) (qf, [], stk) ∧
      M.accept qf = true
  | none, some _ => False
  | some γ, some p => ∃ n, M.StepsWhileN (fun c => 0 < c.2.2.length) n (q, u, [γ]) (p, [], [])

private lemma CFGDenotes.step_stay {M : DeterministicPushdownAutomaton α Q Γ}
    {q q' : Q} {X : Option Γ} {r : Option Q} {u u' : List α}
    (h12 : M.Step (q, u, initStack X) (q', u', initStack X))
    (hden : M.CFGDenotes q' X r u') : M.CFGDenotes q X r u := by
  cases X with
  | none =>
    cases r with
    | none =>
      obtain ⟨qf, stk, hsteps, hacc⟩ := hden
      exact ⟨qf, stk, Relation.ReflTransGen.head h12 hsteps, hacc⟩
    | some _ => exact hden
  | some γ =>
    cases r with
    | none =>
      obtain ⟨n, qf, stk, hrun, hacc⟩ := hden
      exact ⟨n + 1, qf, stk, StepsWhileN.step (by simp) h12 hrun, hacc⟩
    | some p =>
      obtain ⟨n, hrun⟩ := hden
      exact ⟨n + 1, StepsWhileN.step (by simp) h12 hrun⟩

private lemma CFGDenotes.step_push_none {M : DeterministicPushdownAutomaton α Q Γ}
    {q q' : Q} {X : Option Γ} {x : Γ} {u u' : List α}
    (h12 : M.Step (q, u, initStack X) (q', u', x :: initStack X))
    (hden : M.CFGDenotes q' (some x) none u') : M.CFGDenotes q X none u := by
  obtain ⟨m, qf, stk, hrun, hacc⟩ := hden
  have happ := StepsWhileN.append_stack hrun [] (initStack X)
  simp only [List.append_nil, List.singleton_append] at happ
  cases X with
  | none =>
    exact ⟨qf, stk ++ initStack none, Relation.ReflTransGen.head h12 happ.to_steps, hacc⟩
  | some γ =>
    have hmono : M.StepsWhileN (fun c => 0 < c.2.2.length) m
        (q', u', x :: initStack (some γ)) (qf, [], stk ++ initStack (some γ)) :=
      happ.mono fun c hc => by simp only [initStack, List.length_singleton] at hc; omega
    exact ⟨m + 1, qf, stk ++ initStack (some γ), StepsWhileN.step (by simp) h12 hmono, hacc⟩

private lemma CFGDenotes.step_push_split {M : DeterministicPushdownAutomaton α Q Γ}
    {q q' p : Q} {X : Option Γ} {x : Γ} {r : Option Q} {u u₁ u₂ : List α}
    (h12 : M.Step (q, u, initStack X) (q', u₁ ++ u₂, x :: initStack X))
    (hden1 : M.CFGDenotes q' (some x) (some p) u₁)
    (hden2 : M.CFGDenotes p X r u₂) : M.CFGDenotes q X r u := by
  obtain ⟨n₁, hrun1⟩ := hden1
  have happ := StepsWhileN.append_stack hrun1 u₂ (initStack X)
  simp only [List.singleton_append, List.nil_append] at happ
  cases X with
  | none =>
    cases r with
    | none =>
      obtain ⟨qf, stk, hsteps2, hacc⟩ := hden2
      exact ⟨qf, stk, Relation.ReflTransGen.head h12 (happ.to_steps.trans hsteps2), hacc⟩
    | some _ => exact hden2
  | some γ =>
    have hmono : M.StepsWhileN (fun c => 0 < c.2.2.length) n₁
        (q', u₁ ++ u₂, x :: initStack (some γ)) (p, u₂, initStack (some γ)) :=
      happ.mono fun c hc => by simp only [initStack, List.length_singleton] at hc; omega
    dsimp [initStack] at h12 hmono
    cases r with
    | none =>
      obtain ⟨n₂, qf, stk, hrun2, hacc⟩ := hden2
      exact ⟨n₁ + n₂ + 1, qf, stk, StepsWhileN.step (by simp) h12 (hmono.trans hrun2), hacc⟩
    | some s =>
      obtain ⟨n₂, hrun2⟩ := hden2
      exact ⟨n₁ + n₂ + 1, StepsWhileN.step (by simp) h12 (hmono.trans hrun2)⟩

private lemma Step.of_read {M : DeterministicPushdownAutomaton α Q Γ}
    {q q' : Q} {a : α} {u : List α} {stk stk' : List Γ} {f : α → Q × StackOp Γ} {op : StackOp Γ}
    (hstep : M.step q stk.head? = .inr f) (ha : f a = (q', op)) (hop : op.apply? stk = some stk') :
    M.Step (q, a :: u, stk) (q', u, stk') := by
  have h1 : (f a).1 = q' := congrArg Prod.fst ha
  have h2 : (f a).2 = op := congrArg Prod.snd ha
  rw [← h1]
  exact Step.read hstep (h2 ▸ hop)

private lemma cfgDenotes_sound {α : Type*} {Q Γ : Type}
    [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : DeterministicPushdownAutomaton α Q Γ) :
    ∀ n q X r u,
      M.toCFG.DerivesN n [.nonterminal (some (q, X, r))] (u.map Symbol.terminal) →
      M.CFGDenotes q X r u := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q X r u hder
    have hne : ([Symbol.nonterminal (some (q, X, r))] :
        List (Symbol α M.toCFG.NT)) ≠ u.map Symbol.terminal := by
      intro heq
      have hmem : (Symbol.nonterminal (some (q, X, r)) :
          Symbol α M.toCFG.NT) ∈ u.map Symbol.terminal := by rw [← heq]; simp
      simp at hmem
    obtain ⟨k, rule, rfl, hmem, hin, hrest⟩ :=
      ContextFreeGrammar.DerivesN.head_nonterminal hne hder
    rcases rule with ⟨r_in, r_out⟩
    dsimp at hin hrest
    have hmem' : M.IsCFGRule ⟨r_in, r_out⟩ := (mem_toCFG_rules_iff M ⟨r_in, r_out⟩).mp hmem
    cases hmem' with
    | start => cases hin
    | accept q₀ X₀ hq₀ =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj hin.symm)
      obtain ⟨rfl, rfl⟩ := ContextFreeGrammar.derivesN_nil_eq hrest
      cases X with
      | none => exact ⟨q, [], Relation.ReflTransGen.refl, hq₀⟩
      | some γ => exact ⟨0, q, [γ], StepsWhileN.refl _, hq₀⟩
    | eps_stay q₀ q' X₀ r₀ hstep =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj hin.symm)
      have h12 : M.Step (q, u, initStack X) (q', u, initStack X) :=
        Step.eps (by simpa using hstep) (StackOp.apply?_stay _)
      exact CFGDenotes.step_stay h12 (ih k (Nat.lt_succ_self k) q' X r u hrest)
    | read_stay q₀ q' a X₀ r₀ hstep ha =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj hin.symm)
      obtain ⟨u', rfl, hrest'⟩ := ContextFreeGrammar.derivesN_terminal_cons hrest
      have h12 : M.Step (q, a :: u', initStack X) (q', u', initStack X) :=
        Step.of_read (by simpa using hstep) ha (StackOp.apply?_stay _)
      exact CFGDenotes.step_stay h12 (ih k (Nat.lt_succ_self k) q' X r u' hrest')
    | eps_pop q₀ q' γ hstep =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj hin.symm)
      obtain ⟨rfl, rfl⟩ := ContextFreeGrammar.derivesN_nil_eq hrest
      have h12 : M.Step (q, [], [γ]) (q', [], []) :=
        Step.eps (by simpa using hstep) (StackOp.apply?_pop_cons γ [])
      exact ⟨1, StepsWhileN.step (by simp) h12 (StepsWhileN.refl _)⟩
    | read_pop q₀ q' a γ hstep ha =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj hin.symm)
      obtain ⟨u', rfl, hrest'⟩ := ContextFreeGrammar.derivesN_terminal_cons hrest
      obtain ⟨rfl, rfl⟩ := ContextFreeGrammar.derivesN_nil_eq hrest'
      have h12 : M.Step (q, [a], [γ]) (q', [], []) :=
        Step.of_read (by simpa using hstep) ha (StackOp.apply?_pop_cons γ [])
      exact ⟨1, StepsWhileN.step (by simp) h12 (StepsWhileN.refl _)⟩
    | eps_push_none q₀ q' X₀ x hstep =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj hin.symm)
      have h12 : M.Step (q, u, initStack X) (q', u, x :: initStack X) :=
        Step.eps (by simpa using hstep) (StackOp.apply?_push x _)
      exact CFGDenotes.step_push_none h12 (ih k (Nat.lt_succ_self k) q' (some x) none u hrest)
    | read_push_none q₀ q' a X₀ x hstep ha =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj hin.symm)
      obtain ⟨u', rfl, hrest'⟩ := ContextFreeGrammar.derivesN_terminal_cons hrest
      have h12 : M.Step (q, a :: u', initStack X) (q', u', x :: initStack X) :=
        Step.of_read (by simpa using hstep) ha (StackOp.apply?_push x _)
      exact CFGDenotes.step_push_none h12 (ih k (Nat.lt_succ_self k) q' (some x) none u' hrest')
    | eps_push_split q₀ q' p X₀ x r₀ hstep =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj hin.symm)
      obtain ⟨n₁, n₂, u₁, u₂, hsum, rfl, h1, h2⟩ :=
        ContextFreeGrammar.derivesN_pair_nonterminal hrest
      have h12 : M.Step (q, u₁ ++ u₂, initStack X) (q', u₁ ++ u₂, x :: initStack X) :=
        Step.eps (by simpa using hstep) (StackOp.apply?_push x _)
      exact CFGDenotes.step_push_split h12 (ih n₁ (by omega) q' (some x) (some p) u₁ h1)
        (ih n₂ (by omega) p X r u₂ h2)
    | read_push_split q₀ q' p a X₀ x r₀ hstep ha =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj hin.symm)
      obtain ⟨u', rfl, hrest'⟩ := ContextFreeGrammar.derivesN_terminal_cons hrest
      obtain ⟨n₁, n₂, u₁, u₂, hsum, rfl, h1, h2⟩ :=
        ContextFreeGrammar.derivesN_pair_nonterminal hrest'
      have h12 : M.Step (q, a :: (u₁ ++ u₂), initStack X) (q', u₁ ++ u₂, x :: initStack X) :=
        Step.of_read (by simpa using hstep) ha (StackOp.apply?_push x _)
      exact CFGDenotes.step_push_split h12 (ih n₁ (by omega) q' (some x) (some p) u₁ h1)
        (ih n₂ (by omega) p X r u₂ h2)

private lemma mem_language_of_mem_toCFG {α : Type*} {Q Γ : Type}
    [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : DeterministicPushdownAutomaton α Q Γ) (w : List α)
    (hw : w ∈ M.toCFG.language) : w ∈ M.language := by
  change M.toCFG.Derives [Symbol.nonterminal M.toCFG.initial] (w.map Symbol.terminal) at hw
  rw [toCFG_initial] at hw
  obtain ⟨n, hn⟩ := hw.exists_derivesN
  have hne : ([Symbol.nonterminal (none : Option (Q × Option Γ × Option Q))] :
      List (Symbol α M.toCFG.NT)) ≠ w.map Symbol.terminal := by
    intro heq
    have hmem : (Symbol.nonterminal (none : Option (Q × Option Γ × Option Q)) :
        Symbol α M.toCFG.NT) ∈ w.map Symbol.terminal := by rw [← heq]; simp
    simp at hmem
  obtain ⟨k, rule, rfl, hmem, hin, hrest⟩ := ContextFreeGrammar.DerivesN.head_nonterminal hne hn
  rcases rule with ⟨r_in, r_out⟩
  dsimp at hin hrest
  have hmem' : M.IsCFGRule ⟨r_in, r_out⟩ := (mem_toCFG_rules_iff M ⟨r_in, r_out⟩).mp hmem
  cases hmem' with
  | start => exact cfgDenotes_sound M k M.start none none w hrest
  | accept _ _ _ => cases hin
  | eps_stay _ _ _ _ _ => cases hin
  | read_stay _ _ _ _ _ _ _ => cases hin
  | eps_pop _ _ _ _ => cases hin
  | read_pop _ _ _ _ _ _ => cases hin
  | eps_push_none _ _ _ _ _ => cases hin
  | read_push_none _ _ _ _ _ _ => cases hin
  | eps_push_split _ _ _ _ _ _ _ => cases hin
  | read_push_split _ _ _ _ _ _ _ _ => cases hin

private lemma derives_of_cfgRule {α : Type*} {Q Γ : Type}
    [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    {M : DeterministicPushdownAutomaton α Q Γ}
    {rule : ContextFreeRule α (Option (Q × Option Γ × Option Q))}
    (hmem : M.IsCFGRule rule) {u : List α}
    (hder : M.toCFG.Derives rule.output (u.map Symbol.terminal)) :
    M.toCFG.Derives [.nonterminal rule.input] (u.map Symbol.terminal) := by
  have hprod : M.toCFG.Produces [.nonterminal rule.input] rule.output :=
    ⟨rule, (mem_toCFG_rules_iff M rule).mpr hmem, by simpa using ContextFreeRule.Rewrites.head []⟩
  exact hprod.trans_derives hder

private lemma derives_cons_terminal {α : Type*} {g : ContextFreeGrammar α}
    {a : α} {s : List (Symbol α g.NT)} {u : List α}
    (h : g.Derives s (u.map Symbol.terminal)) :
    g.Derives ([.terminal a] ++ s) ((a :: u).map Symbol.terminal) := by
  simpa using h.append_left [.terminal a]

private lemma derives_pair_nonterminal {α : Type*} {g : ContextFreeGrammar α}
    {B₁ B₂ : g.NT} {u₁ u₂ : List α}
    (h1 : g.Derives [.nonterminal B₁] (u₁.map Symbol.terminal))
    (h2 : g.Derives [.nonterminal B₂] (u₂.map Symbol.terminal)) :
    g.Derives [.nonterminal B₁, .nonterminal B₂] ((u₁ ++ u₂).map Symbol.terminal) := by
  simpa using (h1.append_right [.nonterminal B₂]).trans (h2.append_left (u₁.map Symbol.terminal))

private lemma derives_stay_step {α : Type*} {Q Γ : Type}
    [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    {M : DeterministicPushdownAutomaton α Q Γ} {q q' : Q} {X : Option Γ} {r : Option Q}
    {u u' : List α}
    (hstep : (M.step q X = .inl (q', .stay) ∧ u = u') ∨
      (∃ a f, u = a :: u' ∧ M.step q X = .inr f ∧ f a = (q', .stay)))
    (hder : M.toCFG.Derives [.nonterminal (some (q', X, r))] (u'.map Symbol.terminal)) :
    M.toCFG.Derives [.nonterminal (some (q, X, r))] (u.map Symbol.terminal) := by
  rcases hstep with ⟨hs, rfl⟩ | ⟨a, f, rfl, hs, ha⟩
  · exact derives_of_cfgRule (IsCFGRule.eps_stay q q' X r hs) hder
  · exact derives_of_cfgRule (IsCFGRule.read_stay q q' a X r hs ha) (derives_cons_terminal hder)

private lemma derives_push_none_step {α : Type*} {Q Γ : Type}
    [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    {M : DeterministicPushdownAutomaton α Q Γ} {q q' : Q} {X : Option Γ} {x : Γ} {u u' : List α}
    (hstep : (M.step q X = .inl (q', .push x) ∧ u = u') ∨
      (∃ a f, u = a :: u' ∧ M.step q X = .inr f ∧ f a = (q', .push x)))
    (hder : M.toCFG.Derives [.nonterminal (some (q', some x, none))] (u'.map Symbol.terminal)) :
    M.toCFG.Derives [.nonterminal (some (q, X, none))] (u.map Symbol.terminal) := by
  rcases hstep with ⟨hs, rfl⟩ | ⟨a, f, rfl, hs, ha⟩
  · exact derives_of_cfgRule (IsCFGRule.eps_push_none q q' X x hs) hder
  · exact derives_of_cfgRule (IsCFGRule.read_push_none q q' a X x hs ha)
      (derives_cons_terminal hder)

private lemma derives_push_split_step {α : Type*} {Q Γ : Type}
    [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    {M : DeterministicPushdownAutomaton α Q Γ} {q q' p : Q} {X : Option Γ} {x : Γ}
    {r : Option Q} {u u₁ u₂ : List α}
    (hstep : (M.step q X = .inl (q', .push x) ∧ u = u₁ ++ u₂) ∨
      (∃ a f, u = a :: (u₁ ++ u₂) ∧ M.step q X = .inr f ∧ f a = (q', .push x)))
    (h1 : M.toCFG.Derives [.nonterminal (some (q', some x, some p))] (u₁.map Symbol.terminal))
    (h2 : M.toCFG.Derives [.nonterminal (some (p, X, r))] (u₂.map Symbol.terminal)) :
    M.toCFG.Derives [.nonterminal (some (q, X, r))] (u.map Symbol.terminal) := by
  rcases hstep with ⟨hs, rfl⟩ | ⟨a, f, rfl, hs, ha⟩
  · exact derives_of_cfgRule (IsCFGRule.eps_push_split q q' p X x r hs)
      (derives_pair_nonterminal h1 h2)
  · exact derives_of_cfgRule (IsCFGRule.read_push_split q q' p a X x r hs ha)
      (derives_cons_terminal (derives_pair_nonterminal h1 h2))

private lemma Step.cases_op {M : DeterministicPushdownAutomaton α Q Γ}
    {q q' : Q} {u u' : List α} {stk stk' : List Γ} (h : M.Step (q, u, stk) (q', u', stk')) :
    ∃ op : StackOp Γ, op.apply? stk = some stk' ∧
      ((M.step q stk.head? = .inl (q', op) ∧ u = u') ∨
       (∃ a f, u = a :: u' ∧ M.step q stk.head? = .inr f ∧ f a = (q', op))) := by
  cases h with
  | eps hstep hop => exact ⟨_, hop, Or.inl ⟨hstep, rfl⟩⟩
  | read hstep hop => exact ⟨_, hop, Or.inr ⟨_, _, rfl, hstep, rfl⟩⟩

private lemma StepsWhileN.all_or_split_first_not {M : DeterministicPushdownAutomaton α Q Γ}
    {P R : Cfg α Q Γ → Prop} {n : ℕ} {c₁ c₂ : Cfg α Q Γ} (h : M.StepsWhileN R n c₁ c₂) :
    (M.StepsWhileN (fun c => R c ∧ P c) n c₁ c₂ ∧ P c₂) ∨
    (∃ m ≤ n, ∃ c_mid, M.StepsWhileN (fun c => R c ∧ P c) m c₁ c_mid ∧
      ¬ P c_mid ∧ M.StepsWhileN R (n - m) c_mid c₂) := by
  classical
  induction h with
  | refl c =>
    by_cases hP : P c
    · exact Or.inl ⟨StepsWhileN.refl c, hP⟩
    · exact Or.inr ⟨0, Nat.le_refl 0, c, StepsWhileN.refl c, hP, StepsWhileN.refl c⟩
  | @step k a b c hR hab hbc ih =>
    by_cases hPa : P a
    · obtain ⟨h1, hPc⟩ | ⟨m, hm, cm, h1, h2, h3⟩ := ih
      · exact Or.inl ⟨StepsWhileN.step ⟨hR, hPa⟩ hab h1, hPc⟩
      · refine Or.inr ⟨m + 1, Nat.succ_le_succ hm, cm, StepsWhileN.step ⟨hR, hPa⟩ hab h1, h2, ?_⟩
        simpa [Nat.succ_sub_succ] using h3
    · exact Or.inr ⟨0, Nat.zero_le _, a, StepsWhileN.refl a, hPa, StepsWhileN.step hR hab hbc⟩

private lemma strip_until_length_le {M : DeterministicPushdownAutomaton α Q Γ}
    {R : Cfg α Q Γ → Prop} {k : ℕ} {q' : Q} {u' : List α} {x : Γ} {rest : List Γ}
    {c_end : Cfg α Q Γ} (hrest : M.StepsWhileN R k (q', u', x :: rest) c_end)
    (hnot : ¬ (rest.length < c_end.2.2.length)) :
    ∃ m ≤ k, ∃ p u₂ u₁, u' = u₁ ++ u₂ ∧
      M.StepsWhileN (fun c => 0 < c.2.2.length) m (q', u₁, [x]) (p, [], []) ∧
      M.StepsWhileN R (k - m) (p, u₂, rest) c_end := by
  obtain ⟨m, hm, cm, hpre, hlen, hsuf⟩ :=
    hrest.split_first_not (P := fun c => rest.length < c.2.2.length) hnot
  rcases cm with ⟨p, u₂, stk_mid⟩
  dsimp at hlen
  have hpre' : M.StepsWhileN (fun c => rest.length < c.2.2.length) m
      (q', u', [x] ++ rest) (p, u₂, stk_mid) := hpre.mono fun _ hc => hc.2
  obtain ⟨u₁, s_m, hu_eq, rfl, hstrip⟩ := hpre'.strip_bottom
  have hsm : s_m = [] := by
    simp only [List.length_append] at hlen; exact List.eq_nil_of_length_eq_zero (by omega)
  subst hsm
  simp only [List.nil_append] at hsuf
  exact ⟨m, hm, p, u₂, u₁, hu_eq, hstrip, hsuf⟩

private lemma pop_complete {α : Type*} {Q Γ : Type}
    [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : DeterministicPushdownAutomaton α Q Γ) :
    ∀ n q u γ p,
      M.StepsWhileN (fun c => 0 < c.2.2.length) n (q, u, [γ]) (p, [], []) →
      M.toCFG.Derives [.nonterminal (some (q, some γ, some p))] (u.map Symbol.terminal) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q u γ p hrun
    cases hrun with
    | @step k _ c₂ _ _ h12 hrest =>
      rcases c₂ with ⟨q', u', stk'⟩
      obtain ⟨op, hop, hstep⟩ := h12.cases_op
      simp only [List.head?_cons] at hstep
      rw [StackOp.apply?_eq_some_iff] at hop
      rcases hop with ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨γ', rest, rfl, hcons, rfl⟩
      · exact derives_stay_step hstep (ih k (Nat.lt_succ_self k) q' u' γ p hrest)
      · obtain ⟨m, hm, r, u₂, u₁, rfl, hstrip, hsuf⟩ :=
          strip_until_length_le (rest := [γ]) hrest (by simp)
        exact derives_push_split_step hstep
          (ih m (by omega) q' u₁ x r hstrip) (ih (k - m) (by omega) r u₂ γ p hsuf)
      · obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
        cases hrest with
        | refl =>
          rcases hstep with ⟨hs, rfl⟩ | ⟨a, f, rfl, hs, ha⟩
          · exact derives_of_cfgRule (IsCFGRule.eps_pop q p γ hs)
              (ContextFreeGrammar.Derives.refl [])
          · exact derives_of_cfgRule (IsCFGRule.read_pop q p a γ hs ha)
              (ContextFreeGrammar.Derives.refl [Symbol.terminal a])
        | step hpos _ _ => simp at hpos

private lemma accept_complete {α : Type*} {Q Γ : Type}
    [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : DeterministicPushdownAutomaton α Q Γ) :
    ∀ n : ℕ,
      (∀ q u qf stk_f,
        M.StepsWhileN (fun _ => True) n (q, u, []) (qf, [], stk_f) → M.accept qf = true →
        M.toCFG.Derives [.nonterminal (some (q, none, none))] (u.map Symbol.terminal)) ∧
      (∀ q u γ qf stk_f,
        M.StepsWhileN (fun c => 0 < c.2.2.length) n (q, u, [γ]) (qf, [], stk_f) →
        0 < stk_f.length → M.accept qf = true →
        M.toCFG.Derives [.nonterminal (some (q, some γ, none))] (u.map Symbol.terminal)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    constructor
    · intro q u qf stk_f hrun hacc
      cases hrun with
      | refl =>
        exact derives_of_cfgRule (IsCFGRule.accept q none hacc)
          (ContextFreeGrammar.Derives.refl [])
      | @step k _ c₂ _ _ h12 hrest =>
        rcases c₂ with ⟨q', u', stk'⟩
        obtain ⟨op, hop, hstep⟩ := h12.cases_op
        simp only [List.head?_nil] at hstep
        rw [StackOp.apply?_eq_some_iff] at hop
        rcases hop with ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨_, _, _, hnil, _⟩
        · exact derives_stay_step hstep ((ih k (Nat.lt_succ_self k)).1 q' u' qf stk_f hrest hacc)
        · obtain ⟨hall, hpos⟩ | ⟨m, hm, cm, hpre, hnot, hsuf⟩ :=
            hrest.all_or_split_first_not (P := fun c => 0 < c.2.2.length)
          · exact derives_push_none_step hstep
              ((ih k (Nat.lt_succ_self k)).2 q' u' x qf stk_f
                (hall.mono fun _ hc => hc.2) hpos hacc)
          · rcases cm with ⟨p, u₂, stk_mid⟩
            dsimp at hnot
            have hsm : stk_mid = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hsm
            have hpre' : M.StepsWhileN (fun c => ([] : List Γ).length < c.2.2.length) m
                (q', u', [x] ++ []) (p, u₂, []) := by simpa using hpre.mono fun _ hc => hc.2
            obtain ⟨u₁, s_m, rfl, hsm', hstrip⟩ := hpre'.strip_bottom
            have hsm'' : s_m = [] := List.eq_nil_of_length_eq_zero (by simpa using hsm'.symm)
            subst hsm''
            exact derives_push_split_step hstep (pop_complete M m q' u₁ x p hstrip)
              ((ih (k - m) (by omega)).1 p u₂ qf stk_f hsuf hacc)
        · cases hnil
    · intro q u γ qf stk_f hrun hpos_f hacc
      cases hrun with
      | refl =>
        exact derives_of_cfgRule (IsCFGRule.accept q (some γ) hacc)
          (ContextFreeGrammar.Derives.refl [])
      | @step k _ c₂ _ _ h12 hrest =>
        rcases c₂ with ⟨q', u', stk'⟩
        obtain ⟨op, hop, hstep⟩ := h12.cases_op
        simp only [List.head?_cons] at hstep
        rw [StackOp.apply?_eq_some_iff] at hop
        rcases hop with ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨_, _, rfl, hcons, rfl⟩
        · exact derives_stay_step hstep
            ((ih k (Nat.lt_succ_self k)).2 q' u' γ qf stk_f hrest hpos_f hacc)
        · obtain ⟨hall, hpos1⟩ | ⟨m, hm, cm, hpre, hnot, hsuf⟩ :=
            hrest.all_or_split_first_not (P := fun c => 1 < c.2.2.length)
          · have hpre' : M.StepsWhileN (fun c => ([γ] : List Γ).length < c.2.2.length) k
                (q', u', [x] ++ [γ]) (qf, [], stk_f) :=
              hall.mono fun c hc => by simp only [List.length_singleton]; exact hc.2
            obtain ⟨u₁, s_f, hu₁, rfl, hstrip⟩ := hpre'.strip_bottom
            simp only [List.append_nil] at hu₁
            rcases hu₁.symm with rfl
            have hsf : 0 < s_f.length := by
              simp only [List.length_append, List.length_singleton] at hpos1; omega
            exact derives_push_none_step hstep
              ((ih k (Nat.lt_succ_self k)).2 q' u₁ x qf s_f hstrip hsf hacc)
          · rcases cm with ⟨p, u₂, stk_mid⟩
            dsimp at hnot
            have hpre' : M.StepsWhileN (fun c => ([γ] : List Γ).length < c.2.2.length) m
                (q', u', [x] ++ [γ]) (p, u₂, stk_mid) :=
              hpre.mono fun c hc => by simp only [List.length_singleton]; exact hc.2
            obtain ⟨u₁, s_m, rfl, rfl, hstrip⟩ := hpre'.strip_bottom
            have hsm : s_m = [] := by
              simp only [List.length_append, List.length_singleton] at hnot
              exact List.eq_nil_of_length_eq_zero (by omega)
            subst hsm
            simp only [List.nil_append] at hsuf
            exact derives_push_split_step hstep (pop_complete M m q' u₁ x p hstrip)
              ((ih (k - m) (by omega)).2 p u₂ γ qf stk_f hsuf hpos_f hacc)
        · obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
          cases hrest with
          | refl => simp at hpos_f
          | step hpos _ _ => simp at hpos

private lemma mem_toCFG_of_mem_language {α : Type*} {Q Γ : Type}
    [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : DeterministicPushdownAutomaton α Q Γ) (w : List α)
    (hw : w ∈ M.language) : w ∈ M.toCFG.language := by
  obtain ⟨qf, stk, hsteps, hacc⟩ := hw
  obtain ⟨n, hn⟩ := hsteps.exists_stepsWhileN
  have hmain := (accept_complete M n).1 M.start w qf stk hn hacc
  change M.toCFG.Derives [Symbol.nonterminal M.toCFG.initial] (w.map Symbol.terminal)
  rw [toCFG_initial]
  exact derives_of_cfgRule IsCFGRule.start hmain

/-- The context-free grammar `M.toCFG` generates the exact same language as `M`. -/
@[simp]
theorem language_toCFG {α : Type*} {Q Γ : Type}
    [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : DeterministicPushdownAutomaton α Q Γ) :
    M.toCFG.language = M.language :=
  Set.ext fun w => ⟨mem_language_of_mem_toCFG M w, mem_toCFG_of_mem_language M w⟩

end Computability.DeterministicPushdownAutomaton

namespace Language

/-- Every deterministic context-free language is context-free. -/
theorem IsDeterministicContextFree.isContextFree {α : Type*} {L : Language α}
    (h : L.IsDeterministicContextFree) : L.IsContextFree := by
  classical
  rcases h with ⟨_, Q, Γ, _, _, _, _, M, rfl⟩
  have hft : Fintype α := Fintype.ofFinite α
  exact ⟨M.toCFG, M.language_toCFG⟩

end Language

namespace Computability

/-! ### Concrete Witness: Balanced Boolean Words -/

/-- Concrete 5-state deterministic pushdown automaton over `Bool` with singleton stack alphabet
`Unit` recognizing `{w : List Bool | ∃ n, w = List.replicate n true ++ List.replicate n false}`. -/
def balancedBoolDPDA : DeterministicPushdownAutomaton Bool (Fin 5) Unit where
  start := 0
  accept q := q == 0 || q == 3
  step q X :=
    match q, X with
    | ⟨0, _⟩, none => .inr fun b => if b then (1, .push ()) else (4, .stay)
    | ⟨1, _⟩, some () => .inr fun b => if b then (1, .push ()) else (2, .pop)
    | ⟨2, _⟩, some () => .inr fun b => if b then (4, .stay) else (2, .pop)
    | ⟨2, _⟩, none => .inl (3, .stay)
    | _, _ => .inr fun _ => (4, .stay)

/-- Definitional unfolding of `Computability.balancedBoolDPDA`. -/
lemma balancedBoolDPDA_def :
    balancedBoolDPDA =
      { start := 0
        accept := fun q => q == 0 || q == 3
        step := fun q X =>
          match q, X with
          | ⟨0, _⟩, none => .inr fun b => if b then (1, .push ()) else (4, .stay)
          | ⟨1, _⟩, some () => .inr fun b => if b then (1, .push ()) else (2, .pop)
          | ⟨2, _⟩, some () => .inr fun b => if b then (4, .stay) else (2, .pop)
          | ⟨2, _⟩, none => .inl (3, .stay)
          | _, _ => .inr fun _ => (4, .stay) } := by rfl

private lemma balancedBoolDPDA_read_trues :
    ∀ m rest k, balancedBoolDPDA.Steps
      (1, List.replicate m true ++ rest, List.replicate (k + 1) ())
      (1, rest, List.replicate (m + k + 1) ())
  | 0, rest, k => by simpa using Relation.ReflTransGen.refl
  | m + 1, rest, k => by
    have h1 : balancedBoolDPDA.Step
        (1, true :: (List.replicate m true ++ rest), () :: List.replicate k ())
        (1, List.replicate m true ++ rest, List.replicate (k + 2) ()) :=
      DeterministicPushdownAutomaton.Step.of_read rfl rfl rfl
    have h2 := balancedBoolDPDA_read_trues m rest (k + 1)
    rw [show m + (k + 1) + 1 = m + 1 + k + 1 by omega] at h2
    exact Relation.ReflTransGen.head h1 h2

private lemma balancedBoolDPDA_read_falses :
    ∀ k, balancedBoolDPDA.Steps (2, List.replicate k false, List.replicate k ()) (2, [], [])
  | 0 => Relation.ReflTransGen.refl
  | k + 1 =>
    Relation.ReflTransGen.head
      (DeterministicPushdownAutomaton.Step.of_read rfl rfl rfl) (balancedBoolDPDA_read_falses k)

private def BalancedRunInv : DeterministicPushdownAutomaton.Cfg Bool (Fin 5) Unit → Prop
  | (q, w, stk) =>
    if q = 0 then stk = [] → ∃ n, w = List.replicate n true ++ List.replicate n false
    else if q = 1 then ∃ k, stk = List.replicate (k + 1) () ∧
      ∃ m, w = List.replicate m true ++ List.replicate (m + k + 1) false
    else if q = 2 then ∃ k, stk = List.replicate k () ∧ w = List.replicate k false
    else if q = 3 then w = []
    else False

private lemma balancedRunInv_of_accept {c : DeterministicPushdownAutomaton.Cfg Bool (Fin 5) Unit}
    (hw : c.2.1 = []) (hacc : balancedBoolDPDA.accept c.1 = true) : BalancedRunInv c := by
  rcases c with ⟨⟨q, hq⟩, w, stk⟩
  dsimp at hw hacc
  subst hw
  rcases q with _ | _ | _ | _ | _ | q
  · simp only [BalancedRunInv, Fin.ext_iff]; exact fun _ => ⟨0, rfl⟩
  · simp [balancedBoolDPDA] at hacc
  · simp [balancedBoolDPDA] at hacc
  · simp [BalancedRunInv, Fin.ext_iff]
  · simp [balancedBoolDPDA] at hacc
  · omega

private lemma balancedRunInv_step {c₁ c₂ : DeterministicPushdownAutomaton.Cfg Bool (Fin 5) Unit}
    (hstep : balancedBoolDPDA.Step c₁ c₂) (hc₂ : BalancedRunInv c₂) : BalancedRunInv c₁ := by
  rcases c₁ with ⟨⟨q, hq⟩, w, stk⟩
  rcases q with _ | _ | _ | _ | _ | q
  · simp only [BalancedRunInv, Fin.ext_iff, Fin.val_zero, ↓reduceIte]
    intro rfl
    cases hstep with
    | eps h1 _ => cases h1
    | @read _ a _ _ _ f h1 h2 =>
      obtain ⟨rfl⟩ := Sum.inr.inj h1
      cases a
      · cases h2; simp [BalancedRunInv, Fin.ext_iff] at hc₂
      · cases h2
        simp only [BalancedRunInv, Fin.ext_iff] at hc₂
        obtain ⟨k, hstk, m, rfl⟩ := hc₂
        cases k with
        | zero => exact ⟨m + 1, by simp [List.replicate_succ]⟩
        | succ _ => simp [List.replicate_succ] at hstk
  · simp only [BalancedRunInv, Fin.ext_iff, zero_add, Fin.mk_one, Fin.isValue]
    cases stk with
    | nil =>
      cases hstep with
      | eps h1 _ => cases h1
      | @read _ a _ _ _ f h1 h2 =>
        obtain ⟨rfl⟩ := Sum.inr.inj h1; cases h2; simp [BalancedRunInv, Fin.ext_iff] at hc₂
    | cons u stk' =>
      cases u
      cases hstep with
      | eps h1 _ => cases h1
      | @read _ a _ _ _ f h1 h2 =>
        obtain ⟨rfl⟩ := Sum.inr.inj h1
        cases a
        · cases h2
          simp only [BalancedRunInv, Fin.ext_iff] at hc₂
          obtain ⟨k, rfl, rfl⟩ := hc₂
          exact ⟨k, rfl, 0, by simp [List.replicate_succ]⟩
        · cases h2
          simp only [BalancedRunInv, Fin.ext_iff] at hc₂
          obtain ⟨k, hstk, m, rfl⟩ := hc₂
          cases k with
          | zero => simp at hstk
          | succ k' =>
            simp only [List.replicate_succ, List.cons.injEq, true_and] at hstk
            subst hstk
            refine ⟨k', rfl, m + 1, ?_⟩
            simp [List.replicate_succ, Nat.add_assoc]; omega
  · simp only [BalancedRunInv, Fin.ext_iff]
    cases stk with
    | nil =>
      cases hstep with
      | eps h1 h2 =>
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Sum.inl.inj h1)
        cases h2
        simp only [BalancedRunInv, Fin.ext_iff] at hc₂
        exact ⟨0, rfl, hc₂⟩
      | read h1 _ => cases h1
    | cons u stk' =>
      cases u
      cases hstep with
      | eps h1 _ => cases h1
      | @read _ a _ _ _ f h1 h2 =>
        obtain ⟨rfl⟩ := Sum.inr.inj h1
        cases a
        · cases h2
          simp only [BalancedRunInv, Fin.ext_iff] at hc₂
          obtain ⟨k, rfl, rfl⟩ := hc₂
          exact ⟨k + 1, rfl, rfl⟩
        · cases h2; simp [BalancedRunInv, Fin.ext_iff] at hc₂
  · cases hstep with
    | eps h1 _ => cases h1
    | @read _ a _ _ _ f h1 h2 =>
      obtain ⟨rfl⟩ := Sum.inr.inj h1; cases h2; simp [BalancedRunInv, Fin.ext_iff] at hc₂
  · cases hstep with
    | eps h1 _ => cases h1
    | @read _ a _ _ _ f h1 h2 =>
      obtain ⟨rfl⟩ := Sum.inr.inj h1; cases h2; simp [BalancedRunInv, Fin.ext_iff] at hc₂
  · omega

/-- Exact language recognized by `Computability.balancedBoolDPDA`: `{true^n false^n | n ∈ ℕ}`. -/
theorem balancedBoolDPDA_language :
    balancedBoolDPDA.language =
      { w : List Bool | ∃ n : ℕ, w = List.replicate n true ++ List.replicate n false } := by
  ext w
  simp only [DeterministicPushdownAutomaton.mem_language_iff,
    DeterministicPushdownAutomaton.accepts_iff]
  change (∃ q stk, balancedBoolDPDA.Steps (balancedBoolDPDA.start, w, []) (q, [], stk) ∧
    balancedBoolDPDA.accept q = true) ↔
    ∃ n : ℕ, w = List.replicate n true ++ List.replicate n false
  constructor
  · rintro ⟨qf, stk, hsteps, hacc⟩
    have hinv : ∀ c₁ c₂ : DeterministicPushdownAutomaton.Cfg Bool (Fin 5) Unit,
        balancedBoolDPDA.Steps c₁ c₂ → BalancedRunInv c₂ → BalancedRunInv c₁ := by
      intro c₁ c₂ hrun
      induction hrun using Relation.ReflTransGen.head_induction_on with
      | refl => exact fun h => h
      | @head a b hab _ ih => exact fun hc₂ => balancedRunInv_step hab (ih hc₂)
    exact hinv _ _ hsteps (balancedRunInv_of_accept rfl hacc) rfl
  · rintro ⟨n, rfl⟩
    cases n with
    | zero => exact ⟨0, [], Relation.ReflTransGen.refl, rfl⟩
    | succ m =>
      have h1 : balancedBoolDPDA.Step
          (0, true :: (List.replicate m true ++ List.replicate (m + 1) false), [])
          (1, List.replicate m true ++ List.replicate (m + 1) false, List.replicate 1 ()) :=
        DeterministicPushdownAutomaton.Step.of_read rfl rfl rfl
      have h2 := balancedBoolDPDA_read_trues m (List.replicate (m + 1) false) 0
      simp only [Nat.add_zero] at h2
      have h3 : balancedBoolDPDA.Step
          (1, false :: List.replicate m false, () :: List.replicate m ())
          (2, List.replicate m false, List.replicate m ()) :=
        DeterministicPushdownAutomaton.Step.of_read rfl rfl rfl
      have h4 := balancedBoolDPDA_read_falses m
      have h5 : balancedBoolDPDA.Step (2, [], []) (3, [], []) :=
        DeterministicPushdownAutomaton.Step.eps rfl rfl
      refine ⟨3, [], Relation.ReflTransGen.head h1 (h2.trans (Relation.ReflTransGen.head h3
        (h4.trans (Relation.ReflTransGen.single h5)))), rfl⟩

/-- The balanced word `[true, true, false, false]` is accepted by
`Computability.balancedBoolDPDA`. -/
theorem mem_balancedBoolDPDA_language :
    [true, true, false, false] ∈ balancedBoolDPDA.language := by
  rw [balancedBoolDPDA_language]
  exact ⟨2, rfl⟩

/-- The unbalanced word `[true, false, true]` is rejected by `Computability.balancedBoolDPDA`. -/
theorem not_mem_balancedBoolDPDA_language :
    [true, false, true] ∉ balancedBoolDPDA.language := by
  rw [balancedBoolDPDA_language]
  rintro ⟨n, h⟩
  cases n with
  | zero => simp at h
  | succ m =>
    cases m with
    | zero => simp at h
    | succ k => simp [List.replicate_succ] at h

/-- The balanced Boolean language `{true^n false^n | n ∈ ℕ}` is deterministic context-free. -/
theorem isDeterministicContextFree_balancedBool :
    Language.IsDeterministicContextFree balancedBoolDPDA.language :=
  Language.IsDeterministicContextFree.of_dpda balancedBoolDPDA

/-- The balanced Boolean language `{true^n false^n | n ∈ ℕ}` is context-free. -/
theorem isContextFree_balancedBool :
    balancedBoolDPDA.language.IsContextFree :=
  isDeterministicContextFree_balancedBool.isContextFree

end Computability
