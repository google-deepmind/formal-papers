module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.BigOperators

/-!
# Classical Finitary One-Tape Turing Machines

This module develops classical finitary deterministic 1-tape Turing machines over a one-way
infinite binary tape $\mathbb{N} \to \mathrm{Bool}$ with $n$ working states and a distinguished
halting state:

- Head movement directions (`HeadDir`) and their clamped step action `HeadDir.move` on cell indices
  in $\mathbb{N}$, satisfying $h - 1 \le d.\mathrm{move}(h) \le h + 1$.
- General 1-tape configurations (`OneTapeTMConfig`) and finite-step locality bounds
  (`OneTapeTMConfig.iterate_head_le`, `OneTapeTMConfig.iterate_tape_eq_of_ge`) for arbitrary
  single-step operators moving the head by at most $1$ and modifying the tape only at the scanned
  cell.
- Control states (`FinitaryTMState`) of an $n$-work-state machine, finite cardinality $n + 1$ via
  `FinitaryTMState.equivOptionFin`, and injective state embeddings (`FinitaryTMState.castLE`,
  `FinitaryTMState.addLeft`).
- $n$-work-state finitary Turing machines (`FinitaryTM`) of cardinality
  $(n + 1)(6(n + 1))^{2n}$ (`FinitaryTM.card`), single-step and $k$-step trajectories
  (`FinitaryTM.step`, `FinitaryTM.initConfig`, `FinitaryTM.evalSteps`), general-input halting
  predicates (`FinitaryTM.HaltsInSteps`, `FinitaryTM.Halts`), evaluation time and output tape
  functionals (`FinitaryTM.evalTime`, `FinitaryTM.outputTape`), and trajectory-preserving state
  padding (`FinitaryTM.castLE`).
- Explicit halting and non-halting witness machines (`finitaryHaltTM`, `finitaryLoopTM`) providing
  nontrivial separation witnesses (`exists_halts_all`, `exists_not_halts_of_one_le`,
  `exists_halts`, `exists_not_halts`) on `FinitaryTM n`.

## Main declarations

- `HeadDir`, `HeadDir.move`: head movement directions (`left`, `stay`, `right`) and cell-index
  update.
- `OneTapeTMConfig`, `OneTapeTMConfig.iterate_head_le`, `OneTapeTMConfig.iterate_tape_eq_of_ge`:
  1-tape machine configurations and finite-step head/tape locality bounds.
- `FinitaryTMState`, `FinitaryTMState.equivOptionFin`, `FinitaryTMState.castLE`,
  `FinitaryTMState.addLeft`: control state space of cardinality $n + 1$ and state embeddings.
- `FinitaryTM`, `FinitaryTM.card`, `FinitaryTM.step`, `FinitaryTM.initConfig`,
  `FinitaryTM.evalSteps`: $n$-work-state finitary Turing machines and $k$-step trajectories.
- `FinitaryTM.HaltsInSteps`, `FinitaryTM.Halts`, `FinitaryTM.evalTime`, `FinitaryTM.outputTape`:
  general-input halting predicates, least halting step, and output tape functional.
- `FinitaryTM.castLE`, `FinitaryTM.evalSteps_castLE`, `FinitaryTM.evalTime_castLE`,
  `FinitaryTM.outputTape_castLE`: state-padding embedding and trajectory invariance.
- `finitaryHaltTM`, `finitaryLoopTM`, `exists_halts_all`, `exists_not_halts_of_one_le`,
  `exists_halts`, `exists_not_halts`: explicit halting and looping machines and separation
  witnesses.
-/

@[expose] public section

section HeadDir

/-- Head movement directions for a one-way infinite tape Turing machine: `HeadDir.left` (decrement
cell index, clamped at $0$), `HeadDir.stay` (keep cell index unchanged), or `HeadDir.right`
(increment cell index). -/
inductive HeadDir : Type
  /-- Move the tape head one cell to the left (clamped at index $0$). -/
  | left : HeadDir
  /-- Keep the tape head at the current cell index. -/
  | stay : HeadDir
  /-- Move the tape head one cell to the right. -/
  | right : HeadDir
  deriving DecidableEq, Repr, Inhabited

namespace HeadDir

/-- Explicit finite enumeration of the three head movement directions `HeadDir.left`,
`HeadDir.stay`, and `HeadDir.right`. -/
instance instFintype : Fintype HeadDir where
  elems := {.left, .stay, .right}
  complete d := by cases d <;> simp

/-- There are exactly $3$ head movement directions in `HeadDir`. -/
@[simp] theorem card : Fintype.card HeadDir = 3 := rfl

/-- The type `HeadDir` is nontrivial since `HeadDir.left` and `HeadDir.right` are distinct. -/
theorem nontrivial : Nontrivial HeadDir := ⟨⟨.left, .right, by decide⟩⟩

/-- Canonical `Nontrivial` instance on `HeadDir`. -/
instance instNontrivial : Nontrivial HeadDir :=
  HeadDir.nontrivial

/-- Updates a head cell position $h \in \mathbb{N}$ according to a movement direction $d$,
mapping `HeadDir.left` to $h - 1$ (clamped at $0$), `HeadDir.stay` to $h$, and `HeadDir.right`
to $h + 1$. -/
def move (d : HeadDir) (h : ℕ) : ℕ :=
  match d with
  | .left => h - 1
  | .stay => h
  | .right => h + 1

/-- Definitional equality for `HeadDir.move`. -/
lemma move_def (d : HeadDir) (h : ℕ) :
    d.move h =
      match d with
      | .left => h - 1
      | .stay => h
      | .right => h + 1 := rfl

/-- Moving left from cell $h$ decrements the head position to $h - 1$ (clamped at $0$). -/
@[simp, grind =] lemma move_left (h : ℕ) : HeadDir.left.move h = h - 1 := rfl

/-- Staying in place leaves the head cell position $h$ unchanged. -/
@[simp, grind =] lemma move_stay (h : ℕ) : HeadDir.stay.move h = h := rfl

/-- Moving right from cell $h$ increments the head position to $h + 1$. -/
@[simp, grind =] lemma move_right (h : ℕ) : HeadDir.right.move h = h + 1 := rfl

/-- A single head movement decreases the head cell position by at most $1$ (clamped at $0$). -/
theorem pred_le_move (d : HeadDir) (h : ℕ) : h - 1 ≤ d.move h := by
  cases d <;> dsimp [move] <;> omega

/-- A single head movement increases the head cell position by at most $1$. -/
theorem move_le_succ (d : HeadDir) (h : ℕ) : d.move h ≤ h + 1 := by
  cases d <;> dsimp [move] <;> omega

end HeadDir

end HeadDir

section OneTapeTMConfig

/-- A 1-tape Turing machine configuration over a control state type $Q$, consisting of a current
state `OneTapeTMConfig.state`, a head cell index `OneTapeTMConfig.head` in $\mathbb{N}$, and a
binary tape `OneTapeTMConfig.tape` in $\mathbb{N} \to \mathrm{Bool}$. -/
@[ext]
structure OneTapeTMConfig (Q : Type*) where
  /-- Current control state of the machine. -/
  state : Q
  /-- Current read/write head cell position on the one-way infinite tape. -/
  head : ℕ
  /-- Current binary tape contents $\mathbb{N} \to \mathrm{Bool}$. -/
  tape : ℕ → Bool

namespace OneTapeTMConfig

/-- Canonical `Nontrivial` instance on `OneTapeTMConfig Q` whenever $Q$ is nonempty, witnessed by
configurations at head positions $0$ and $1$. -/
instance instNontrivial {Q : Type*} [Nonempty Q] : Nontrivial (OneTapeTMConfig Q) := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  exact ⟨⟨⟨q, 0, fun _ ↦ false⟩, ⟨q, 1, fun _ ↦ false⟩,
    fun h ↦ by nomatch congrArg OneTapeTMConfig.head h⟩⟩

/-- If a transition operator $\mathrm{step}$ on `OneTapeTMConfig` increases the head position by
at most $1$ at each step, then after $k$ steps from $c$ the head position is at most
$c.\mathrm{head} + k$. -/
theorem iterate_head_le {Q : Type*} (step : OneTapeTMConfig Q → OneTapeTMConfig Q)
    (hstep : ∀ c, (step c).head ≤ c.head + 1) (k : ℕ) (c : OneTapeTMConfig Q) :
    ((step^[k]) c).head ≤ c.head + k := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (step c)).trans (by have := hstep c; omega)

/-- If a transition operator $\mathrm{step}$ on `OneTapeTMConfig` increases the head position by
at most $1$ and modifies the tape only at `OneTapeTMConfig.head`, then after $k$ steps from $c$
every cell at index $i \ge c.\mathrm{head} + k$ retains its initial value $c.\mathrm{tape}(i)$. -/
theorem iterate_tape_eq_of_ge {Q : Type*} (step : OneTapeTMConfig Q → OneTapeTMConfig Q)
    (hhead : ∀ c, (step c).head ≤ c.head + 1)
    (htape : ∀ c j, j ≠ c.head → (step c).tape j = c.tape j)
    (k : ℕ) (c : OneTapeTMConfig Q) {i : ℕ} (hi : c.head + k ≤ i) :
    ((step^[k]) c).tape i = c.tape i := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hstep_head : (step c).head + k ≤ i := by
      have := hhead c
      omega
    have hne : i ≠ c.head := by omega
    rw [ih (step c) hstep_head, htape c i hne]

end OneTapeTMConfig

end OneTapeTMConfig

section FinitaryTMState

/-- Control states of an $n$-work-state classical finitary Turing machine: either the distinguished
halting state `FinitaryTMState.halt` or one of the $n$ working states `FinitaryTMState.work` $i$
for $i \in \mathrm{Fin}\, n$. -/
inductive FinitaryTMState (n : ℕ) : Type
  /-- Distinguished halting control state. -/
  | halt : FinitaryTMState n
  /-- Working control state indexed by $i \in \mathrm{Fin}\, n$. -/
  | work : Fin n → FinitaryTMState n
  deriving DecidableEq, Repr

namespace FinitaryTMState

/-- Canonical `Inhabited` instance on `FinitaryTMState`, defaulting to `FinitaryTMState.halt`. -/
instance instInhabited {n : ℕ} : Inhabited (FinitaryTMState n) :=
  ⟨.halt⟩

/-- Equivalence between `FinitaryTMState n` and $\mathrm{Option}\,(\mathrm{Fin}\, n)$, mapping
`FinitaryTMState.halt` to `Option.none` and `FinitaryTMState.work` $i$ to `Option.some` $i$. -/
def equivOptionFin (n : ℕ) : FinitaryTMState n ≃ Option (Fin n) where
  toFun
    | .halt => none
    | .work i => some i
  invFun
    | none => .halt
    | some i => .work i
  left_inv q := by cases q <;> rfl
  right_inv o := by cases o <;> rfl

/-- Definitional equality for `FinitaryTMState.equivOptionFin`. -/
lemma equivOptionFin_def (n : ℕ) :
    equivOptionFin n =
      { toFun := fun q ↦ match q with | .halt => none | .work i => some i
        invFun := fun o ↦ match o with | none => .halt | some i => .work i
        left_inv := fun q ↦ by cases q <;> rfl
        right_inv := fun o ↦ by cases o <;> rfl } := rfl

/-- `FinitaryTMState.equivOptionFin` maps `FinitaryTMState.halt` to `Option.none`. -/
@[simp, grind =] lemma equivOptionFin_apply_halt (n : ℕ) : equivOptionFin n .halt = none := rfl

/-- `FinitaryTMState.equivOptionFin` maps `FinitaryTMState.work i` to `Option.some i`. -/
@[simp, grind =]
lemma equivOptionFin_apply_work (n : ℕ) (i : Fin n) : equivOptionFin n (.work i) = some i := rfl

/-- The inverse of `FinitaryTMState.equivOptionFin` maps `Option.none` to
`FinitaryTMState.halt`. -/
@[simp, grind =]
lemma equivOptionFin_symm_apply_none (n : ℕ) : (equivOptionFin n).symm none = .halt := rfl

/-- The inverse of `FinitaryTMState.equivOptionFin` maps `Option.some i` to
`FinitaryTMState.work i`. -/
@[simp, grind =]
lemma equivOptionFin_symm_apply_some (n : ℕ) (i : Fin n) :
    (equivOptionFin n).symm (some i) = .work i := rfl

/-- Finite enumeration of `FinitaryTMState n` transported along
`FinitaryTMState.equivOptionFin`. -/
instance instFintype {n : ℕ} : Fintype (FinitaryTMState n) :=
  Fintype.ofEquiv (Option (Fin n)) (equivOptionFin n).symm

/-- The control state space `FinitaryTMState n` has cardinality $n + 1$. -/
@[simp]
theorem card (n : ℕ) : Fintype.card (FinitaryTMState n) = n + 1 := by
  rw [Fintype.card_congr (equivOptionFin n), Fintype.card_option, Fintype.card_fin]

/-- For $n > 0$, `FinitaryTMState n` is nontrivial since `FinitaryTMState.halt` and
`FinitaryTMState.work` $0$ are distinct. -/
theorem nontrivial_of_pos {n : ℕ} (hn : 0 < n) : Nontrivial (FinitaryTMState n) :=
  ⟨⟨.halt, .work ⟨0, hn⟩, nofun⟩⟩

/-- Canonical `Nontrivial` instance on `FinitaryTMState n` whenever `[NeZero n]`. -/
instance instNontrivial {n : ℕ} [NeZero n] : Nontrivial (FinitaryTMState n) :=
  nontrivial_of_pos (Nat.pos_of_ne_zero (NeZero.ne n))

/-- Canonical prefix inclusion of `FinitaryTMState m` into `FinitaryTMState n` for $m \le n$,
fixing `halt` and embedding working states via `Fin.castLE`. -/
def castLE {m n : ℕ} (h : m ≤ n) : FinitaryTMState m → FinitaryTMState n
  | .halt => .halt
  | .work i => .work (Fin.castLE h i)

/-- Definitional equality for `FinitaryTMState.castLE`. -/
lemma castLE_def {m n : ℕ} (h : m ≤ n) (q : FinitaryTMState m) :
    castLE h q =
      match q with
      | .halt => .halt
      | .work i => .work (Fin.castLE h i) := rfl

/-- State inclusion `FinitaryTMState.castLE` fixes `FinitaryTMState.halt`. -/
@[simp, grind =]
lemma castLE_halt {m n : ℕ} (h : m ≤ n) : castLE h (.halt : FinitaryTMState m) = .halt := rfl

/-- State inclusion `FinitaryTMState.castLE` embeds working state `i` via `Fin.castLE`. -/
@[simp, grind =]
lemma castLE_work {m n : ℕ} (h : m ≤ n) (i : Fin m) :
    castLE h (.work i) = .work (Fin.castLE h i) := rfl

/-- Reflexivity of `FinitaryTMState.castLE`: casting along $n \le n$ is the identity. -/
@[simp, grind =]
lemma castLE_rfl {n : ℕ} (h : n ≤ n) (q : FinitaryTMState n) : castLE h q = q := by
  cases q <;> simp

/-- Composition of `FinitaryTMState.castLE` along $l \le m \le n$ agrees with casting along the
transitive inequality. -/
@[simp, grind =]
lemma castLE_castLE {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (q : FinitaryTMState l) :
    castLE h₂ (castLE h₁ q) = castLE (h₁.trans h₂) q := by
  cases q <;> simp

/-- State inclusion `FinitaryTMState.castLE` is injective for every $m \le n$. -/
theorem castLE_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (castLE h) := by
  intro q₁ q₂ hq
  cases q₁ <;> cases q₂
  · rfl
  · nomatch hq
  · nomatch hq
  · simp only [castLE_work, work.injEq] at hq
    exact congrArg work (Fin.ext (by simpa using congrArg Fin.val hq))

/-- Two states in `FinitaryTMState m` have equal images under `castLE h` ($m \le n$) if and only if
they are equal. -/
@[simp, grind =]
lemma castLE_inj {m n : ℕ} (h : m ≤ n) {q₁ q₂ : FinitaryTMState m} :
    castLE h q₁ = castLE h q₂ ↔ q₁ = q₂ :=
  (castLE_injective h).eq_iff

/-- A cast state `castLE h q` ($m \le n$) equals `halt` if and only if $q$ equals `halt`. -/
@[simp, grind =]
lemma castLE_eq_halt_iff {m n : ℕ} (h : m ≤ n) (q : FinitaryTMState m) :
    castLE h q = .halt ↔ q = .halt := by
  cases q <;> simp

/-- Prefix state shift from `FinitaryTMState m` into `FinitaryTMState (p + m)`, fixing `halt` and
shifting working state indices by $p$ via `Fin.natAdd`. -/
def addLeft (p : ℕ) {m : ℕ} : FinitaryTMState m → FinitaryTMState (p + m)
  | .halt => .halt
  | .work i => .work (Fin.natAdd p i)

/-- Definitional equality for `FinitaryTMState.addLeft`. -/
lemma addLeft_def (p : ℕ) {m : ℕ} (q : FinitaryTMState m) :
    addLeft p q =
      match q with
      | .halt => .halt
      | .work i => .work (Fin.natAdd p i) := rfl

/-- Prefix state shift `FinitaryTMState.addLeft` fixes `FinitaryTMState.halt`. -/
@[simp, grind =]
lemma addLeft_halt (p : ℕ) {m : ℕ} : addLeft p (.halt : FinitaryTMState m) = .halt := rfl

/-- Prefix state shift `FinitaryTMState.addLeft` shifts working state `i` by `Fin.natAdd p`. -/
@[simp, grind =]
lemma addLeft_work (p : ℕ) {m : ℕ} (i : Fin m) :
    addLeft p (.work i) = .work (Fin.natAdd p i) := rfl

/-- Prefix state shift `FinitaryTMState.addLeft` is injective for every offset
$p \in \mathbb{N}$. -/
theorem addLeft_injective (p : ℕ) {m : ℕ} : Function.Injective (@addLeft p m) := by
  intro q₁ q₂ hq
  cases q₁ <;> cases q₂
  · rfl
  · nomatch hq
  · nomatch hq
  · simp only [addLeft_work, work.injEq] at hq
    have hval := congrArg Fin.val hq
    simp only [Fin.val_natAdd] at hval
    exact congrArg work (Fin.ext (Nat.add_left_cancel hval))

/-- Two states in `FinitaryTMState m` have equal images under `addLeft p` if and only if they are
equal. -/
@[simp, grind =]
lemma addLeft_inj (p : ℕ) {m : ℕ} {q₁ q₂ : FinitaryTMState m} :
    addLeft p q₁ = addLeft p q₂ ↔ q₁ = q₂ :=
  (addLeft_injective p).eq_iff

/-- A prefix-shifted state `addLeft p q` equals `halt` if and only if $q$ equals `halt`. -/
@[simp, grind =]
lemma addLeft_eq_halt_iff (p : ℕ) {m : ℕ} (q : FinitaryTMState m) :
    addLeft p q = .halt ↔ q = .halt := by
  cases q <;> simp

/-- Prefix-shifted states in `FinitaryTMState (p + m)` never hit working states below $p$. -/
theorem addLeft_ne_work_of_lt (p : ℕ) {m : ℕ} (q : FinitaryTMState m)
    {r : Fin (p + m)} (hr : r.val < p) : addLeft p q ≠ .work r := by
  cases q with
  | halt => nofun
  | work i =>
    intro h
    have hval := congrArg Fin.val (FinitaryTMState.work.inj h)
    simp only [Fin.val_natAdd] at hval
    omega

/-- Shifting by $0$ and identifying $0 + m = m$ via `castLE` is the identity on
`FinitaryTMState m`. -/
@[simp, grind =]
theorem castLE_addLeft_zero {m : ℕ} (h : 0 + m ≤ m) (q : FinitaryTMState m) :
    castLE h (addLeft 0 q) = q := by
  cases q with
  | halt => rfl
  | work i => exact congrArg work (Fin.ext (Nat.zero_add i.val))

/-- Composing `addLeft p` with `addLeft p'` agrees with `addLeft (p + p')` along
$p + (p' + m) \le (p + p') + m$. -/
@[simp, grind =]
theorem castLE_addLeft_addLeft (p p' : ℕ) {m : ℕ} (h : p + (p' + m) ≤ (p + p') + m)
    (q : FinitaryTMState m) :
    castLE h (addLeft p (addLeft p' q)) = addLeft (p + p') q := by
  cases q with
  | halt => rfl
  | work i => exact congrArg work (Fin.ext (Nat.add_assoc p p' i.val).symm)

end FinitaryTMState

end FinitaryTMState

section FinitaryTM

/-- An $n$-work-state classical finitary deterministic Turing machine on a one-way infinite binary
tape, specified by an initial state `FinitaryTM.initState` and a transition function
`FinitaryTM.trans`. -/
@[ext]
structure FinitaryTM (n : ℕ) where
  /-- Initial control state of the Turing machine. -/
  initState : FinitaryTMState n
  /-- Transition function mapping a working state $i \in \mathrm{Fin}\, n$ and scanned bit
  $b \in \mathrm{Bool}$ to $(q', b', d)$ in
  $\mathrm{FinitaryTMState}\, n \times \mathrm{Bool} \times \mathrm{HeadDir}$. -/
  trans : Fin n → Bool → FinitaryTMState n × Bool × HeadDir
  deriving DecidableEq

namespace FinitaryTM

/-- Default $n$-work-state finitary Turing machine starting in `FinitaryTMState.halt` and mapping
all working transitions to `(.halt, false, .stay)`. -/
instance instInhabited {n : ℕ} : Inhabited (FinitaryTM n) :=
  ⟨⟨.halt, fun _ _ ↦ (.halt, false, .stay)⟩⟩

/-- Equivalence between `FinitaryTM n` and the product of its initial-state type and transition
table type. -/
def equivProd (n : ℕ) :
    FinitaryTM n ≃ FinitaryTMState n × (Fin n → Bool → FinitaryTMState n × Bool × HeadDir) where
  toFun M := (M.initState, M.trans)
  invFun p := ⟨p.1, p.2⟩
  left_inv M := by cases M; rfl
  right_inv p := by cases p; rfl

/-- Definitional equality for `FinitaryTM.equivProd`. -/
lemma equivProd_def (n : ℕ) :
    equivProd n =
      { toFun := fun M ↦ (M.initState, M.trans)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun M ↦ by cases M; rfl
        right_inv := fun p ↦ by cases p; rfl } := rfl

/-- Applying `FinitaryTM.equivProd` extracts the pair `(M.initState, M.trans)`. -/
@[simp, grind =]
lemma equivProd_apply (n : ℕ) (M : FinitaryTM n) : equivProd n M = (M.initState, M.trans) := rfl

/-- Applying `(FinitaryTM.equivProd n).symm` constructs a machine from an initial state and
transition table. -/
@[simp, grind =]
lemma equivProd_symm_apply (n : ℕ)
    (p : FinitaryTMState n × (Fin n → Bool → FinitaryTMState n × Bool × HeadDir)) :
    (equivProd n).symm p = ⟨p.1, p.2⟩ := rfl

/-- Finite enumeration of all $n$-work-state finitary Turing machines `FinitaryTM n` via
`FinitaryTM.equivProd`. -/
instance instFintype {n : ℕ} : Fintype (FinitaryTM n) :=
  Fintype.ofEquiv _ (equivProd n).symm

/-- The finite type `FinitaryTM n` of $n$-work-state finitary Turing machines has cardinality
$(n + 1)(6(n + 1))^{2n}$. -/
@[simp]
theorem card (n : ℕ) : Fintype.card (FinitaryTM n) = (n + 1) * (6 * (n + 1)) ^ (2 * n) := by
  rw [Fintype.card_congr (equivProd n), Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_prod, FinitaryTMState.card, Fintype.card_fin,
    Fintype.card_bool, HeadDir.card, ← pow_mul]
  have h : (n + 1) * (2 * 3) = 6 * (n + 1) := by omega
  rw [h]

/-- For $n > 0$, `FinitaryTM n` is nontrivial, witnessed by machines starting in
`FinitaryTMState.halt` and `FinitaryTMState.work` $0$. -/
theorem nontrivial_of_pos {n : ℕ} (hn : 0 < n) : Nontrivial (FinitaryTM n) :=
  ⟨⟨⟨.halt, fun _ _ ↦ (.halt, false, .stay)⟩,
    ⟨.work ⟨0, hn⟩, fun _ _ ↦ (.halt, false, .stay)⟩,
    fun h ↦ by nomatch congrArg FinitaryTM.initState h⟩⟩

/-- Canonical `Nontrivial` instance on `FinitaryTM n` whenever `[NeZero n]`. -/
instance instNontrivial {n : ℕ} [NeZero n] : Nontrivial (FinitaryTM n) :=
  nontrivial_of_pos (Nat.pos_of_ne_zero (NeZero.ne n))

section Execution

variable {m n : ℕ}

/-- Single-step transition of a finitary Turing machine $M$ on a 1-tape configuration $c$. Halting
configurations remain fixed; working configurations write the new bit at `c.head`, move the head,
and transition to the new control state. -/
def step (M : FinitaryTM n) (c : OneTapeTMConfig (FinitaryTMState n)) :
    OneTapeTMConfig (FinitaryTMState n) :=
  match c.state with
  | .halt => c
  | .work i =>
    let res := M.trans i (c.tape c.head)
    ⟨res.1, res.2.2.move c.head, Function.update c.tape c.head res.2.1⟩

/-- Definitional equality for `FinitaryTM.step`. -/
lemma step_def (M : FinitaryTM n) (c : OneTapeTMConfig (FinitaryTMState n)) :
    M.step c =
      match c.state with
      | .halt => c
      | .work i =>
        let res := M.trans i (c.tape c.head)
        ⟨res.1, res.2.2.move c.head, Function.update c.tape c.head res.2.1⟩ := rfl

/-- Single-step execution fixes any configuration whose control state is `FinitaryTMState.halt`. -/
@[simp, grind =]
lemma step_halt (M : FinitaryTM n) (h : ℕ) (T : ℕ → Bool) : M.step ⟨.halt, h, T⟩ = ⟨.halt, h, T⟩ :=
  rfl

/-- Single-step execution fixes any configuration `c` satisfying `c.state = .halt`. -/
@[simp]
lemma step_of_state_eq_halt (M : FinitaryTM n) {c : OneTapeTMConfig (FinitaryTMState n)}
    (hc : c.state = .halt) : M.step c = c := by
  cases c with
  | mk state head tape =>
    dsimp at hc
    subst hc
    rfl

/-- Single-step execution on a working configuration `⟨.work i, h, T⟩` applies `M.trans i (T h)` to
update the control state, head position, and scanned tape cell. -/
@[simp, grind =]
lemma step_work (M : FinitaryTM n) (i : Fin n) (h : ℕ) (T : ℕ → Bool) :
    M.step ⟨.work i, h, T⟩ =
      ⟨(M.trans i (T h)).1, (M.trans i (T h)).2.2.move h,
        Function.update T h (M.trans i (T h)).2.1⟩ := rfl

/-- A single transition of $M$ increases the head cell position by at most $1$. -/
theorem step_head_le (M : FinitaryTM n) (c : OneTapeTMConfig (FinitaryTMState n)) :
    (M.step c).head ≤ c.head + 1 := by
  rcases c with ⟨q, h, T⟩
  cases q with
  | halt =>
    dsimp [step]
    omega
  | work i =>
    dsimp [step]
    exact HeadDir.move_le_succ _ h

/-- A single transition of $M$ leaves all tape cells strictly away from `c.head` unchanged. -/
theorem step_tape_eq_of_ne_head (M : FinitaryTM n) (c : OneTapeTMConfig (FinitaryTMState n))
    {j : ℕ} (hj : j ≠ c.head) :
    (M.step c).tape j = c.tape j := by
  rcases c with ⟨q, h, T⟩
  cases q with
  | halt => rfl
  | work i =>
    dsimp [step]
    exact Function.update_of_ne hj _ _

/-- Initial configuration of a finitary Turing machine $M$ on an input tape
$\mathrm{input} : \mathbb{N} \to \mathrm{Bool}$, starting in `M.initState` with head at cell $0$. -/
def initConfig (M : FinitaryTM n) (input : ℕ → Bool) : OneTapeTMConfig (FinitaryTMState n) :=
  ⟨M.initState, 0, input⟩

/-- Definitional equality for `FinitaryTM.initConfig`. -/
lemma initConfig_def (M : FinitaryTM n) (input : ℕ → Bool) :
    M.initConfig input = ⟨M.initState, 0, input⟩ := rfl

/-- Control state of `M.initConfig input` is `M.initState`. -/
@[simp, grind =]
lemma initConfig_state (M : FinitaryTM n) (input : ℕ → Bool) :
    (M.initConfig input).state = M.initState := rfl

/-- Head position of `M.initConfig input` is cell $0$. -/
@[simp, grind =]
lemma initConfig_head (M : FinitaryTM n) (input : ℕ → Bool) : (M.initConfig input).head = 0 := rfl

/-- Tape of `M.initConfig input` is `input`. -/
@[simp, grind =]
lemma initConfig_tape (M : FinitaryTM n) (input : ℕ → Bool) :
    (M.initConfig input).tape = input := rfl

/-- Configuration of a finitary Turing machine $M$ after $k \in \mathbb{N}$ transitions from
`M.initConfig input`. -/
def evalSteps (M : FinitaryTM n) : ℕ → (ℕ → Bool) → OneTapeTMConfig (FinitaryTMState n)
  | 0, input => M.initConfig input
  | k + 1, input => M.step (M.evalSteps k input)

/-- Zero-step evaluation `M.evalSteps 0 input` is `M.initConfig input`. -/
@[simp, grind =]
lemma evalSteps_zero (M : FinitaryTM n) (input : ℕ → Bool) :
    M.evalSteps 0 input = M.initConfig input := rfl

/-- Evaluating $k + 1$ steps applies `M.step` to the $k$-step configuration. -/
@[simp, grind =]
lemma evalSteps_succ (M : FinitaryTM n) (k : ℕ) (input : ℕ → Bool) :
    M.evalSteps (k + 1) input = M.step (M.evalSteps k input) := rfl

/-- The $k$-step evaluation `FinitaryTM.evalSteps` coincides with the $k$-fold iterate of
`FinitaryTM.step` applied to `FinitaryTM.initConfig`. -/
theorem evalSteps_eq_iterate (M : FinitaryTM n) (k : ℕ) (input : ℕ → Bool) :
    M.evalSteps k input = (M.step^[k]) (M.initConfig input) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [evalSteps_succ, ih, Function.iterate_succ_apply']

/-- Evaluating $k_1 + k_2$ steps from `input` is obtained by applying $k_2$ iterates of `M.step`
to the $k_1$-step configuration. -/
theorem evalSteps_add (M : FinitaryTM n) (k₁ k₂ : ℕ) (input : ℕ → Bool) :
    M.evalSteps (k₁ + k₂) input = (M.step^[k₂]) (M.evalSteps k₁ input) := by
  induction k₂ with
  | zero => rfl
  | succ k₂ ih =>
    rw [Nat.add_succ, evalSteps_succ, ih, Function.iterate_succ_apply']

/-- Halting persistence: once `M.evalSteps k input` enters `FinitaryTMState.halt`, the
configuration stays fixed for all $k' \ge k$. -/
theorem evalSteps_eq_of_state_eq_halt (M : FinitaryTM n) {input : ℕ → Bool} {k k' : ℕ}
    (hhalt : (M.evalSteps k input).state = .halt) (hle : k ≤ k') :
    M.evalSteps k' input = M.evalSteps k input := by
  induction k', hle using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    rw [evalSteps_succ, ih, step_of_state_eq_halt M hhalt]

/-- After $k$ steps from cell $0$, the head position of `M.evalSteps k input` is at most $k$. -/
theorem evalSteps_head_le (M : FinitaryTM n) (k : ℕ) (input : ℕ → Bool) :
    (M.evalSteps k input).head ≤ k := by
  simpa [evalSteps_eq_iterate] using
    OneTapeTMConfig.iterate_head_le M.step M.step_head_le k (M.initConfig input)

/-- After $k$ steps on `input`, every tape cell at index $i \ge k$ retains its initial value
$\mathrm{input}(i)$. -/
theorem evalSteps_tape_eq_of_ge (M : FinitaryTM n) (k : ℕ) (input : ℕ → Bool) {i : ℕ}
    (hi : k ≤ i) :
    (M.evalSteps k input).tape i = input i := by
  rw [evalSteps_eq_iterate]
  exact OneTapeTMConfig.iterate_tape_eq_of_ge M.step M.step_head_le
    (fun c j hj ↦ M.step_tape_eq_of_ne_head c hj) k (M.initConfig input) (by simpa using hi)

/-- Predicate asserting that $M$ is in `FinitaryTMState.halt` after $k$ steps on `input`. -/
def HaltsInSteps (M : FinitaryTM n) (input : ℕ → Bool) (k : ℕ) : Prop :=
  (M.evalSteps k input).state = .halt

/-- Definitional equality for `FinitaryTM.HaltsInSteps`. -/
lemma haltsInSteps_def (M : FinitaryTM n) (input : ℕ → Bool) (k : ℕ) :
    M.HaltsInSteps input k = ((M.evalSteps k input).state = .halt) := rfl

/-- Unfolding equivalence for `FinitaryTM.HaltsInSteps`. -/
@[simp, grind =]
lemma haltsInSteps_iff (M : FinitaryTM n) (input : ℕ → Bool) (k : ℕ) :
    M.HaltsInSteps input k ↔ (M.evalSteps k input).state = .halt := Iff.rfl

/-- Decidability of whether $M$ is in `FinitaryTMState.halt` after $k$ steps on `input`. -/
instance instDecidableHaltsInSteps (M : FinitaryTM n) (input : ℕ → Bool) (k : ℕ) :
    Decidable (M.HaltsInSteps input k) :=
  inferInstanceAs (Decidable ((M.evalSteps k input).state = .halt))

/-- Monotonicity of halting in steps: if $M$ has halted by step $k$ on `input`, then $M$ is still
halted at every step $k' \ge k$. -/
theorem HaltsInSteps.mono {M : FinitaryTM n} {input : ℕ → Bool} {k k' : ℕ}
    (hk : M.HaltsInSteps input k) (hle : k ≤ k') :
    M.HaltsInSteps input k' := by
  rw [haltsInSteps_iff, M.evalSteps_eq_of_state_eq_halt hk hle]
  exact hk

/-- Predicate asserting that $M$ eventually reaches `FinitaryTMState.halt` on `input`. -/
def Halts (M : FinitaryTM n) (input : ℕ → Bool) : Prop :=
  ∃ k : ℕ, M.HaltsInSteps input k

/-- Definitional equality for `FinitaryTM.Halts`. -/
lemma halts_def (M : FinitaryTM n) (input : ℕ → Bool) :
    M.Halts input = (∃ k : ℕ, M.HaltsInSteps input k) := rfl

/-- Unfolding equivalence for `FinitaryTM.Halts`. -/
@[simp, grind =]
lemma halts_iff (M : FinitaryTM n) (input : ℕ → Bool) :
    M.Halts input ↔ ∃ k : ℕ, M.HaltsInSteps input k := Iff.rfl

/-- Evaluation time of $M$ on `input`, equal to the least step $k \in \mathbb{N}$ at which $M$
reaches `FinitaryTMState.halt` when `M.Halts input` holds, and $0$ otherwise. -/
noncomputable def evalTime (M : FinitaryTM n) (input : ℕ → Bool) : ℕ := by
  classical exact if h : M.Halts input then Nat.find h else 0

/-- Definitional equality for `FinitaryTM.evalTime`. -/
lemma evalTime_def (M : FinitaryTM n) (input : ℕ → Bool) :
    M.evalTime input = (by classical exact if h : M.Halts input then Nat.find h else 0) := rfl

/-- When $M$ halts on `input`, `M.evalTime input` equals the least halting step `Nat.find h`. -/
lemma evalTime_of_halts {M : FinitaryTM n} {input : ℕ → Bool} (h : M.Halts input) :
    M.evalTime input = Nat.find h := by
  classical
  dsimp [evalTime]
  rw [dite_eq_left h]

/-- When $M$ does not halt on `input`, `M.evalTime input` defaults to $0$. -/
lemma evalTime_of_not_halts {M : FinitaryTM n} {input : ℕ → Bool} (h : ¬ M.Halts input) :
    M.evalTime input = 0 := by
  classical
  dsimp [evalTime]
  rw [dite_eq_right h]

/-- When $M$ halts on `input`, $M$ is in the halting state at step `M.evalTime input`. -/
theorem haltsInSteps_evalTime {M : FinitaryTM n} {input : ℕ → Bool} (h : M.Halts input) :
    M.HaltsInSteps input (M.evalTime input) := by
  rw [evalTime_of_halts h]
  exact Nat.find_spec h

/-- Any step count $k$ at which $M$ is halted on `input` upper-bounds `M.evalTime input`. -/
theorem evalTime_le_of_haltsInSteps {M : FinitaryTM n} {input : ℕ → Bool} {k : ℕ}
    (hk : M.HaltsInSteps input k) : M.evalTime input ≤ k := by
  have h : M.Halts input := ⟨k, hk⟩
  rw [evalTime_of_halts h]
  exact Nat.find_min' h hk

/-- At any halting step count $k$, the configuration `M.evalSteps k input` equals the configuration
at the least halting step `M.evalTime input`. -/
theorem evalSteps_eq_evalSteps_evalTime_of_haltsInSteps {M : FinitaryTM n} {input : ℕ → Bool}
    {k : ℕ} (hk : M.HaltsInSteps input k) :
    M.evalSteps k input = M.evalSteps (M.evalTime input) input :=
  M.evalSteps_eq_of_state_eq_halt (M.haltsInSteps_evalTime ⟨k, hk⟩)
    (M.evalTime_le_of_haltsInSteps hk)

/-- No step strictly preceding `M.evalTime input` is a halting step of $M$ on `input`. -/
theorem not_haltsInSteps_of_lt_evalTime {M : FinitaryTM n} {input : ℕ → Bool} {j : ℕ}
    (hj : j < M.evalTime input) : ¬ M.HaltsInSteps input j :=
  fun h ↦ Nat.not_le_of_lt hj (M.evalTime_le_of_haltsInSteps h)

/-- Uniqueness of the first halting step: if $M$ is halted at step $k$ and not halted at any step
$j < k$, then `M.evalTime input = k`. -/
theorem evalTime_eq_of_first_halt {M : FinitaryTM n} {input : ℕ → Bool} {k : ℕ}
    (hk : M.HaltsInSteps input k) (hmin : ∀ j < k, ¬ M.HaltsInSteps input j) :
    M.evalTime input = k := by
  apply le_antisymm (M.evalTime_le_of_haltsInSteps hk)
  by_contra! hlt
  exact hmin (M.evalTime input) hlt (M.haltsInSteps_evalTime ⟨k, hk⟩)

/-- Given that $M$ is halted at step $k$ on `input`, `M.evalTime input = k` holds if and only if
$M$ is not halted at any step $j < k$. -/
theorem evalTime_eq_iff_of_haltsInSteps {M : FinitaryTM n} {input : ℕ → Bool} {k : ℕ}
    (hk : M.HaltsInSteps input k) :
    M.evalTime input = k ↔ ∀ j < k, ¬ M.HaltsInSteps input j :=
  ⟨fun heq _ hj ↦ M.not_haltsInSteps_of_lt_evalTime (heq ▸ hj), M.evalTime_eq_of_first_halt hk⟩

/-- Output tape produced by $M$ on `input` at step `M.evalTime input` (which coincides with the
initial tape `input` at step $0$ if $M$ does not halt on `input`). -/
noncomputable def outputTape (M : FinitaryTM n) (input : ℕ → Bool) : ℕ → Bool :=
  (M.evalSteps (M.evalTime input) input).tape

/-- Definitional equality for `FinitaryTM.outputTape`. -/
lemma outputTape_def (M : FinitaryTM n) (input : ℕ → Bool) :
    M.outputTape input = (M.evalSteps (M.evalTime input) input).tape := rfl

/-- If $M$ is in the halting state after $k$ steps on `input`, then `M.outputTape input` coincides
with the tape at step $k$. -/
theorem outputTape_eq_of_haltsInSteps {M : FinitaryTM n} {input : ℕ → Bool} {k : ℕ}
    (hk : M.HaltsInSteps input k) :
    M.outputTape input = (M.evalSteps k input).tape := by
  rw [outputTape_def, M.evalSteps_eq_evalSteps_evalTime_of_haltsInSteps hk]

/-- When $M$ does not halt on `input`, `M.outputTape input` equals the initial tape `input`. -/
theorem outputTape_of_not_halts {M : FinitaryTM n} {input : ℕ → Bool}
    (h : ¬ M.Halts input) : M.outputTape input = input := by
  rw [outputTape_def, evalTime_of_not_halts h, evalSteps_zero, initConfig_tape]

/-- State-padding embedding of `FinitaryTM m` into `FinitaryTM n` for $m \le n$, embedding
reachable states via `FinitaryTMState.castLE` and mapping padded states $i \ge m$ to
`(.halt, false, .stay)`. -/
def castLE (h : m ≤ n) (M : FinitaryTM m) : FinitaryTM n where
  initState := FinitaryTMState.castLE h M.initState
  trans i b :=
    if hi : i.val < m then
      let res := M.trans ⟨i.val, hi⟩ b
      (FinitaryTMState.castLE h res.1, res.2.1, res.2.2)
    else
      (.halt, false, .stay)

/-- Definitional equality for `FinitaryTM.castLE`. -/
lemma castLE_def (h : m ≤ n) (M : FinitaryTM m) :
    M.castLE h =
      { initState := FinitaryTMState.castLE h M.initState
        trans := fun i b ↦
          if hi : i.val < m then
            let res := M.trans ⟨i.val, hi⟩ b
            (FinitaryTMState.castLE h res.1, res.2.1, res.2.2)
          else
            (.halt, false, .stay) } := rfl

/-- Initial control state of the state-padded machine `M.castLE h`. -/
@[simp, grind =]
lemma castLE_initState (h : m ≤ n) (M : FinitaryTM m) :
    (M.castLE h).initState = FinitaryTMState.castLE h M.initState := rfl

/-- Reflexivity of `FinitaryTM.castLE`: padding along $n \le n$ is the identity. -/
@[simp, grind =]
lemma castLE_rfl (h : n ≤ n) (M : FinitaryTM n) : M.castLE h = M := by
  ext : 1
  · exact FinitaryTMState.castLE_rfl h M.initState
  · funext i b
    simp only [castLE, i.isLt, ↓reduceDIte]
    rcases hres : M.trans i b with ⟨q, bw, d⟩
    simp [FinitaryTMState.castLE_rfl]

/-- Transitivity of `FinitaryTM.castLE` along $l \le m \le n$. -/
@[simp, grind =]
lemma castLE_castLE {l : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (M : FinitaryTM l) :
    (M.castLE h₁).castLE h₂ = M.castLE (h₁.trans h₂) := by
  ext : 1
  · exact FinitaryTMState.castLE_castLE h₁ h₂ M.initState
  · funext i b
    dsimp [castLE]
    by_cases hi₁ : i.val < l
    · have hi₂ : i.val < m := lt_of_lt_of_le hi₁ h₁
      simp [hi₁, hi₂, FinitaryTMState.castLE_castLE]
    · by_cases hi₂ : i.val < m <;> simp [hi₁, hi₂]

/-- State padding `FinitaryTM.castLE` is injective for every $m \le n$. -/
theorem castLE_injective (h : m ≤ n) : Function.Injective (FinitaryTM.castLE h) := by
  intro M₁ M₂ hM
  ext : 1
  · exact FinitaryTMState.castLE_injective h (congrArg FinitaryTM.initState hM)
  · funext i b
    have htr := congrFun (congrFun (congrArg FinitaryTM.trans hM) (Fin.castLE h i)) b
    simp only [castLE, Fin.val_castLE, i.isLt, ↓reduceDIte] at htr
    rcases h₁ : M₁.trans i b with ⟨q₁, b₁, d₁⟩
    rcases h₂ : M₂.trans i b with ⟨q₂, b₂, d₂⟩
    rw [h₁, h₂] at htr
    simp only [Prod.mk.injEq] at htr
    exact Prod.ext (FinitaryTMState.castLE_injective h htr.1) (Prod.ext htr.2.1 htr.2.2)

/-- Two machines in `FinitaryTM m` have equal state-padded images under `castLE h` ($m \le n$) if
and only if they are equal. -/
@[simp, grind =]
lemma castLE_inj (h : m ≤ n) {M₁ M₂ : FinitaryTM m} :
    M₁.castLE h = M₂.castLE h ↔ M₁ = M₂ :=
  (castLE_injective h).eq_iff

/-- At every step $k$ on `input`, the state-padded machine `M.castLE h` has the same head and tape
as $M$ and control state obtained by applying `FinitaryTMState.castLE h`. -/
@[simp, grind =]
theorem evalSteps_castLE (h : m ≤ n) (M : FinitaryTM m) (k : ℕ) (input : ℕ → Bool) :
    (M.castLE h).evalSteps k input =
      ⟨FinitaryTMState.castLE h (M.evalSteps k input).state,
        (M.evalSteps k input).head,
        (M.evalSteps k input).tape⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [evalSteps_succ, ih, evalSteps_succ]
    rcases M.evalSteps k input with ⟨q, head, tape⟩
    cases q with
    | halt => rfl
    | work i => simp [step, castLE, i.isLt]

/-- State padding preserves halting at step $k$ on every input tape. -/
@[grind =]
theorem haltsInSteps_castLE_iff (h : m ≤ n) (M : FinitaryTM m) (input : ℕ → Bool) (k : ℕ) :
    (M.castLE h).HaltsInSteps input k ↔ M.HaltsInSteps input k := by
  simp

/-- State padding preserves eventual halting on every input tape. -/
@[grind =]
theorem halts_castLE_iff (h : m ≤ n) (M : FinitaryTM m) (input : ℕ → Bool) :
    (M.castLE h).Halts input ↔ M.Halts input := by
  simp

/-- State padding preserves `FinitaryTM.evalTime` on every input tape. -/
@[simp, grind =]
theorem evalTime_castLE (h : m ≤ n) (M : FinitaryTM m) (input : ℕ → Bool) :
    (M.castLE h).evalTime input = M.evalTime input := by
  by_cases hhalt : M.Halts input
  · have hhalt' : (M.castLE h).Halts input := (halts_castLE_iff h M input).2 hhalt
    apply le_antisymm
    · exact (M.castLE h).evalTime_le_of_haltsInSteps
        ((haltsInSteps_castLE_iff h M input (M.evalTime input)).2
          (M.haltsInSteps_evalTime hhalt))
    · exact M.evalTime_le_of_haltsInSteps
        ((haltsInSteps_castLE_iff h M input ((M.castLE h).evalTime input)).1
          ((M.castLE h).haltsInSteps_evalTime hhalt'))
  · have hhalt' : ¬ (M.castLE h).Halts input := by rwa [halts_castLE_iff]
    rw [evalTime_of_not_halts hhalt', evalTime_of_not_halts hhalt]

/-- State padding preserves `FinitaryTM.outputTape` on every input tape. -/
@[simp, grind =]
theorem outputTape_castLE (h : m ≤ n) (M : FinitaryTM m) (input : ℕ → Bool) :
    (M.castLE h).outputTape input = M.outputTape input := by
  rw [outputTape_def, outputTape_def, evalTime_castLE, evalSteps_castLE]

end Execution

end FinitaryTM

/-- Explicit $n$-work-state finitary Turing machine that starts directly in `FinitaryTMState.halt`
and leaves every input tape unchanged in $0$ steps. -/
def finitaryHaltTM (n : ℕ) : FinitaryTM n :=
  ⟨.halt, fun _ _ ↦ (.halt, false, .stay)⟩

/-- Definitional equality for `finitaryHaltTM`. -/
lemma finitaryHaltTM_def (n : ℕ) :
    finitaryHaltTM n = ⟨.halt, fun _ _ ↦ (.halt, false, .stay)⟩ := rfl

/-- At every step $k \in \mathbb{N}$ on `input`, `finitaryHaltTM n` remains in state
`FinitaryTMState.halt` at head $0$ with tape `input`. -/
@[simp, grind =]
theorem finitaryHaltTM_evalSteps (n k : ℕ) (input : ℕ → Bool) :
    (finitaryHaltTM n).evalSteps k input = ⟨.halt, 0, input⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [FinitaryTM.evalSteps_succ, ih, FinitaryTM.step_halt]

/-- The machine `finitaryHaltTM n` is already in `FinitaryTMState.halt` at step $0$. -/
theorem finitaryHaltTM_haltsInSteps_zero (n : ℕ) (input : ℕ → Bool) :
    (finitaryHaltTM n).HaltsInSteps input 0 := rfl

/-- The machine `finitaryHaltTM n` halts on every input tape. -/
theorem finitaryHaltTM_halts (n : ℕ) (input : ℕ → Bool) :
    (finitaryHaltTM n).Halts input :=
  ⟨0, finitaryHaltTM_haltsInSteps_zero n input⟩

/-- The evaluation time of `finitaryHaltTM n` on any input tape is $0$. -/
@[simp, grind =]
theorem finitaryHaltTM_evalTime (n : ℕ) (input : ℕ → Bool) :
    (finitaryHaltTM n).evalTime input = 0 :=
  Nat.eq_zero_of_le_zero
    ((finitaryHaltTM n).evalTime_le_of_haltsInSteps (finitaryHaltTM_haltsInSteps_zero n input))

/-- The output tape of `finitaryHaltTM n` on any input tape `input` is `input`. -/
@[simp, grind =]
theorem finitaryHaltTM_outputTape (n : ℕ) (input : ℕ → Bool) :
    (finitaryHaltTM n).outputTape input = input := by
  rw [FinitaryTM.outputTape_def, finitaryHaltTM_evalSteps]

/-- Explicit non-halting $1$-work-state finitary Turing machine that starts in working state $0$
and loops forever in working state $0$ while writing `false` and staying in place. -/
def finitaryLoopTM : FinitaryTM 1 :=
  ⟨.work ⟨0, Nat.zero_lt_one⟩, fun _ _ ↦ (.work ⟨0, Nat.zero_lt_one⟩, false, .stay)⟩

/-- Definitional equality for `finitaryLoopTM`. -/
lemma finitaryLoopTM_def :
    finitaryLoopTM =
      ⟨.work ⟨0, Nat.zero_lt_one⟩, fun _ _ ↦ (.work ⟨0, Nat.zero_lt_one⟩, false, .stay)⟩ := rfl

/-- At every step $k \in \mathbb{N}$ and on every input tape, `finitaryLoopTM` is in working state
$0$. -/
@[simp, grind =]
theorem finitaryLoopTM_evalSteps_state (k : ℕ) (input : ℕ → Bool) :
    (finitaryLoopTM.evalSteps k input).state = .work ⟨0, Nat.zero_lt_one⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [FinitaryTM.evalSteps_succ]
    rcases h : finitaryLoopTM.evalSteps k input with ⟨q, head, tape⟩
    rw [h] at ih
    dsimp at ih
    subst ih
    rfl

/-- On any input tape with $\mathrm{input}(0) = \mathrm{false}$, `finitaryLoopTM` stays at
configuration `(work 0, 0, input)` for every step $k \in \mathbb{N}$. -/
theorem finitaryLoopTM_evalSteps_of_zero_eq_false (k : ℕ) {input : ℕ → Bool}
    (h0 : input 0 = false) :
    finitaryLoopTM.evalSteps k input = ⟨.work ⟨0, Nat.zero_lt_one⟩, 0, input⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [FinitaryTM.evalSteps_succ, ih]
    dsimp [FinitaryTM.step, finitaryLoopTM]
    congr 1
    rw [← h0]
    exact Function.update_eq_self 0 input

/-- The machine `finitaryLoopTM` never halts on any input tape. -/
theorem not_halts_finitaryLoopTM (input : ℕ → Bool) : ¬ finitaryLoopTM.Halts input := by
  rintro ⟨k, hk⟩
  rw [FinitaryTM.haltsInSteps_iff, finitaryLoopTM_evalSteps_state] at hk
  nomatch hk

/-- For every work-state count $n \in \mathbb{N}$ and input tape `input`, there exists an
$n$-work-state finitary Turing machine that halts on `input`. -/
theorem exists_halts_all (n : ℕ) (input : ℕ → Bool) : ∃ M : FinitaryTM n, M.Halts input :=
  ⟨finitaryHaltTM n, finitaryHaltTM_halts n input⟩

/-- For every work-state count $n \ge 1$ and input tape `input`, there exists an $n$-work-state
finitary Turing machine that does not halt on `input`. -/
theorem exists_not_halts_of_one_le {n : ℕ} (hn : 1 ≤ n) (input : ℕ → Bool) :
    ∃ M : FinitaryTM n, ¬ M.Halts input :=
  ⟨finitaryLoopTM.castLE hn,
    by rw [FinitaryTM.halts_castLE_iff]; exact not_halts_finitaryLoopTM input⟩

/-- Non-vacuity witness on the nontrivial carrier `FinitaryTM 1`: for every input tape there exists
a $1$-work-state finitary Turing machine that halts on `input`. -/
theorem exists_halts (input : ℕ → Bool) : ∃ M : FinitaryTM 1, M.Halts input :=
  exists_halts_all 1 input

/-- Non-tautology witness on the nontrivial carrier `FinitaryTM 1`: for every input tape there
exists a $1$-work-state finitary Turing machine that does not halt on `input`. -/
theorem exists_not_halts (input : ℕ → Bool) : ∃ M : FinitaryTM 1, ¬ M.Halts input :=
  ⟨finitaryLoopTM, not_halts_finitaryLoopTM input⟩

end FinitaryTM
