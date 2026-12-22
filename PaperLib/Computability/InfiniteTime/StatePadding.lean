module

public import PaperLib.Computability.InfiniteTime.Basic

/-!
# State-Padding Embeddings and Cantor Diagonalization for ITTMs

This module establishes functorial state-padding embeddings across working-state budgets $m \le n$
for $1$-tape (`ITTM1`) and $3$-tape (`ITTM3`) Infinite-Time Turing Machines, proves transfinite
trajectory, halting, and partial-function invariance under state padding, characterizes
$\le n$-state ITTM computability by exact $n$-state machines, and proves Cantor diagonalization
uncomputability theorems over $IT\text{-}\mathcal{C}$ and clean $1$-tape unary computability.

## Main declarations

- `ITTMState.castLE`, `FinitaryTMState.toITTMState_castLE`, `ITTMActiveState.castLE`,
  `ITTMActiveState.toState_castLE`: control-state and active-state padding inclusions.
- `ITTM1.castLE`, `ITTM1.step_castLE`, `ITTM1.evalConfig_castLE`,
  `ITTM1.firstHaltsAt_castLE_iff`, `ITTM1.halts_castLE_iff`: $1$-tape ITTM state padding.
- `ITTM3.castLE`, `ITTM3.step_castLE`, `ITTM3.evalConfigTapes_castLE`, `ITTM3.evalConfig_castLE`,
  `ITTM3.firstHaltsAt_castLE_iff`, `ITTM3.halts_castLE_iff`, `ITTM3.evalPartFun_castLE`: $3$-tape
  ITTM state padding.
- `isITTMComputableWithAtMostStates_iff`: exact $n$-state characterization of
  `IsITTMComputableWithAtMostStates`.
- `loopITTM3`, `loopITTM3_evalConfig_state_eq_limit`, `not_halts_loopITTM3`,
  `exists_not_isITTMComputable`, `exists_not_isITTMComputableWithAtMostStates`,
  `exists_not_isOneTapeITTMComputableUnary`: limit-looping machine and Cantor diagonalization.
-/

@[expose] public section

section ControlStatePadding

namespace ITTMState

variable {m n p : ℕ}

/-- Canonical control-state padding inclusion of `ITTMState m` into `ITTMState n` for $m \le n$,
fixing `ITTMState.halt` and `ITTMState.limit` and embedding working states via `Fin.castLE`. -/
def castLE (h : m ≤ n) : ITTMState m → ITTMState n
  | .halt => .halt
  | .limit => .limit
  | .work i => .work (Fin.castLE h i)

/-- Definitional equality for `ITTMState.castLE`. -/
lemma castLE_def (h : m ≤ n) (q : ITTMState m) :
    q.castLE h =
      match q with | .halt => .halt | .limit => .limit | .work i => .work (Fin.castLE h i) := rfl

/-- `ITTMState.castLE` fixes `ITTMState.halt`. -/
@[simp, grind =] lemma castLE_halt (h : m ≤ n) : (.halt : ITTMState m).castLE h = .halt := rfl

/-- `ITTMState.castLE` fixes `ITTMState.limit`. -/
@[simp, grind =] lemma castLE_limit (h : m ≤ n) : (.limit : ITTMState m).castLE h = .limit := rfl

/-- `ITTMState.castLE` maps `ITTMState.work i` to `ITTMState.work (Fin.castLE h i)`. -/
@[simp, grind =] lemma castLE_work (h : m ≤ n) (i : Fin m) :
    (ITTMState.work i).castLE h = .work (Fin.castLE h i) := rfl

/-- Reflexivity of `ITTMState.castLE`: padding along $n \le n$ is the identity on `ITTMState n`. -/
@[simp, grind =] lemma castLE_rfl (h : n ≤ n) (q : ITTMState n) : q.castLE h = q := by
  cases q <;> simp

/-- Functorial composition of `ITTMState.castLE` along $m \le n \le p$. -/
@[simp, grind =] lemma castLE_castLE (hmn : m ≤ n) (hnp : n ≤ p) (q : ITTMState m) :
    (q.castLE hmn).castLE hnp = q.castLE (hmn.trans hnp) := by cases q <;> simp

/-- Control-state padding `ITTMState.castLE` is injective for every $m \le n$. -/
theorem castLE_injective (h : m ≤ n) : Function.Injective (castLE h) := by
  intro q₁ q₂ hq
  cases q₁ <;> cases q₂ <;>
    simp only [castLE_halt, castLE_limit, castLE_work, reduceCtorEq, work.injEq,
      Fin.castLE_inj] at hq ⊢
  exact hq

/-- Two states in `ITTMState m` have equal images under `ITTMState.castLE` iff they are equal. -/
@[simp, grind =] lemma castLE_inj (h : m ≤ n) {q₁ q₂ : ITTMState m} :
    q₁.castLE h = q₂.castLE h ↔ q₁ = q₂ := (castLE_injective h).eq_iff

/-- A padded control state equals `ITTMState.halt` if and only if the original state does. -/
@[simp, grind =] lemma castLE_eq_halt_iff (h : m ≤ n) (q : ITTMState m) :
    q.castLE h = .halt ↔ q = .halt := by cases q <;> simp

/-- A padded control state equals `ITTMState.limit` if and only if the original state does. -/
@[simp, grind =] lemma castLE_eq_limit_iff (h : m ≤ n) (q : ITTMState m) :
    q.castLE h = .limit ↔ q = .limit := by cases q <;> simp

end ITTMState

private lemma prod_castLE_ext {α β : Type*} {m n : ℕ} (h : m ≤ n)
    {p₁ p₂ : ITTMState m × α × β}
    (ht : (p₁.1.castLE h, p₁.2.1, p₁.2.2) = (p₂.1.castLE h, p₂.2.1, p₂.2.2)) : p₁ = p₂ :=
  Prod.ext (ITTMState.castLE_injective h (congrArg Prod.fst ht))
    (Prod.ext (congrArg (fun p ↦ p.2.1) ht) (congrArg (fun p ↦ p.2.2) ht))

end ControlStatePadding

section FinitaryStatePadding

namespace FinitaryTMState

variable {m n : ℕ}

/-- Classical finitary control-state inclusion `FinitaryTMState.toITTMState` commutes with
`FinitaryTMState.castLE` and `ITTMState.castLE` for $m \le n$. -/
@[simp, grind =] lemma toITTMState_castLE (h : m ≤ n) (q : FinitaryTMState m) :
    (q.castLE h).toITTMState = q.toITTMState.castLE h := by
  cases q with
  | halt => simp only [castLE_halt, toITTMState_halt, ITTMState.castLE_halt]
  | work i => simp only [castLE_work, toITTMState_work, ITTMState.castLE_work]

end FinitaryTMState

end FinitaryStatePadding

section ActiveStatePadding

namespace ITTMActiveState

variable {m n p : ℕ}

/-- Canonical active-state padding inclusion of `ITTMActiveState m` into `ITTMActiveState n` for
$m \le n$, fixing `ITTMActiveState.limit` and embedding working states via `Fin.castLE`. -/
def castLE (h : m ≤ n) : ITTMActiveState m → ITTMActiveState n
  | .limit => .limit
  | .work i => .work (Fin.castLE h i)

/-- Definitional equality for `ITTMActiveState.castLE`. -/
lemma castLE_def (h : m ≤ n) (q : ITTMActiveState m) :
    q.castLE h = match q with | .limit => .limit | .work i => .work (Fin.castLE h i) := rfl

/-- `ITTMActiveState.castLE` fixes `ITTMActiveState.limit`. -/
@[simp, grind =] lemma castLE_limit (h : m ≤ n) :
    (.limit : ITTMActiveState m).castLE h = .limit := rfl

/-- `ITTMActiveState.castLE` maps `ITTMActiveState.work i` to
`ITTMActiveState.work (Fin.castLE h i)`. -/
@[simp, grind =] lemma castLE_work (h : m ≤ n) (i : Fin m) :
    (ITTMActiveState.work i).castLE h = .work (Fin.castLE h i) := rfl

/-- Reflexivity of `ITTMActiveState.castLE`: padding along $n \le n$ is the identity on
`ITTMActiveState n`. -/
@[simp, grind =] lemma castLE_rfl (h : n ≤ n) (q : ITTMActiveState n) : q.castLE h = q := by
  cases q <;> simp

/-- Functorial composition of `ITTMActiveState.castLE` along $m \le n \le p$. -/
@[simp, grind =] lemma castLE_castLE (hmn : m ≤ n) (hnp : n ≤ p) (q : ITTMActiveState m) :
    (q.castLE hmn).castLE hnp = q.castLE (hmn.trans hnp) := by cases q <;> simp

/-- Active-state padding `ITTMActiveState.castLE` is injective for every $m \le n$. -/
theorem castLE_injective (h : m ≤ n) : Function.Injective (castLE h) := by
  intro q₁ q₂ hq
  cases q₁ <;> cases q₂ <;>
    simp only [castLE_limit, castLE_work, reduceCtorEq, work.injEq, Fin.castLE_inj] at hq ⊢
  exact hq

/-- Two active states in `ITTMActiveState m` have equal images under `ITTMActiveState.castLE` iff
they are equal. -/
@[simp, grind =] lemma castLE_inj (h : m ≤ n) {q₁ q₂ : ITTMActiveState m} :
    q₁.castLE h = q₂.castLE h ↔ q₁ = q₂ := (castLE_injective h).eq_iff

/-- Active-state inclusion `ITTMActiveState.toState` commutes with `ITTMActiveState.castLE` and
`ITTMState.castLE` for $m \le n$. -/
@[simp, grind =] lemma toState_castLE (h : m ≤ n) (q : ITTMActiveState m) :
    (q.castLE h).toState = q.toState.castLE h := by
  cases q with
  | limit => simp only [castLE_limit, toState_limit, ITTMState.castLE_limit]
  | work i => simp only [castLE_work, toState_work, ITTMState.castLE_work]

end ITTMActiveState

end ActiveStatePadding

section OneTapeStatePadding

namespace ITTM1

variable {m n p : ℕ}

/-- State-padding embedding of an $m$-work-state $1$-tape ITTM $M$ (`ITTM1 m`) into `ITTM1 n` for
$m \le n$, lifting `M.initState` and reachable transitions via `ITTMState.castLE` and mapping
unreachable working indices $i \ge m$ to `(.halt, false, .stay)`. -/
def castLE (h : m ≤ n) (M : ITTM1 m) : ITTM1 n where
  initState := M.initState.castLE h
  trans q b :=
    match q with
    | .limit => ((M.trans .limit b).1.castLE h, (M.trans .limit b).2.1, (M.trans .limit b).2.2)
    | .work i =>
      if hi : i.val < m then
        let res := M.trans (.work ⟨i.val, hi⟩) b
        (res.1.castLE h, res.2.1, res.2.2)
      else (.halt, false, .stay)

/-- Definitional equality for `ITTM1.castLE`. -/
lemma castLE_def (h : m ≤ n) (M : ITTM1 m) :
    M.castLE h =
      { initState := M.initState.castLE h
        trans := fun q b ↦
          match q with
          | .limit =>
            ((M.trans .limit b).1.castLE h, (M.trans .limit b).2.1, (M.trans .limit b).2.2)
          | .work i =>
            if hi : i.val < m then
              let res := M.trans (.work ⟨i.val, hi⟩) b
              (res.1.castLE h, res.2.1, res.2.2)
            else (.halt, false, .stay) } := rfl

/-- The initial state of `M.castLE h` is `M.initState.castLE h`. -/
@[simp, grind =] lemma castLE_initState (h : m ≤ n) (M : ITTM1 m) :
    (M.castLE h).initState = M.initState.castLE h := rfl

/-- On `ITTMActiveState.limit`, `M.castLE h` executes `M.trans .limit b` with the next state
lifted by `ITTMState.castLE h`. -/
@[simp, grind =] lemma castLE_trans_limit (h : m ≤ n) (M : ITTM1 m) (b : Bool) :
    (M.castLE h).trans .limit b =
      ((M.trans .limit b).1.castLE h, (M.trans .limit b).2.1, (M.trans .limit b).2.2) := rfl

/-- On working state `i : Fin n`, `M.castLE h` lifts `M.trans` when $i < m$ and defaults to
`(.halt, false, .stay)` when $i \ge m$. -/
@[simp, grind =] lemma castLE_trans_work (h : m ≤ n) (M : ITTM1 m) (i : Fin n) (b : Bool) :
    (M.castLE h).trans (.work i) b =
      if hi : i.val < m then
        let res := M.trans (.work ⟨i.val, hi⟩) b
        (res.1.castLE h, res.2.1, res.2.2)
      else (.halt, false, .stay) := rfl

/-- Reflexivity of `ITTM1.castLE`: padding along $n \le n$ is the identity on `ITTM1 n`. -/
@[simp, grind =] lemma castLE_rfl (h : n ≤ n) (M : ITTM1 n) : M.castLE h = M := by
  refine ITTM1.ext (ITTMState.castLE_rfl h M.initState) (funext fun q ↦ funext fun b ↦ ?_)
  cases q with | limit => simp | work i => simp [i.isLt]

/-- Functorial composition of `ITTM1.castLE` along $m \le n \le p$. -/
@[simp, grind =] lemma castLE_castLE (hmn : m ≤ n) (hnp : n ≤ p) (M : ITTM1 m) :
    (M.castLE hmn).castLE hnp = M.castLE (hmn.trans hnp) := by
  refine ITTM1.ext (by simp) (funext fun q ↦ funext fun b ↦ ?_)
  cases q with
  | limit => simp
  | work i =>
    simp only [castLE_trans_work]
    by_cases him : i.val < m
    · simp [him, lt_of_lt_of_le him hmn]
    · by_cases hin : i.val < n <;> simp [him, hin]

/-- Machine state padding `ITTM1.castLE` is injective for every $m \le n$. -/
theorem castLE_injective (h : m ≤ n) : Function.Injective (@castLE m n h) := by
  intro M₁ M₂ hM
  refine ITTM1.ext (ITTMState.castLE_injective h (congrArg initState hM))
    (funext fun q ↦ funext fun b ↦ ?_)
  have ht := congrFun₂ (congrArg trans hM) (q.castLE h) b
  cases q with
  | limit =>
    simp only [ITTMActiveState.castLE_limit, castLE_trans_limit] at ht
    exact prod_castLE_ext h ht
  | work i =>
    simp only [ITTMActiveState.castLE_work, castLE_trans_work, Fin.val_castLE, i.isLt,
      ↓reduceDIte] at ht
    exact prod_castLE_ext h ht

/-- Two $1$-tape ITTMs in `ITTM1 m` have equal state-padded images in `ITTM1 n` iff they are
equal. -/
@[simp, grind =] lemma castLE_inj (h : m ≤ n) {M₁ M₂ : ITTM1 m} :
    M₁.castLE h = M₂.castLE h ↔ M₁ = M₂ := (castLE_injective h).eq_iff

/-- Single-step commutation between `ITTM1.step` and `ITTM1.castLE` along `ITTMState.castLE`. -/
@[simp, grind =] theorem step_castLE (h : m ≤ n) (M : ITTM1 m) (c : OneTapeTMConfig (ITTMState m)) :
    (M.castLE h).step ⟨c.state.castLE h, c.head, c.tape⟩ =
      ⟨(M.step c).state.castLE h, (M.step c).head, (M.step c).tape⟩ := by
  rcases c with ⟨_ | _ | i, head, tape⟩
  · simp only [ITTMState.castLE_halt, step_halt]
  · simp only [ITTMState.castLE_limit, step_limit, castLE_trans_limit]
  · simp only [ITTMState.castLE_work, step_work, castLE_trans_work, Fin.val_castLE, i.isLt,
      ↓reduceDIte]

/-- Transfinite trajectory invariance for `ITTM1.castLE`: at every ordinal stage $\alpha$, the
head position and tape of `M.castLE h` on `input` coincide with those of $M$, while the control
state is mapped by `ITTMState.castLE h`. -/
@[simp, grind =]
theorem evalConfig_castLE (h : m ≤ n) (M : ITTM1 m) (input : ℕ → Bool) (α : Ordinal.{0}) :
    (M.castLE h).evalConfig input α =
      ⟨(M.evalConfig input α).state.castLE h,
        (M.evalConfig input α).head, (M.evalConfig input α).tape⟩ := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    ext <;> simp only [evalConfig_zero, initConfig_state, initConfig_head, initConfig_tape,
      castLE_initState]
  | add_one α ih => rw [evalConfig_add_one, ih, evalConfig_add_one, step_castLE]
  | limit lam hlam ih =>
    rw [(M.castLE h).evalConfig_of_isSuccLimit input hlam, M.evalConfig_of_isSuccLimit input hlam]
    ext i
    · rw [OneTapeTMConfig.limSupConfig_state, OneTapeTMConfig.limSupConfig_state,
        ITTMState.castLE_limit]
    · rw [OneTapeTMConfig.limSupConfig_head, OneTapeTMConfig.limSupConfig_head]
    · dsimp only
      rw [OneTapeTMConfig.limSupConfig_tape_apply, OneTapeTMConfig.limSupConfig_tape_apply]
      congr 1; ext β; rw [ih β.val β.property]

/-- `M.castLE h` first halts on `input` at ordinal stage $\alpha$ if and only if $M$ does. -/
@[grind =]
theorem firstHaltsAt_castLE_iff (h : m ≤ n) (M : ITTM1 m) (input : ℕ → Bool) (α : Ordinal.{0}) :
    (M.castLE h).FirstHaltsAt input α ↔ M.FirstHaltsAt input α := by
  simp only [firstHaltsAt_iff, evalConfig_castLE, ne_eq, ITTMState.castLE_eq_halt_iff]

/-- `M.castLE h` halts on `input` if and only if $M$ does. -/
@[grind =]
theorem halts_castLE_iff (h : m ≤ n) (M : ITTM1 m) (input : ℕ → Bool) :
    (M.castLE h).Halts input ↔ M.Halts input := by
  simp only [halts_iff, evalConfig_castLE, ITTMState.castLE_eq_halt_iff]

end ITTM1

end OneTapeStatePadding

section ThreeTapeStatePadding

namespace ITTM3

variable {m n p : ℕ}

/-- State-padding embedding of an $m$-work-state $3$-tape ITTM $M$ (`ITTM3 m`) into `ITTM3 n` for
$m \le n$, lifting `M.initState` and reachable transitions via `ITTMState.castLE` and mapping
unreachable working indices $i \ge m$ to `(.halt, (false, false, false), .stay)`. -/
def castLE (h : m ≤ n) (M : ITTM3 m) : ITTM3 n where
  initState := M.initState.castLE h
  trans q b₁ b₂ b₃ :=
    match q with
    | .limit =>
      let res := M.trans .limit b₁ b₂ b₃
      (res.1.castLE h, res.2.1, res.2.2)
    | .work i =>
      if hi : i.val < m then
        let res := M.trans (.work ⟨i.val, hi⟩) b₁ b₂ b₃
        (res.1.castLE h, res.2.1, res.2.2)
      else (.halt, (false, false, false), .stay)

/-- Definitional equality for `ITTM3.castLE`. -/
lemma castLE_def (h : m ≤ n) (M : ITTM3 m) :
    M.castLE h =
      { initState := M.initState.castLE h
        trans := fun q b₁ b₂ b₃ ↦
          match q with
          | .limit =>
            let res := M.trans .limit b₁ b₂ b₃
            (res.1.castLE h, res.2.1, res.2.2)
          | .work i =>
            if hi : i.val < m then
              let res := M.trans (.work ⟨i.val, hi⟩) b₁ b₂ b₃
              (res.1.castLE h, res.2.1, res.2.2)
            else (.halt, (false, false, false), .stay) } := rfl

/-- The initial state of `M.castLE h` is `M.initState.castLE h`. -/
@[simp, grind =] lemma castLE_initState (h : m ≤ n) (M : ITTM3 m) :
    (M.castLE h).initState = M.initState.castLE h := rfl

/-- On `ITTMActiveState.limit`, `M.castLE h` executes `M.trans .limit b₁ b₂ b₃` with the next
state lifted by `ITTMState.castLE h`. -/
@[simp, grind =] lemma castLE_trans_limit (h : m ≤ n) (M : ITTM3 m) (b₁ b₂ b₃ : Bool) :
    (M.castLE h).trans .limit b₁ b₂ b₃ =
      ((M.trans .limit b₁ b₂ b₃).1.castLE h, (M.trans .limit b₁ b₂ b₃).2.1,
        (M.trans .limit b₁ b₂ b₃).2.2) := rfl

/-- On working state `i : Fin n`, `M.castLE h` lifts `M.trans` when $i < m$ and defaults to
`(.halt, (false, false, false), .stay)` when $i \ge m$. -/
@[simp, grind =] lemma castLE_trans_work (h : m ≤ n) (M : ITTM3 m) (i : Fin n) (b₁ b₂ b₃ : Bool) :
    (M.castLE h).trans (.work i) b₁ b₂ b₃ =
      if hi : i.val < m then
        let res := M.trans (.work ⟨i.val, hi⟩) b₁ b₂ b₃
        (res.1.castLE h, res.2.1, res.2.2)
      else (.halt, (false, false, false), .stay) := rfl

/-- Reflexivity of `ITTM3.castLE`: padding along $n \le n$ is the identity on `ITTM3 n`. -/
@[simp, grind =] lemma castLE_rfl (h : n ≤ n) (M : ITTM3 n) : M.castLE h = M := by
  refine ITTM3.ext (ITTMState.castLE_rfl h M.initState)
    (funext fun q ↦ funext fun b₁ ↦ funext fun b₂ ↦ funext fun b₃ ↦ ?_)
  cases q with | limit => simp | work i => simp [i.isLt]

/-- Functorial composition of `ITTM3.castLE` along $m \le n \le p$. -/
@[simp, grind =] lemma castLE_castLE (hmn : m ≤ n) (hnp : n ≤ p) (M : ITTM3 m) :
    (M.castLE hmn).castLE hnp = M.castLE (hmn.trans hnp) := by
  refine ITTM3.ext (by simp)
    (funext fun q ↦ funext fun b₁ ↦ funext fun b₂ ↦ funext fun b₃ ↦ ?_)
  cases q with
  | limit => simp
  | work i =>
    simp only [castLE_trans_work]
    by_cases him : i.val < m
    · simp [him, lt_of_lt_of_le him hmn]
    · by_cases hin : i.val < n <;> simp [him, hin]

/-- Machine state padding `ITTM3.castLE` is injective for every $m \le n$. -/
theorem castLE_injective (h : m ≤ n) : Function.Injective (@castLE m n h) := by
  intro M₁ M₂ hM
  refine ITTM3.ext (ITTMState.castLE_injective h (congrArg initState hM))
    (funext fun q ↦ funext fun b₁ ↦ funext fun b₂ ↦ funext fun b₃ ↦ ?_)
  have ht := congrFun (congrFun (congrFun (congrFun (congrArg trans hM) (q.castLE h)) b₁) b₂) b₃
  cases q with
  | limit =>
    simp only [ITTMActiveState.castLE_limit, castLE_trans_limit] at ht
    exact prod_castLE_ext h ht
  | work i =>
    simp only [ITTMActiveState.castLE_work, castLE_trans_work, Fin.val_castLE, i.isLt,
      ↓reduceDIte] at ht
    exact prod_castLE_ext h ht

/-- Two $3$-tape ITTMs in `ITTM3 m` have equal state-padded images in `ITTM3 n` iff they are
equal. -/
@[simp, grind =] lemma castLE_inj (h : m ≤ n) {M₁ M₂ : ITTM3 m} :
    M₁.castLE h = M₂.castLE h ↔ M₁ = M₂ := (castLE_injective h).eq_iff

/-- Single-step commutation between `ITTM3.step` and `ITTM3.castLE` along `ITTMState.castLE`. -/
@[simp, grind =] theorem step_castLE (h : m ≤ n) (M : ITTM3 m) (c : ITTM3Config (ITTMState m)) :
    (M.castLE h).step ⟨c.state.castLE h, c.head, c.inputTape, c.scratchTape, c.outputTape⟩ =
      ⟨(M.step c).state.castLE h, (M.step c).head, (M.step c).inputTape, (M.step c).scratchTape,
        (M.step c).outputTape⟩ := by
  rcases c with ⟨_ | _ | i, head, inT, scrT, outT⟩
  · simp only [ITTMState.castLE_halt, step_halt]
  · simp only [ITTMState.castLE_limit, step_limit, castLE_trans_limit]
  · simp only [ITTMState.castLE_work, step_work, castLE_trans_work, Fin.val_castLE, i.isLt,
      ↓reduceDIte]

/-- Transfinite trajectory invariance for `ITTM3.castLE` from arbitrary initial input, scratch, and
output tapes: at every ordinal stage $\alpha$, the shared head and all three tapes coincide with
those of $M$, while the control state is mapped by `ITTMState.castLE h`. -/
@[simp, grind =]
theorem evalConfigTapes_castLE (h : m ≤ n) (M : ITTM3 m) (inT scrT outT : ℕ → Bool)
    (α : Ordinal.{0}) :
    (M.castLE h).evalConfigTapes inT scrT outT α =
      ⟨(M.evalConfigTapes inT scrT outT α).state.castLE h,
        (M.evalConfigTapes inT scrT outT α).head, (M.evalConfigTapes inT scrT outT α).inputTape,
        (M.evalConfigTapes inT scrT outT α).scratchTape,
        (M.evalConfigTapes inT scrT outT α).outputTape⟩ := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    ext <;> simp only [evalConfigTapes_zero, initConfigTapes_state, initConfigTapes_head,
      initConfigTapes_inputTape, initConfigTapes_scratchTape, initConfigTapes_outputTape,
      castLE_initState]
  | add_one α ih => rw [evalConfigTapes_add_one, ih, evalConfigTapes_add_one, step_castLE]
  | limit lam hlam ih =>
    rw [(M.castLE h).evalConfigTapes_of_isSuccLimit inT scrT outT hlam,
      M.evalConfigTapes_of_isSuccLimit inT scrT outT hlam]
    ext i
    · rw [ITTM3Config.limSupConfig_state, ITTM3Config.limSupConfig_state, ITTMState.castLE_limit]
    · rw [ITTM3Config.limSupConfig_head, ITTM3Config.limSupConfig_head]
    · dsimp only
      rw [ITTM3Config.limSupConfig_inputTape_apply, ITTM3Config.limSupConfig_inputTape_apply]
      congr 1; ext β; rw [ih β.val β.property]
    · dsimp only
      rw [ITTM3Config.limSupConfig_scratchTape_apply, ITTM3Config.limSupConfig_scratchTape_apply]
      congr 1; ext β; rw [ih β.val β.property]
    · dsimp only
      rw [ITTM3Config.limSupConfig_outputTape_apply, ITTM3Config.limSupConfig_outputTape_apply]
      congr 1; ext β; rw [ih β.val β.property]

/-- Standard transfinite trajectory invariance for `ITTM3.castLE` on `input`: at every ordinal
stage $\alpha$, the shared head and all three tapes coincide with those of $M$, while the control
state is mapped by `ITTMState.castLE h`. -/
@[simp, grind =]
theorem evalConfig_castLE (h : m ≤ n) (M : ITTM3 m) (input : ℕ → Bool) (α : Ordinal.{0}) :
    (M.castLE h).evalConfig input α =
      ⟨(M.evalConfig input α).state.castLE h, (M.evalConfig input α).head,
        (M.evalConfig input α).inputTape, (M.evalConfig input α).scratchTape,
        (M.evalConfig input α).outputTape⟩ := by
  rw [evalConfig_def, evalConfig_def, evalConfigTapes_castLE]

/-- `M.castLE h` first halts on `input` at ordinal stage $\alpha$ if and only if $M$ does. -/
@[grind =]
theorem firstHaltsAt_castLE_iff (h : m ≤ n) (M : ITTM3 m) (input : ℕ → Bool) (α : Ordinal.{0}) :
    (M.castLE h).FirstHaltsAt input α ↔ M.FirstHaltsAt input α := by
  simp only [firstHaltsAt_iff, evalConfig_castLE, ne_eq, ITTMState.castLE_eq_halt_iff]

/-- `M.castLE h` halts on `input` if and only if $M$ does. -/
@[grind =]
theorem halts_castLE_iff (h : m ≤ n) (M : ITTM3 m) (input : ℕ → Bool) :
    (M.castLE h).Halts input ↔ M.Halts input := by
  simp only [halts_iff, evalConfig_castLE, ITTMState.castLE_eq_halt_iff]

/-- State padding `ITTM3.castLE` preserves the partial function `ITTM3.evalPartFun` computed by
$M$. -/
@[simp, grind =] theorem evalPartFun_castLE (h : m ≤ n) (M : ITTM3 m) :
    (M.castLE h).evalPartFun = M.evalPartFun := by
  ext input out
  simp only [mem_evalPartFun_iff, firstHaltsAt_castLE_iff, evalConfig_castLE]

end ITTM3

end ThreeTapeStatePadding

section StateBoundedComputability

/-- By state padding (`ITTM3.castLE`), a partial function
$f : (\mathbb{N} \to \mathrm{Bool}) \rightharpoonup (\mathbb{N} \to \mathrm{Bool})$ is computable
by a $3$-tape ITTM with at most $n$ working states if and only if it is computable by a machine in
`ITTM3 n` with $n$ working states. -/
@[simp, grind =]
theorem isITTMComputableWithAtMostStates_iff (n : ℕ) (f : (ℕ → Bool) →. (ℕ → Bool)) :
    IsITTMComputableWithAtMostStates n f ↔ ∃ M : ITTM3 n, M.evalPartFun = f := by
  rw [isITTMComputableWithAtMostStates_iff_exists_le]
  refine ⟨?_, fun ⟨M, hM⟩ ↦ ⟨n, le_rfl, M, hM⟩⟩
  rintro ⟨m, hmn, M, rfl⟩
  exact ⟨M.castLE hmn, M.evalPartFun_castLE hmn⟩

end StateBoundedComputability

section LimitLoopAndCantorDiagonalization

/-- Non-halting $0$-work-state $3$-tape ITTM starting in `ITTMState.limit` and transitioning from
every active state back to `ITTMState.limit` while writing `(false, false, false)` and keeping the
head stationary. -/
def loopITTM3 : ITTM3 0 :=
  ⟨.limit, fun _ _ _ _ ↦ (.limit, (false, false, false), .stay)⟩

/-- Definitional equality for `loopITTM3`. -/
lemma loopITTM3_def :
    loopITTM3 = ⟨.limit, fun _ _ _ _ ↦ (.limit, (false, false, false), .stay)⟩ := rfl

/-- The initial state of `loopITTM3` is `ITTMState.limit`. -/
@[simp, grind =] lemma loopITTM3_initState : loopITTM3.initState = .limit := rfl

/-- Every transition of `loopITTM3` returns `(.limit, (false, false, false), .stay)`. -/
@[simp, grind =] lemma loopITTM3_trans (q : ITTMActiveState 0) (b₁ b₂ b₃ : Bool) :
    loopITTM3.trans q b₁ b₂ b₃ = (.limit, (false, false, false), .stay) := rfl

/-- From any initial $3$-tape triple, `loopITTM3` has control state `ITTMState.limit` at every
ordinal stage $\alpha$. -/
@[simp, grind =]
theorem loopITTM3_evalConfigTapes_state_eq_limit (inT scrT outT : ℕ → Bool) (α : Ordinal.{0}) :
    (loopITTM3.evalConfigTapes inT scrT outT α).state = .limit := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [ITTM3.evalConfigTapes_zero, ITTM3.initConfigTapes_state, loopITTM3_initState]
  | add_one α ih =>
    rw [ITTM3.evalConfigTapes_add_one]
    rcases hc : loopITTM3.evalConfigTapes inT scrT outT α with ⟨q, h, inT', scrT', outT'⟩
    rw [hc] at ih; dsimp only at ih; subst ih
    rw [ITTM3.step_limit, loopITTM3_trans]
  | limit lam hlam _ => exact loopITTM3.evalConfigTapes_state_of_isSuccLimit inT scrT outT hlam

/-- On every input tape `input` and at every ordinal stage $\alpha$, the control state of
`loopITTM3` is `ITTMState.limit`. -/
@[simp, grind =]
theorem loopITTM3_evalConfig_state_eq_limit (input : ℕ → Bool) (α : Ordinal.{0}) :
    (loopITTM3.evalConfig input α).state = .limit := by
  rw [ITTM3.evalConfig_def, loopITTM3_evalConfigTapes_state_eq_limit]

/-- On every input tape `input` and at every ordinal stage $\alpha$, the control state of
`loopITTM3` is distinct from `ITTMState.halt`. -/
theorem loopITTM3_evalConfig_state_ne_halt (input : ℕ → Bool) (α : Ordinal.{0}) :
    (loopITTM3.evalConfig input α).state ≠ .halt := by
  rw [loopITTM3_evalConfig_state_eq_limit]; nofun

/-- The $0$-work-state limit-looping machine `loopITTM3` never halts on any input tape. -/
theorem not_halts_loopITTM3 (input : ℕ → Bool) : ¬ loopITTM3.Halts input := by
  rw [ITTM3.halts_iff]
  exact fun ⟨α, hα⟩ ↦ loopITTM3_evalConfig_state_ne_halt input α hα

/-- Since `loopITTM3` never halts, its computed partial function evaluates to `Part.none` on every
input tape. -/
@[simp, grind =]
theorem loopITTM3_evalPartFun (input : ℕ → Bool) : loopITTM3.evalPartFun input = Part.none := by
  rw [Part.eq_none_iff]
  intro out hout
  rw [ITTM3.mem_evalPartFun_iff] at hout
  rcases hout with ⟨α, hα, _⟩
  rw [ITTM3.firstHaltsAt_iff] at hα
  exact loopITTM3_evalConfig_state_ne_halt input α hα.1

/-- Cantor diagonalization over the countable disjoint union $\bigsqcup_{n \in \mathbb{N}}
\mathrm{ITTM3}\, n$: there exists a partial function
$f : (\mathbb{N} \to \mathrm{Bool}) \rightharpoonup (\mathbb{N} \to \mathrm{Bool})$ outside
`IsITTMComputable` ($IT\text{-}\mathcal{C}$). -/
theorem exists_not_isITTMComputable :
    ∃ f : (ℕ → Bool) →. (ℕ → Bool), ¬ IsITTMComputable f := by
  have : ∀ n : ℕ, Finite (ITTM3 n) := fun n ↦ Finite.of_fintype (ITTM3 n)
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ n : ℕ, ITTM3 n)
  let G : (Σ n : ℕ, ITTM3 n) → Set ℕ :=
    fun p ↦ {k : ℕ | ∃ T ∈ p.2.evalPartFun (unaryTape 0), T k = true}
  have hns : ¬ Function.Surjective (G ∘ e) := Function.cantor_surjective (G ∘ e)
  rw [Function.Surjective] at hns; push Not at hns
  obtain ⟨S, hS⟩ := hns
  classical
  refine ⟨PFun.lift (fun _ k ↦ decide (k ∈ S)), ?_⟩
  rw [isITTMComputable_iff]
  rintro ⟨n, M, hM⟩
  obtain ⟨m, hm⟩ := he ⟨n, M⟩
  apply hS m
  have hGM : G (e m) = G ⟨n, M⟩ := congrArg G hm
  dsimp only [Function.comp]
  rw [hGM]; ext k; dsimp only [G]
  rw [hM, PFun.coe_val]; simp

/-- For every state budget $n \in \mathbb{N}$, there exists a partial function
$f : (\mathbb{N} \to \mathrm{Bool}) \rightharpoonup (\mathbb{N} \to \mathrm{Bool})$ not computable
by any $3$-tape ITTM with at most $n$ working states. -/
theorem exists_not_isITTMComputableWithAtMostStates (n : ℕ) :
    ∃ f : (ℕ → Bool) →. (ℕ → Bool), ¬ IsITTMComputableWithAtMostStates n f := by
  obtain ⟨f, hf⟩ := exists_not_isITTMComputable
  exact ⟨f, fun h ↦ hf h.isITTMComputable⟩

/-- Cantor diagonalization over the countable disjoint union $\bigsqcup_{C \in \mathbb{N}}
\mathrm{ITTM1}\, C$: there exists a total unary function $F : \mathbb{N} \to \mathbb{N}$ outside
`IsOneTapeITTMComputableUnary`. -/
theorem exists_not_isOneTapeITTMComputableUnary :
    ∃ F : ℕ → ℕ, ¬ IsOneTapeITTMComputableUnary F := by
  have : ∀ C : ℕ, Finite (ITTM1 C) := fun C ↦ Finite.of_fintype (ITTM1 C)
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ C : ℕ, ITTM1 C)
  let H : (Σ C : ℕ, ITTM1 C) → Set ℕ :=
    fun p ↦ {k : ℕ | ∃ α : Ordinal.{0},
      p.2.FirstHaltsAt (unaryTape k) α ∧
      (p.2.evalConfig (unaryTape k) α).tape = unaryTape 1}
  have hns : ¬ Function.Surjective (H ∘ e) := Function.cantor_surjective (H ∘ e)
  rw [Function.Surjective] at hns; push Not at hns
  obtain ⟨S, hS⟩ := hns
  classical
  refine ⟨fun k ↦ if k ∈ S then 1 else 0, ?_⟩
  rw [isOneTapeITTMComputableUnary_iff]
  rintro ⟨C, M, hclean⟩
  rw [ITTM1.computesUnaryCleanly_iff] at hclean
  rcases hclean with ⟨_, _, hM⟩
  obtain ⟨m, hm⟩ := he ⟨C, M⟩
  apply hS m
  have hHM : H (e m) = H ⟨C, M⟩ := congrArg H hm
  dsimp only [Function.comp]
  rw [hHM]; ext k
  obtain ⟨α, hα, htape, _⟩ := hM k
  dsimp only [H]; rw [Set.mem_ofPred_eq]
  refine ⟨?_, fun hkS ↦ ⟨α, hα, by simpa [hkS] using htape⟩⟩
  rintro ⟨α', hα', htape'⟩
  have hα_eq : α' = α := hα'.unique hα
  rw [hα_eq, htape] at htape'
  have h1 := unaryTape_injective htape'
  by_contra hkS
  simp [hkS] at h1

end LimitLoopAndCantorDiagonalization

end
