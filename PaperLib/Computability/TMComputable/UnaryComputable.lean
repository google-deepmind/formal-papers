module

public import PaperLib.Computability.TMComputable.FinitaryTM
public import PaperLib.Computability.TMComputable.UnaryTape

/-!
# Unary Turing-Machine Computability and Blank-Tape Input Simulation

This module formalizes unary computability of total numerical functions $f : \mathbb{N} \to
\mathbb{N}$ by classical finitary 1-tape Turing machines `FinitaryTM n`, constructs explicit
machines for elementary arithmetic functions, and proves the quantitative blank-tape input
simulation lemma:

- Unary computation by a fixed $n$-work-state machine (`FinitaryTM.ComputesUnary`), output-tape
  characterization (`FinitaryTM.computesUnary_iff_halts_and_outputTape`), determinism
  (`FinitaryTM.ComputesUnary.eq`), congruence (`FinitaryTM.ComputesUnary.congr`), state-padding
  invariance (`FinitaryTM.computesUnary_castLE_iff`, `FinitaryTM.ComputesUnary.castLE`), and the
  existential computability predicate (`IsUnaryTMComputable`).
- Explicit finitary machines computing the identity (`finitaryHaltTM_computesUnary_id`,
  `isUnaryTMComputable_id`), additive translations $x \mapsto x + c$ and successor
  (`finitaryAddConstTM`, `finitaryAddConstTM_computesUnary`, `isUnaryTMComputable_add_const`,
  `finitarySuccTM`, `finitarySuccTM_computesUnary`, `isUnaryTMComputable_succ`), and constant
  functions $x \mapsto c$ (`finitaryConstTM`, `finitaryConstTM_computesUnary`,
  `isUnaryTMComputable_const`), together with the non-computability of `finitaryLoopTM`
  (`not_computesUnary_finitaryLoopTM`).
- Blank-tape simulation via unary input prepending (`prependUnaryInputTM`), showing that for any
  $M \in \mathrm{FinitaryTM}\, m$ and $x \in \mathbb{N}$, the $(2x + m)$-work-state machine
  `prependUnaryInputTM M x` does not halt before step $2x$ on $\widehat{0}$
  (`prependUnaryInputTM_not_haltsInSteps_of_lt`), matches the shifted trajectory of $M$ on
  $\widehat{x}$ from step $2x$ onward (`prependUnaryInputTM_evalSteps_two_mul_add`), preserves
  halting (`prependUnaryInputTM_haltsInSteps_two_mul_add_iff`, `prependUnaryInputTM_halts_iff`),
  and satisfies $\tau(P_x(M), \widehat{0}) = 2x + \tau(M, \widehat{x})$ and
  $\mathrm{out}(P_x(M), \widehat{0}) = \mathrm{out}(M, \widehat{x})$ whenever $M$ halts on
  $\widehat{x}$ (`prependUnaryInputTM_evalTime_of_halts`,
  `prependUnaryInputTM_outputTape_of_halts`).

## Main declarations

- `FinitaryTM.ComputesUnary`, `IsUnaryTMComputable`: unary Turing-machine computation by a fixed
  machine $M \in \mathrm{FinitaryTM}\, n$ and unary computability over all state counts.
- `FinitaryTM.computesUnary_iff_halts_and_outputTape`, `FinitaryTM.ComputesUnary.eq`,
  `FinitaryTM.computesUnary_castLE_iff`: halting/output characterization, determinism, and
  state-padding invariance.
- `finitaryAddConstTM`, `finitarySuccTM`, `finitaryConstTM`: explicit machines computing
  $x \mapsto x + c$, `Nat.succ`, and $x \mapsto c$ in unary.
- `prependUnaryInputTM`, `prependUnaryInputTM_evalSteps_two_mul_add`,
  `prependUnaryInputTM_evalTime_of_halts`, `prependUnaryInputTM_outputTape_of_halts`: $(2x + m)$
  blank-tape input-prepending simulation of $M$ on $\widehat{x}$.
-/

@[expose] public section

namespace FinitaryTM

section ComputesUnary

variable {m n : ℕ}

/-- Predicate asserting that an $n$-work-state finitary Turing machine $M$ computes a total
function $f : \mathbb{N} \to \mathbb{N}$ in unary: for every input $x \in \mathbb{N}$, there
exists a step count $k \in \mathbb{N}$ at which $M$ is in `FinitaryTMState.halt` on $\widehat{x}$
with tape $\widehat{f(x)}$. -/
def ComputesUnary (M : FinitaryTM n) (f : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, ∃ k : ℕ,
    M.HaltsInSteps (unaryTape x) k ∧ (M.evalSteps k (unaryTape x)).tape = unaryTape (f x)

/-- Definitional equality for `FinitaryTM.ComputesUnary`. -/
lemma computesUnary_def (M : FinitaryTM n) (f : ℕ → ℕ) :
    M.ComputesUnary f =
      (∀ x : ℕ, ∃ k : ℕ,
        M.HaltsInSteps (unaryTape x) k ∧
          (M.evalSteps k (unaryTape x)).tape = unaryTape (f x)) :=
  rfl

/-- Unfolding equivalence characterizing `FinitaryTM.ComputesUnary`. -/
@[simp, grind =]
lemma computesUnary_iff {M : FinitaryTM n} {f : ℕ → ℕ} :
    M.ComputesUnary f ↔
      ∀ x : ℕ, ∃ k : ℕ,
        M.HaltsInSteps (unaryTape x) k ∧
          (M.evalSteps k (unaryTape x)).tape = unaryTape (f x) :=
  Iff.rfl

/-- If $M$ computes $f$ in unary, then $M$ halts on $\widehat{x}$ for every $x \in \mathbb{N}$. -/
theorem ComputesUnary.halts {M : FinitaryTM n} {f : ℕ → ℕ} (h : M.ComputesUnary f) (x : ℕ) :
    M.Halts (unaryTape x) := by
  rcases h x with ⟨k, hk, -⟩
  exact ⟨k, hk⟩

/-- If $M$ computes $f$ in unary, then `M.outputTape (unaryTape x)` equals $\widehat{f(x)}$ for
every $x \in \mathbb{N}$. -/
theorem ComputesUnary.outputTape_eq {M : FinitaryTM n} {f : ℕ → ℕ} (h : M.ComputesUnary f)
    (x : ℕ) :
    M.outputTape (unaryTape x) = unaryTape (f x) := by
  rcases h x with ⟨k, hk, htape⟩
  rw [M.outputTape_eq_of_haltsInSteps hk, htape]

/-- A machine $M$ computes $f$ in unary if and only if for every $x \in \mathbb{N}$, $M$ halts on
$\widehat{x}$ and `M.outputTape (unaryTape x) = unaryTape (f x)`. -/
theorem computesUnary_iff_halts_and_outputTape {M : FinitaryTM n} {f : ℕ → ℕ} :
    M.ComputesUnary f ↔
      ∀ x : ℕ, M.Halts (unaryTape x) ∧ M.outputTape (unaryTape x) = unaryTape (f x) := by
  refine ⟨fun h x ↦ ⟨h.halts x, h.outputTape_eq x⟩, fun h x ↦ ?_⟩
  rcases h x with ⟨hhalt, hout⟩
  refine ⟨M.evalTime (unaryTape x), M.haltsInSteps_evalTime hhalt, ?_⟩
  rw [← M.outputTape_def, hout]

/-- Determinism of unary computation: if a single machine $M$ computes both $f$ and $g$ in unary,
then $f = g$. -/
theorem ComputesUnary.eq {M : FinitaryTM n} {f g : ℕ → ℕ}
    (hf : M.ComputesUnary f) (hg : M.ComputesUnary g) :
    f = g := by
  funext x
  apply unaryTape_injective
  rw [← hf.outputTape_eq x, hg.outputTape_eq x]

/-- Pointwise congruence for `FinitaryTM.ComputesUnary`: if $M$ computes $f$ in unary and
$f(x) = g(x)$ for all $x \in \mathbb{N}$, then $M$ computes $g$ in unary. -/
theorem ComputesUnary.congr {M : FinitaryTM n} {f g : ℕ → ℕ}
    (hf : M.ComputesUnary f) (hfg : ∀ x, f x = g x) :
    M.ComputesUnary g := by
  intro x
  rcases hf x with ⟨k, hk, htape⟩
  exact ⟨k, hk, by rw [htape, hfg x]⟩

/-- State padding along $m \le n$ preserves unary computation of $f : \mathbb{N} \to \mathbb{N}$. -/
@[grind =]
theorem computesUnary_castLE_iff (h : m ≤ n) (M : FinitaryTM m) (f : ℕ → ℕ) :
    (M.castLE h).ComputesUnary f ↔ M.ComputesUnary f := by
  simp only [computesUnary_iff, haltsInSteps_castLE_iff, evalSteps_castLE]

/-- If $M \in \mathrm{FinitaryTM}\, m$ computes $f$ in unary and $m \le n$, then the state-padded
machine `M.castLE h` in `FinitaryTM n` also computes $f$ in unary. -/
theorem ComputesUnary.castLE {M : FinitaryTM m} {f : ℕ → ℕ}
    (hM : M.ComputesUnary f) (h : m ≤ n) :
    (M.castLE h).ComputesUnary f :=
  (computesUnary_castLE_iff h M f).mpr hM

end ComputesUnary

end FinitaryTM

section UnaryTMComputable

/-- Predicate asserting that a total function $f : \mathbb{N} \to \mathbb{N}$ is computable in
unary by some classical finitary 1-tape Turing machine `FinitaryTM n`. -/
def IsUnaryTMComputable (f : ℕ → ℕ) : Prop :=
  ∃ (n : ℕ) (M : FinitaryTM n), M.ComputesUnary f

/-- Definitional equality for `IsUnaryTMComputable`. -/
lemma isUnaryTMComputable_def (f : ℕ → ℕ) :
    IsUnaryTMComputable f = ∃ (n : ℕ) (M : FinitaryTM n), M.ComputesUnary f :=
  rfl

/-- Unfolding equivalence characterizing `IsUnaryTMComputable`. -/
@[simp, grind =]
lemma isUnaryTMComputable_iff {f : ℕ → ℕ} :
    IsUnaryTMComputable f ↔ ∃ (n : ℕ) (M : FinitaryTM n), M.ComputesUnary f :=
  Iff.rfl

/-- Any finitary Turing machine $M$ computing $f$ in unary witnesses `IsUnaryTMComputable f`. -/
theorem FinitaryTM.ComputesUnary.isUnaryTMComputable {n : ℕ} {M : FinitaryTM n} {f : ℕ → ℕ}
    (h : M.ComputesUnary f) :
    IsUnaryTMComputable f :=
  ⟨n, M, h⟩

/-- Pointwise congruence for `IsUnaryTMComputable`: if $f$ is unary Turing-machine computable and
$f(x) = g(x)$ for all $x \in \mathbb{N}$, then $g$ is unary Turing-machine computable. -/
theorem IsUnaryTMComputable.congr {f g : ℕ → ℕ}
    (hf : IsUnaryTMComputable f) (hfg : ∀ x, f x = g x) :
    IsUnaryTMComputable g := by
  rcases hf with ⟨n, M, hM⟩
  exact ⟨n, M, hM.congr hfg⟩

end UnaryTMComputable

section ElementaryUnaryComputable

/-- For every state count $n \in \mathbb{N}$, the trivial halting machine `finitaryHaltTM n`
computes the identity function $\mathrm{id} : \mathbb{N} \to \mathbb{N}$ in unary in $0$ steps. -/
theorem finitaryHaltTM_computesUnary_id (n : ℕ) : (finitaryHaltTM n).ComputesUnary id := by
  intro x
  refine ⟨0, finitaryHaltTM_haltsInSteps_zero n (unaryTape x), ?_⟩
  rw [finitaryHaltTM_evalSteps]
  rfl

/-- The identity function $\mathrm{id} : \mathbb{N} \to \mathbb{N}$ is unary Turing-machine
computable, witnessed by the $0$-work-state halting machine `finitaryHaltTM 0`. -/
theorem isUnaryTMComputable_id : IsUnaryTMComputable id :=
  (finitaryHaltTM_computesUnary_id 0).isUnaryTMComputable

/-- Explicit $c$-work-state finitary Turing machine computing the additive translation
$x \mapsto x + c$ in unary: when $c = 0$ it starts in `FinitaryTMState.halt`; when $c > 0$ it
scans rightward across the initial unary block in working state $0$ and then appends $c$ additional
`true` cells using working states $0, \dots, c - 1$ before halting. -/
def finitaryAddConstTM (c : ℕ) : FinitaryTM c where
  initState := if h : 0 < c then .work ⟨0, h⟩ else .halt
  trans i b :=
    if b then
      (.work i, true, .right)
    else if h : i.val + 1 < c then
      (.work ⟨i.val + 1, h⟩, true, .right)
    else
      (.halt, true, .right)

/-- Definitional equality for `finitaryAddConstTM`. -/
lemma finitaryAddConstTM_def (c : ℕ) :
    finitaryAddConstTM c =
      { initState := if h : 0 < c then .work ⟨0, h⟩ else .halt
        trans := fun i b ↦
          if b then
            (.work i, true, .right)
          else if h : i.val + 1 < c then
            (.work ⟨i.val + 1, h⟩, true, .right)
          else
            (.halt, true, .right) } :=
  rfl

/-- Initial control state of `finitaryAddConstTM c`. -/
@[simp, grind =]
lemma finitaryAddConstTM_initState (c : ℕ) :
    (finitaryAddConstTM c).initState = if h : 0 < c then .work ⟨0, h⟩ else .halt :=
  rfl

/-- On scanning `true`, `finitaryAddConstTM c` stays in working state `i`, preserves `true`, and
moves the head right. -/
@[simp, grind =]
lemma finitaryAddConstTM_trans_true {c : ℕ} (i : Fin c) :
    (finitaryAddConstTM c).trans i true = (.work i, true, .right) :=
  rfl

/-- On scanning `false`, `finitaryAddConstTM c` writes `true`, moves right, and advances to working
state $i + 1$ when $i + 1 < c$ or to `FinitaryTMState.halt` otherwise. -/
@[simp, grind =]
lemma finitaryAddConstTM_trans_false {c : ℕ} (i : Fin c) :
    (finitaryAddConstTM c).trans i false =
      if h : i.val + 1 < c then (.work ⟨i.val + 1, h⟩, true, .right) else (.halt, true, .right) :=
  rfl

/-- At $c = 0$, `finitaryAddConstTM 0` coincides with the $0$-work-state halting machine
`finitaryHaltTM 0`. -/
theorem finitaryAddConstTM_zero : finitaryAddConstTM 0 = finitaryHaltTM 0 := by
  ext : 1
  · rw [finitaryAddConstTM_initState, finitaryHaltTM_def]
    simp
  · funext i
    exact i.elim0

/-- During the first $j \le x$ steps on $\widehat{x}$ for $c > 0$, `finitaryAddConstTM c` stays in
working state $0$ while advancing the head to cell $j$ with tape $\widehat{x}$. -/
theorem finitaryAddConstTM_evalSteps_of_le {c : ℕ} (hc : 0 < c) (x : ℕ) {j : ℕ} (hj : j ≤ x) :
    (finitaryAddConstTM c).evalSteps j (unaryTape x) =
      ⟨.work ⟨0, hc⟩, j, unaryTape x⟩ := by
  induction j with
  | zero =>
    rw [FinitaryTM.evalSteps_zero, FinitaryTM.initConfig_def]
    simp [hc]
  | succ j ih =>
    have hj_lt : j < x := Nat.lt_of_succ_le hj
    rw [FinitaryTM.evalSteps_succ, ih (Nat.le_of_lt hj_lt), FinitaryTM.step_work,
      unaryTape_eq_true_iff.mpr hj_lt]
    simp [update_unaryTape_of_lt hj_lt]

/-- After scanning $\widehat{x}$ in $x$ steps ($c > 0$), for each $r \le c$ at step $x + r$ the
machine `finitaryAddConstTM c` is at head position $x + r$ with tape $\widehat{x + r}$, in working
state $r$ when $r < c$ and in `FinitaryTMState.halt` when $r = c$. -/
theorem finitaryAddConstTM_evalSteps_add {c : ℕ} (hc : 0 < c) (x : ℕ) {r : ℕ} (hr : r ≤ c) :
    (finitaryAddConstTM c).evalSteps (x + r) (unaryTape x) =
      ⟨if h : r < c then .work ⟨r, h⟩ else .halt, x + r, unaryTape (x + r)⟩ := by
  induction r with
  | zero =>
    simpa [hc] using finitaryAddConstTM_evalSteps_of_le hc x le_rfl
  | succ r ih =>
    have hr_lt : r < c := Nat.lt_of_succ_le hr
    rw [Nat.add_succ, FinitaryTM.evalSteps_succ, ih (Nat.le_of_lt hr_lt)]
    simp only [hr_lt, ↓reduceDIte, FinitaryTM.step_work,
      unaryTape_eq_false_iff.mpr (le_rfl : x + r ≤ x + r), finitaryAddConstTM_trans_false]
    by_cases hnext : r + 1 < c <;> simp [hnext, Nat.add_assoc, update_unaryTape_self]

/-- For $c > 0$ and every $x \in \mathbb{N}$, `finitaryAddConstTM c` reaches `FinitaryTMState.halt`
at step $x + c$ on $\widehat{x}$ at head position $x + c$ with tape $\widehat{x + c}$. -/
theorem finitaryAddConstTM_evalSteps_add_self {c : ℕ} (hc : 0 < c) (x : ℕ) :
    (finitaryAddConstTM c).evalSteps (x + c) (unaryTape x) =
      ⟨.halt, x + c, unaryTape (x + c)⟩ := by
  simpa using finitaryAddConstTM_evalSteps_add hc x le_rfl

/-- For every $c \in \mathbb{N}$, `finitaryAddConstTM c` computes the additive translation
$x \mapsto x + c$ in unary. -/
theorem finitaryAddConstTM_computesUnary (c : ℕ) :
    (finitaryAddConstTM c).ComputesUnary (fun x ↦ x + c) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [finitaryAddConstTM_zero]
    exact finitaryHaltTM_computesUnary_id 0
  · intro x
    refine ⟨x + c, ?_, ?_⟩
    · rw [FinitaryTM.haltsInSteps_iff, finitaryAddConstTM_evalSteps_add_self hc x]
    · rw [finitaryAddConstTM_evalSteps_add_self hc x]

/-- Every additive translation $x \mapsto x + c$ ($c \in \mathbb{N}$) is unary Turing-machine
computable. -/
theorem isUnaryTMComputable_add_const (c : ℕ) : IsUnaryTMComputable (fun x ↦ x + c) :=
  (finitaryAddConstTM_computesUnary c).isUnaryTMComputable

/-- Explicit $1$-work-state finitary Turing machine computing the successor function `Nat.succ` in
unary, defined as `finitaryAddConstTM 1`. -/
def finitarySuccTM : FinitaryTM 1 :=
  finitaryAddConstTM 1

/-- Definitional equality for `finitarySuccTM`. -/
lemma finitarySuccTM_def : finitarySuccTM = finitaryAddConstTM 1 :=
  rfl

/-- The $1$-work-state machine `finitarySuccTM` computes `Nat.succ` in unary. -/
theorem finitarySuccTM_computesUnary : finitarySuccTM.ComputesUnary Nat.succ := by
  rw [finitarySuccTM_def]
  exact (finitaryAddConstTM_computesUnary 1).congr (fun _ ↦ rfl)

/-- The successor function `Nat.succ` is unary Turing-machine computable. -/
theorem isUnaryTMComputable_succ : IsUnaryTMComputable Nat.succ :=
  finitarySuccTM_computesUnary.isUnaryTMComputable

/-- The non-halting $1$-work-state machine `finitaryLoopTM` does not compute any function
$f : \mathbb{N} \to \mathbb{N}$ in unary. -/
theorem not_computesUnary_finitaryLoopTM (f : ℕ → ℕ) : ¬ finitaryLoopTM.ComputesUnary f :=
  fun h ↦ not_halts_finitaryLoopTM (unaryTape 0) (h.halts 0)

/-- Non-vacuity witness on the nontrivial carrier `FinitaryTM 1`: there exists a $1$-work-state
finitary Turing machine computing `Nat.succ` in unary. -/
theorem exists_computesUnary_succ : ∃ M : FinitaryTM 1, M.ComputesUnary Nat.succ :=
  ⟨finitarySuccTM, finitarySuccTM_computesUnary⟩

/-- Non-tautology witness on the nontrivial carrier `FinitaryTM 1`: there exists a $1$-work-state
finitary Turing machine that does not compute `Nat.succ` in unary. -/
theorem exists_not_computesUnary_succ : ∃ M : FinitaryTM 1, ¬ M.ComputesUnary Nat.succ :=
  ⟨finitaryLoopTM, not_computesUnary_finitaryLoopTM Nat.succ⟩

/-- Explicit $(c + 1)$-work-state finitary Turing machine computing the constant function
$x \mapsto c$ in unary: working states $0, \dots, c - 1$ write `true` across cells $0, \dots, c - 1$
while moving right, and working state $c$ erases any remaining `true` cells at indices $\ge c$
until halting on the first `false` cell at index $\max(x, c)$. -/
def finitaryConstTM (c : ℕ) : FinitaryTM (c + 1) where
  initState := .work ⟨0, Nat.succ_pos c⟩
  trans i b :=
    if h : i.val < c then
      (.work ⟨i.val + 1, Nat.succ_lt_succ h⟩, true, .right)
    else if b then
      (.work ⟨c, Nat.lt_succ_self c⟩, false, .right)
    else
      (.halt, false, .stay)

/-- Definitional equality for `finitaryConstTM`. -/
lemma finitaryConstTM_def (c : ℕ) :
    finitaryConstTM c =
      { initState := .work ⟨0, Nat.succ_pos c⟩
        trans := fun i b ↦
          if h : i.val < c then
            (.work ⟨i.val + 1, Nat.succ_lt_succ h⟩, true, .right)
          else if b then
            (.work ⟨c, Nat.lt_succ_self c⟩, false, .right)
          else
            (.halt, false, .stay) } :=
  rfl

/-- Initial control state of `finitaryConstTM c`, starting in working state $0$. -/
@[simp, grind =]
lemma finitaryConstTM_initState (c : ℕ) :
    (finitaryConstTM c).initState = .work ⟨0, Nat.succ_pos c⟩ :=
  rfl

/-- For working states $i < c$, `finitaryConstTM c` writes `true`, moves right, and advances to
working state $i + 1$ regardless of the scanned bit. -/
@[simp, grind =]
lemma finitaryConstTM_trans_of_lt {c : ℕ} (i : Fin (c + 1)) (hi : i.val < c) (b : Bool) :
    (finitaryConstTM c).trans i b = (.work ⟨i.val + 1, Nat.succ_lt_succ hi⟩, true, .right) :=
  dite_eq_left hi

/-- For working state $i \ge c$ (i.e., $i = c$), `finitaryConstTM c` erases `true` and moves right,
or halts in place upon scanning `false`. -/
@[simp, grind =]
lemma finitaryConstTM_trans_of_le {c : ℕ} (i : Fin (c + 1)) (hi : c ≤ i.val) (b : Bool) :
    (finitaryConstTM c).trans i b =
      if b then (.work ⟨c, Nat.lt_succ_self c⟩, false, .right) else (.halt, false, .stay) :=
  dite_eq_right (Nat.not_lt.mpr hi)

private lemma finitaryConstTM_evalSteps_write (c x : ℕ) {i : ℕ} (hi : i ≤ c) :
    (finitaryConstTM c).evalSteps i (unaryTape x) =
      ⟨.work ⟨i, Nat.lt_succ_of_le hi⟩, i, unaryTape (max x i)⟩ := by
  induction i with
  | zero =>
    rw [FinitaryTM.evalSteps_zero, FinitaryTM.initConfig_def]
    simp
  | succ i ih =>
    have hi_lt : i < c := Nat.lt_of_succ_le hi
    rw [FinitaryTM.evalSteps_succ, ih (Nat.le_of_lt hi_lt), FinitaryTM.step_work,
      finitaryConstTM_trans_of_lt ⟨i, Nat.lt_succ_of_le (Nat.le_of_lt hi_lt)⟩ hi_lt]
    have htape : Function.update (unaryTape (max x i)) i true = unaryTape (max x (i + 1)) := by
      by_cases hxi : i < x
      · have hmax₁ : max x i = x := max_eq_left (Nat.le_of_lt hxi)
        have hmax₂ : max x (i + 1) = x := max_eq_left hxi
        rw [hmax₁, hmax₂, update_unaryTape_of_lt hxi]
      · have hle : x ≤ i := Nat.not_lt.mp hxi
        have hmax₁ : max x i = i := max_eq_right hle
        have hmax₂ : max x (i + 1) = i + 1 := max_eq_right (Nat.le_succ_of_le hle)
        rw [hmax₁, hmax₂, update_unaryTape_self]
    simp [htape]

private def constEraseTape (c m r : ℕ) : ℕ → Bool :=
  fun j ↦ decide (j < c ∨ (c + r ≤ j ∧ j < m))

private lemma constEraseTape_zero {c m : ℕ} (hcm : c ≤ m) :
    constEraseTape c m 0 = unaryTape m := by
  ext j
  rw [constEraseTape, unaryTape_apply]
  exact decide_eq_decide.mpr (by omega)

private lemma constEraseTape_sub {c m : ℕ} (hcm : c ≤ m) :
    constEraseTape c m (m - c) = unaryTape c := by
  ext j
  rw [constEraseTape, unaryTape_apply]
  exact decide_eq_decide.mpr (by omega)

private lemma update_constEraseTape (c m r : ℕ) :
    Function.update (constEraseTape c m r) (c + r) false = constEraseTape c m (r + 1) := by
  ext j
  rcases eq_or_ne j (c + r) with rfl | hne
  · rw [Function.update_self, constEraseTape, eq_comm, decide_eq_false_iff_not]
    omega
  · rw [Function.update_of_ne hne, constEraseTape, constEraseTape]
    exact decide_eq_decide.mpr (by omega)

private lemma finitaryConstTM_evalSteps_erase (c x : ℕ) {r : ℕ} (hr : r ≤ max x c - c) :
    (finitaryConstTM c).evalSteps (c + r) (unaryTape x) =
      ⟨.work ⟨c, Nat.lt_succ_self c⟩, c + r, constEraseTape c (max x c) r⟩ := by
  induction r with
  | zero =>
    rw [constEraseTape_zero (le_max_right x c)]
    exact finitaryConstTM_evalSteps_write c x le_rfl
  | succ r ih =>
    have hr_lt : c + r < max x c := by omega
    rw [← Nat.add_assoc, FinitaryTM.evalSteps_succ, ih (by omega), FinitaryTM.step_work,
      finitaryConstTM_trans_of_le ⟨c, Nat.lt_succ_self c⟩ le_rfl]
    have hscan : constEraseTape c (max x c) r (c + r) = true := by
      rw [constEraseTape, decide_eq_true_iff]
      omega
    rw [hscan]
    simp [update_constEraseTape]

/-- On unary input $\widehat{x}$, `finitaryConstTM c` halts at step $\max(x, c) + 1$ at head
position $\max(x, c)$ with unary tape $\widehat{c}$. -/
theorem finitaryConstTM_evalSteps_max_add_one (c x : ℕ) :
    (finitaryConstTM c).evalSteps (max x c + 1) (unaryTape x) =
      ⟨.halt, max x c, unaryTape c⟩ := by
  have hmax_eq : max x c = c + (max x c - c) := (Nat.add_sub_of_le (le_max_right x c)).symm
  have hstep_max : (finitaryConstTM c).evalSteps (max x c) (unaryTape x) =
      ⟨.work ⟨c, Nat.lt_succ_self c⟩, max x c, unaryTape c⟩ := by
    have h := finitaryConstTM_evalSteps_erase c x (le_rfl : max x c - c ≤ max x c - c)
    rwa [← hmax_eq, constEraseTape_sub (le_max_right x c)] at h
  rw [FinitaryTM.evalSteps_succ, hstep_max, FinitaryTM.step_work,
    finitaryConstTM_trans_of_le ⟨c, Nat.lt_succ_self c⟩ le_rfl,
    unaryTape_eq_false_iff.mpr (le_max_right x c)]
  simp [update_unaryTape_false_of_le (le_max_right x c)]

/-- For every $c \in \mathbb{N}$, `finitaryConstTM c` computes the constant function
$x \mapsto c$ in unary. -/
theorem finitaryConstTM_computesUnary (c : ℕ) :
    (finitaryConstTM c).ComputesUnary (fun _ ↦ c) := by
  intro x
  refine ⟨max x c + 1, ?_, ?_⟩
  · rw [FinitaryTM.haltsInSteps_iff, finitaryConstTM_evalSteps_max_add_one]
  · rw [finitaryConstTM_evalSteps_max_add_one]

/-- Every constant function $x \mapsto c$ ($c \in \mathbb{N}$) is unary Turing-machine
computable. -/
theorem isUnaryTMComputable_const (c : ℕ) : IsUnaryTMComputable (fun _ ↦ c) :=
  (finitaryConstTM_computesUnary c).isUnaryTMComputable

end ElementaryUnaryComputable

section PrependUnaryInputSimulation

/-- Input-prepending $(2x + m)$-work-state finitary Turing machine $P_x(M)$ associated to an
$m$-work-state machine $M$ and unary input $x \in \mathbb{N}$: on the blank tape $\widehat{0}$,
working states $0, \dots, x - 1$ write $\widehat{x}$ while moving right, working states
$x, \dots, 2x - 1$ return the head left to cell $0$, and working states $2x, \dots, 2x + m - 1$
execute the `FinitaryTMState.addLeft (2 * x)`-shifted transitions of $M$. -/
def prependUnaryInputTM {m : ℕ} (M : FinitaryTM m) (x : ℕ) : FinitaryTM (2 * x + m) where
  initState :=
    if hx : 0 < x then .work ⟨0, by omega⟩ else FinitaryTMState.addLeft (2 * x) M.initState
  trans s b :=
    if hs₁ : s.val < x then
      (.work ⟨s.val + 1, by omega⟩, true, .right)
    else if hs₂ : s.val < 2 * x then
      (if hnext : s.val + 1 < 2 * x then .work ⟨s.val + 1, by omega⟩
        else FinitaryTMState.addLeft (2 * x) M.initState, b, .left)
    else
      let res := M.trans ⟨s.val - 2 * x, by omega⟩ b
      (FinitaryTMState.addLeft (2 * x) res.1, res.2.1, res.2.2)

/-- Definitional equality for `prependUnaryInputTM`. -/
lemma prependUnaryInputTM_def {m : ℕ} (M : FinitaryTM m) (x : ℕ) :
    prependUnaryInputTM M x =
      { initState :=
          if hx : 0 < x then .work ⟨0, by omega⟩
          else FinitaryTMState.addLeft (2 * x) M.initState
        trans := fun s b ↦
          if hs₁ : s.val < x then
            (.work ⟨s.val + 1, by omega⟩, true, .right)
          else if hs₂ : s.val < 2 * x then
            (if hnext : s.val + 1 < 2 * x then .work ⟨s.val + 1, by omega⟩
              else FinitaryTMState.addLeft (2 * x) M.initState, b, .left)
          else
            let res := M.trans ⟨s.val - 2 * x, by omega⟩ b
            (FinitaryTMState.addLeft (2 * x) res.1, res.2.1, res.2.2) } :=
  rfl

/-- Initial control state of `prependUnaryInputTM M x`: working state $0$ when $x > 0$, or the
shifted initial state of $M$ when $x = 0$. -/
@[simp, grind =]
lemma prependUnaryInputTM_initState {m : ℕ} (M : FinitaryTM m) (x : ℕ) :
    (prependUnaryInputTM M x).initState =
      if hx : 0 < x then .work ⟨0, by omega⟩
      else FinitaryTMState.addLeft (2 * x) M.initState :=
  rfl

/-- In the unary-writing block $s < x$, `prependUnaryInputTM M x` writes `true`, moves right, and
advances to working state $s + 1$. -/
@[simp, grind =]
lemma prependUnaryInputTM_trans_of_lt {m : ℕ} (M : FinitaryTM m) {x : ℕ}
    (s : Fin (2 * x + m)) (hs : s.val < x) (b : Bool) :
    (prependUnaryInputTM M x).trans s b = (.work ⟨s.val + 1, by omega⟩, true, .right) :=
  dite_eq_left hs

/-- In the rewind block $x \le s < 2x$, `prependUnaryInputTM M x` preserves the scanned bit `b`,
moves left, and enters working state $s + 1$ (or the shifted initial state of $M$ at
$s + 1 = 2x$). -/
@[simp, grind =]
lemma prependUnaryInputTM_trans_of_ge_of_lt {m : ℕ} (M : FinitaryTM m) {x : ℕ}
    (s : Fin (2 * x + m)) (hs₁ : x ≤ s.val) (hs₂ : s.val < 2 * x) (b : Bool) :
    (prependUnaryInputTM M x).trans s b =
      (if hnext : s.val + 1 < 2 * x then .work ⟨s.val + 1, by omega⟩
        else FinitaryTMState.addLeft (2 * x) M.initState, b, .left) := by
  dsimp [prependUnaryInputTM]
  rw [dite_eq_right (Nat.not_lt.mpr hs₁), dite_eq_left hs₂]

/-- In the simulation block $2x + i$, `prependUnaryInputTM M x` executes `M.trans i b` with the
successor state shifted by `FinitaryTMState.addLeft (2 * x)`. -/
@[simp, grind =]
lemma prependUnaryInputTM_trans_natAdd {m : ℕ} (M : FinitaryTM m) (x : ℕ) (i : Fin m) (b : Bool) :
    (prependUnaryInputTM M x).trans (Fin.natAdd (2 * x) i) b =
      (FinitaryTMState.addLeft (2 * x) (M.trans i b).1, (M.trans i b).2.1, (M.trans i b).2.2) := by
  dsimp [prependUnaryInputTM]
  have h₁ : ¬ 2 * x + i.val < x := by omega
  have h₂ : ¬ 2 * x + i.val < 2 * x := by omega
  rw [dite_eq_right h₁, dite_eq_right h₂]
  have hi : (⟨2 * x + i.val - 2 * x, by omega⟩ : Fin m) = i := by
    ext
    dsimp
    omega
  rw [hi]

private lemma prependUnaryInputTM_evalSteps_write {m : ℕ} (M : FinitaryTM m) {x : ℕ} (hx : 0 < x)
    {j : ℕ} (hj : j ≤ x) :
    (prependUnaryInputTM M x).evalSteps j (unaryTape 0) =
      ⟨.work ⟨j, by omega⟩, j, unaryTape j⟩ := by
  induction j with
  | zero =>
    rw [FinitaryTM.evalSteps_zero, FinitaryTM.initConfig_def]
    simp [hx]
  | succ j ih =>
    have hj_lt : j < x := Nat.lt_of_succ_le hj
    rw [FinitaryTM.evalSteps_succ, ih (Nat.le_of_lt hj_lt), FinitaryTM.step_work,
      prependUnaryInputTM_trans_of_lt M ⟨j, by omega⟩ hj_lt]
    simp [update_unaryTape_self]

private lemma prependUnaryInputTM_evalSteps_rewind {m : ℕ} (M : FinitaryTM m) {x : ℕ} (hx : 0 < x)
    {r : ℕ} (hr : r ≤ x) :
    (prependUnaryInputTM M x).evalSteps (x + r) (unaryTape 0) =
      ⟨if h : r < x then .work ⟨x + r, by omega⟩ else FinitaryTMState.addLeft (2 * x) M.initState,
        x - r, unaryTape x⟩ := by
  induction r with
  | zero =>
    simpa [hx] using prependUnaryInputTM_evalSteps_write M hx le_rfl
  | succ r ih =>
    have hr_lt : r < x := Nat.lt_of_succ_le hr
    have hstep :
        (prependUnaryInputTM M x).evalSteps (x + (r + 1)) (unaryTape 0) =
          (prependUnaryInputTM M x).step
            ((prependUnaryInputTM M x).evalSteps (x + r) (unaryTape 0)) := by
      rw [← Nat.add_assoc, FinitaryTM.evalSteps_succ]
    rw [hstep, ih (Nat.le_of_lt hr_lt)]
    simp only [hr_lt, ↓reduceDIte, FinitaryTM.step_work]
    rw [prependUnaryInputTM_trans_of_ge_of_lt M ⟨x + r, by omega⟩
      (by dsimp; omega) (by dsimp; omega)]
    have hhead : HeadDir.left.move (x - r) = x - (r + 1) := by
      rw [HeadDir.move_left]
      omega
    have htape :
        Function.update (unaryTape x) (x - r) (unaryTape x (x - r)) = unaryTape x :=
      Function.update_eq_self (x - r) (unaryTape x)
    rw [hhead, htape]
    by_cases hnext : r + 1 < x
    · have hnext' : x + (r + 1) < 2 * x := by omega
      simp [hnext, hnext', Nat.add_assoc]
    · have hnext' : ¬ x + (r + 1) < 2 * x := by omega
      simp [hnext, hnext', Nat.add_assoc]

/-- Before step $2x$, the input-prepending machine `prependUnaryInputTM M x` has not yet halted on
the blank tape $\widehat{0}$. -/
theorem prependUnaryInputTM_not_haltsInSteps_of_lt {m : ℕ} (M : FinitaryTM m) (x : ℕ) {j : ℕ}
    (hj : j < 2 * x) :
    ¬ (prependUnaryInputTM M x).HaltsInSteps (unaryTape 0) j := by
  have hx : 0 < x := by omega
  rw [FinitaryTM.haltsInSteps_iff]
  by_cases hjx : j < x
  · rw [prependUnaryInputTM_evalSteps_write M hx (Nat.le_of_lt hjx)]
    nofun
  · have hrx : j - x < x := by omega
    have hj_eq : j = x + (j - x) := by omega
    rw [hj_eq, prependUnaryInputTM_evalSteps_rewind M hx (Nat.le_of_lt hrx)]
    simp [hrx]

/-- After the $2x$-step input preparation phase on $\widehat{0}$, for every $k \in \mathbb{N}$
the configuration of `prependUnaryInputTM M x` at step $2x + k$ has the same head and tape as
`M.evalSteps k (unaryTape x)` and control state shifted by `FinitaryTMState.addLeft (2 * x)`. -/
@[simp, grind =]
theorem prependUnaryInputTM_evalSteps_two_mul_add {m : ℕ} (M : FinitaryTM m) (x k : ℕ) :
    (prependUnaryInputTM M x).evalSteps (2 * x + k) (unaryTape 0) =
      ⟨FinitaryTMState.addLeft (2 * x) (M.evalSteps k (unaryTape x)).state,
        (M.evalSteps k (unaryTape x)).head,
        (M.evalSteps k (unaryTape x)).tape⟩ := by
  induction k with
  | zero =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [FinitaryTM.initConfig_def]
    · have hstep := prependUnaryInputTM_evalSteps_rewind M hx le_rfl
      simp only [lt_self_iff_false, ↓reduceDIte, Nat.sub_self] at hstep
      rw [← Nat.two_mul] at hstep
      simpa [FinitaryTM.initConfig_def] using hstep
  | succ k ih =>
    rw [Nat.add_succ, FinitaryTM.evalSteps_succ, ih, FinitaryTM.evalSteps_succ]
    rcases M.evalSteps k (unaryTape x) with ⟨q, head, tape⟩
    cases q with
    | halt => rfl
    | work i => simp

/-- At step $2x + k$, `prependUnaryInputTM M x` is in `FinitaryTMState.halt` on $\widehat{0}$ if
and only if $M$ is in `FinitaryTMState.halt` at step $k$ on $\widehat{x}$. -/
@[grind =]
theorem prependUnaryInputTM_haltsInSteps_two_mul_add_iff {m : ℕ} (M : FinitaryTM m) (x k : ℕ) :
    (prependUnaryInputTM M x).HaltsInSteps (unaryTape 0) (2 * x + k) ↔
      M.HaltsInSteps (unaryTape x) k := by
  simp

/-- The input-prepending machine `prependUnaryInputTM M x` halts on the blank tape $\widehat{0}$
if and only if $M$ halts on $\widehat{x}$. -/
theorem prependUnaryInputTM_halts_iff {m : ℕ} (M : FinitaryTM m) (x : ℕ) :
    (prependUnaryInputTM M x).Halts (unaryTape 0) ↔ M.Halts (unaryTape x) := by
  constructor
  · rintro ⟨j, hj⟩
    have hge : 2 * x ≤ j := by
      by_contra! hlt
      exact prependUnaryInputTM_not_haltsInSteps_of_lt M x hlt hj
    have hj_eq : j = 2 * x + (j - 2 * x) := by omega
    rw [hj_eq, prependUnaryInputTM_haltsInSteps_two_mul_add_iff] at hj
    exact ⟨j - 2 * x, hj⟩
  · rintro ⟨k, hk⟩
    exact ⟨2 * x + k, (prependUnaryInputTM_haltsInSteps_two_mul_add_iff M x k).mpr hk⟩

/-- Whenever $M$ halts on $\widehat{x}$, the evaluation time of `prependUnaryInputTM M x` on the
blank tape $\widehat{0}$ equals $2x + M.\mathrm{evalTime}(\widehat{x})$. -/
theorem prependUnaryInputTM_evalTime_of_halts {m : ℕ} {M : FinitaryTM m} {x : ℕ}
    (h : M.Halts (unaryTape x)) :
    (prependUnaryInputTM M x).evalTime (unaryTape 0) = 2 * x + M.evalTime (unaryTape x) := by
  apply FinitaryTM.evalTime_eq_of_first_halt
  · exact (prependUnaryInputTM_haltsInSteps_two_mul_add_iff M x
      (M.evalTime (unaryTape x))).mpr (M.haltsInSteps_evalTime h)
  · intro j hj hhalt
    by_cases hjx : j < 2 * x
    · exact prependUnaryInputTM_not_haltsInSteps_of_lt M x hjx hhalt
    · have hj_eq : j = 2 * x + (j - 2 * x) := by omega
      rw [hj_eq, prependUnaryInputTM_haltsInSteps_two_mul_add_iff] at hhalt
      have hle := M.evalTime_le_of_haltsInSteps hhalt
      omega

/-- Whenever $M$ halts on $\widehat{x}$, the output tape of `prependUnaryInputTM M x` on the blank
tape $\widehat{0}$ equals `M.outputTape (unaryTape x)`. -/
theorem prependUnaryInputTM_outputTape_of_halts {m : ℕ} {M : FinitaryTM m} {x : ℕ}
    (h : M.Halts (unaryTape x)) :
    (prependUnaryInputTM M x).outputTape (unaryTape 0) = M.outputTape (unaryTape x) := by
  rw [FinitaryTM.outputTape_def, prependUnaryInputTM_evalTime_of_halts h,
    prependUnaryInputTM_evalSteps_two_mul_add, ← FinitaryTM.outputTape_def]

end PrependUnaryInputSimulation
