module

public import PaperLib.Computability.TMComputable.FinitaryTM
public import PaperLib.Computability.TMComputable.UnaryTape
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Blank-Input Halting Scores and Radó's Busy Beaver Functions

This module specializes classical $n$-work-state finitary 1-tape Turing machines (`FinitaryTM n`)
to the blank input tape `unaryTape 0` and develops Radó's Busy Beaver functions:

- Blank-input halting predicates (`FinitaryTM.HaltsInStepsOnBlank`, `FinitaryTM.HaltsOnBlank`,
  `FinitaryTM.HaltsOnBlankWithUnary`), blank halting time (`FinitaryTM.time`), ones-count halting
  score (`FinitaryTM.score`), and unary output score (`FinitaryTM.unaryScore`).
- Cutoff-independent ones-count evaluation (`FinitaryTM.score_eq_card_filter_of_le`,
  `FinitaryTM.score_eq_card_filter_of_lt`), score comparisons (`FinitaryTM.unaryScore_le_score`,
  `FinitaryTM.score_le_time`, `FinitaryTM.unaryScore_le_time`), unary halting score evaluation
  (`FinitaryTM.score_eq_of_haltsInStepsOnBlank_unaryTape`,
  `FinitaryTM.unaryScore_eq_of_haltsInStepsOnBlank_unaryTape`), and invariance under state padding
  `FinitaryTM.castLE`.
- Explicit $n$-state unary writer (`finitaryWriteUnaryTM`) attaining halting time and scores equal
  to $n$, blank-input evaluations of `finitaryHaltTM` and `finitaryLoopTM`, and nontrivial
  separation witnesses (`exists_haltsOnBlank`, `exists_haltsOnBlankWithUnary`,
  `exists_not_haltsOnBlank`, `exists_not_haltsOnBlankWithUnary`).
- Radó's Busy Beaver functions (`finitaryBusyBeaverSigma`, `finitaryBusyBeaverShift`,
  `unaryFinitaryBusyBeaverSigma`), attainment over the nonempty finite carrier `FinitaryTM n`,
  pointwise comparisons, linear lower bounds $n \le \Sigma_{\mathrm{unary}}(n) \le \Sigma(n) \le
  S(n)$, and monotonicity.

## Main declarations

- `FinitaryTM.HaltsInStepsOnBlank`, `FinitaryTM.HaltsOnBlank`, `FinitaryTM.HaltsOnBlankWithUnary`:
  blank-input step-bounded, eventual, and unary-output halting predicates.
- `FinitaryTM.time`, `FinitaryTM.score`, `FinitaryTM.unaryScore`: blank halting time $\tau(M)$,
  ones-count score $\sigma(M)$, and unary output score $\sigma_{\mathrm{unary}}(M)$.
- `finitaryWriteUnaryTM`: explicit $n$-work-state machine halting at step $n$ on blank input with
  unary tape $\widehat{n}$.
- `finitaryBusyBeaverSigma`, `finitaryBusyBeaverShift`, `unaryFinitaryBusyBeaverSigma`: Radó's
  Busy Beaver ones-count ($\Sigma$), shift ($S$), and unary ($\Sigma_{\mathrm{unary}}$) functions.
- `unaryFinitaryBusyBeaverSigma_le_finitaryBusyBeaverSigma`,
  `finitaryBusyBeaverSigma_le_finitaryBusyBeaverShift`, `le_unaryFinitaryBusyBeaverSigma`,
  `finitaryBusyBeaverSigma_mono`, `finitaryBusyBeaverShift_mono`,
  `unaryFinitaryBusyBeaverSigma_mono`: Busy Beaver comparisons, linear lower bounds, and
  monotonicity.
-/

@[expose] public section

namespace FinitaryTM

section BlankScores

variable {n : ℕ}

/-- On the blank input tape $\widehat{0}$, every tape cell at index $i \ge k$ holds `false` after
$k$ transitions. -/
theorem evalSteps_blank_tape_eq_false_of_ge (M : FinitaryTM n) (k : ℕ) {i : ℕ} (hi : k ≤ i) :
    (M.evalSteps k (unaryTape 0)).tape i = false := by
  rw [M.evalSteps_tape_eq_of_ge k (unaryTape 0) hi]
  exact unaryTape_eq_false_iff.mpr (Nat.zero_le i)

/-- Predicate asserting that $M$ is in the halting state `FinitaryTMState.halt` after $k$ steps on
the blank input tape $\widehat{0}$. -/
def HaltsInStepsOnBlank (M : FinitaryTM n) (k : ℕ) : Prop :=
  (M.evalSteps k (unaryTape 0)).state = .halt

/-- Definitional equality for `FinitaryTM.HaltsInStepsOnBlank`. -/
lemma haltsInStepsOnBlank_def (M : FinitaryTM n) (k : ℕ) :
    M.HaltsInStepsOnBlank k = ((M.evalSteps k (unaryTape 0)).state = .halt) :=
  rfl

/-- Unfolding equivalence for `FinitaryTM.HaltsInStepsOnBlank`. -/
@[simp, grind =]
lemma haltsInStepsOnBlank_iff (M : FinitaryTM n) (k : ℕ) :
    M.HaltsInStepsOnBlank k ↔ (M.evalSteps k (unaryTape 0)).state = .halt :=
  Iff.rfl

/-- Halting in $k$ steps on blank input coincides with `FinitaryTM.HaltsInSteps` on
`unaryTape 0`. -/
lemma haltsInStepsOnBlank_iff_haltsInSteps (M : FinitaryTM n) (k : ℕ) :
    M.HaltsInStepsOnBlank k ↔ M.HaltsInSteps (unaryTape 0) k := by
  rw [haltsInStepsOnBlank_iff, haltsInSteps_iff]

/-- Decidability of whether $M$ is in `FinitaryTMState.halt` after $k$ steps on blank input. -/
instance instDecidableHaltsInStepsOnBlank (M : FinitaryTM n) (k : ℕ) :
    Decidable (M.HaltsInStepsOnBlank k) :=
  inferInstanceAs (Decidable ((M.evalSteps k (unaryTape 0)).state = .halt))

/-- Halting persistence on blank input: if $M$ has halted by step $k$ on $\widehat{0}$, then $M$
remains in `FinitaryTMState.halt` at every step $k' \ge k$. -/
theorem HaltsInStepsOnBlank.mono {M : FinitaryTM n} {k k' : ℕ}
    (hk : M.HaltsInStepsOnBlank k) (hle : k ≤ k') :
    M.HaltsInStepsOnBlank k' := by
  rw [haltsInStepsOnBlank_iff] at hk ⊢
  rw [M.evalSteps_eq_of_state_eq_halt hk hle]
  exact hk

/-- Predicate asserting that $M$ eventually reaches `FinitaryTMState.halt` when started on the
blank input tape $\widehat{0}$. -/
def HaltsOnBlank (M : FinitaryTM n) : Prop :=
  ∃ k : ℕ, M.HaltsInStepsOnBlank k

/-- Definitional equality for `FinitaryTM.HaltsOnBlank`. -/
lemma haltsOnBlank_def (M : FinitaryTM n) :
    M.HaltsOnBlank = (∃ k : ℕ, M.HaltsInStepsOnBlank k) :=
  rfl

/-- Unfolding equivalence for `FinitaryTM.HaltsOnBlank`. -/
@[simp, grind =]
lemma haltsOnBlank_iff (M : FinitaryTM n) :
    M.HaltsOnBlank ↔ ∃ k : ℕ, M.HaltsInStepsOnBlank k :=
  Iff.rfl

/-- Eventual halting on blank input coincides with `FinitaryTM.Halts` on `unaryTape 0`. -/
lemma haltsOnBlank_iff_halts (M : FinitaryTM n) :
    M.HaltsOnBlank ↔ M.Halts (unaryTape 0) := by
  simp only [haltsOnBlank_iff, halts_iff, haltsInStepsOnBlank_iff, haltsInSteps_iff]

/-- Predicate asserting that $M$ eventually halts on the blank input tape $\widehat{0}$ with a
contiguous unary output tape $\widehat{j}$ for some $j \in \mathbb{N}$. -/
def HaltsOnBlankWithUnary (M : FinitaryTM n) : Prop :=
  ∃ k j : ℕ, M.HaltsInStepsOnBlank k ∧ (M.evalSteps k (unaryTape 0)).tape = unaryTape j

/-- Definitional equality for `FinitaryTM.HaltsOnBlankWithUnary`. -/
lemma haltsOnBlankWithUnary_def (M : FinitaryTM n) :
    M.HaltsOnBlankWithUnary =
      (∃ k j : ℕ, M.HaltsInStepsOnBlank k ∧ (M.evalSteps k (unaryTape 0)).tape = unaryTape j) :=
  rfl

/-- Unfolding equivalence for `FinitaryTM.HaltsOnBlankWithUnary`. -/
@[simp, grind =]
lemma haltsOnBlankWithUnary_iff (M : FinitaryTM n) :
    M.HaltsOnBlankWithUnary ↔
      ∃ k j : ℕ, M.HaltsInStepsOnBlank k ∧ (M.evalSteps k (unaryTape 0)).tape = unaryTape j :=
  Iff.rfl

/-- Halting on blank input with unary output implies eventual halting on blank input. -/
theorem HaltsOnBlankWithUnary.haltsOnBlank {M : FinitaryTM n} (h : M.HaltsOnBlankWithUnary) :
    M.HaltsOnBlank := by
  rcases h with ⟨k, _, hk, _⟩
  exact ⟨k, hk⟩

/-- Blank halting time $\tau(M) \in \mathbb{N}$ of $M$ on $\widehat{0}$, defined as
`M.evalTime (unaryTape 0)` (the least halting step when $M$ halts on $\widehat{0}$, and $0$
otherwise). -/
noncomputable def time (M : FinitaryTM n) : ℕ :=
  M.evalTime (unaryTape 0)

/-- Definitional equality for `FinitaryTM.time`. -/
lemma time_def (M : FinitaryTM n) :
    M.time = M.evalTime (unaryTape 0) :=
  rfl

/-- When $M$ halts on blank input, `M.time` equals the least halting step `Nat.find h`. -/
lemma time_of_haltsOnBlank {M : FinitaryTM n} (h : M.HaltsOnBlank) :
    M.time = Nat.find h := by
  have h' : M.Halts (unaryTape 0) := M.haltsOnBlank_iff_halts.mp h
  rw [time_def, M.evalTime_of_halts h']
  exact Nat.find_congr' fun {k} ↦ (M.haltsInStepsOnBlank_iff_haltsInSteps k).symm

/-- When $M$ does not halt on blank input, `M.time` defaults to $0$. -/
lemma time_of_not_haltsOnBlank {M : FinitaryTM n} (h : ¬ M.HaltsOnBlank) :
    M.time = 0 := by
  rw [time_def]
  exact M.evalTime_of_not_halts (mt M.haltsOnBlank_iff_halts.mpr h)

/-- When $M$ halts on blank input, $M$ is in the halting state at step `M.time`. -/
theorem haltsInStepsOnBlank_time {M : FinitaryTM n} (h : M.HaltsOnBlank) :
    M.HaltsInStepsOnBlank M.time := by
  rw [time_of_haltsOnBlank h]
  exact Nat.find_spec h

/-- Any step count $k$ at which $M$ is halted on blank input upper-bounds `M.time`. -/
theorem time_le_of_haltsInStepsOnBlank {M : FinitaryTM n} {k : ℕ}
    (hk : M.HaltsInStepsOnBlank k) :
    M.time ≤ k :=
  M.evalTime_le_of_haltsInSteps ((M.haltsInStepsOnBlank_iff_haltsInSteps k).mp hk)

/-- At any halting step count $k$ on blank input, `M.evalSteps k (unaryTape 0)` coincides with the
configuration at step `M.time`. -/
theorem evalSteps_eq_evalSteps_time_of_haltsInStepsOnBlank {M : FinitaryTM n} {k : ℕ}
    (hk : M.HaltsInStepsOnBlank k) :
    M.evalSteps k (unaryTape 0) = M.evalSteps M.time (unaryTape 0) :=
  M.evalSteps_eq_evalSteps_evalTime_of_haltsInSteps
    ((M.haltsInStepsOnBlank_iff_haltsInSteps k).mp hk)

/-- Uniqueness of the first halting step on blank input: if $M$ is halted at step $k$ and not
halted at any $j < k$, then `M.time = k`. -/
theorem time_eq_of_first_halt {M : FinitaryTM n} {k : ℕ} (hk : M.HaltsInStepsOnBlank k)
    (hmin : ∀ j < k, ¬ M.HaltsInStepsOnBlank j) :
    M.time = k := by
  apply le_antisymm (M.time_le_of_haltsInStepsOnBlank hk)
  by_contra! hlt
  exact hmin M.time hlt (M.haltsInStepsOnBlank_time ⟨k, hk⟩)

/-- Any cell index $i \in \mathbb{N}$ holding `true` on `(M.evalSteps M.time (unaryTape 0)).tape`
satisfies $i < M.\mathrm{time}$. -/
theorem lt_time_of_evalSteps_time_tape_eq_true {M : FinitaryTM n} {i : ℕ}
    (hi : (M.evalSteps M.time (unaryTape 0)).tape i = true) :
    i < M.time := by
  by_contra! hge
  rw [M.evalSteps_blank_tape_eq_false_of_ge M.time hge] at hi
  nomatch hi

/-- Any cell index $i \in \mathbb{N}$ holding `true` on `M.outputTape (unaryTape 0)` satisfies
$i < M.\mathrm{time}$. -/
theorem lt_time_of_outputTape_blank_eq_true {M : FinitaryTM n} {i : ℕ}
    (hi : M.outputTape (unaryTape 0) i = true) :
    i < M.time := by
  rw [outputTape_def, ← time_def] at hi
  exact lt_time_of_evalSteps_time_tape_eq_true hi

/-- Ones-count score $\sigma(M) \in \mathbb{N}$ of $M$ on blank input $\widehat{0}$, counting the
number of `true` cells in $\{0, \dots, \tau(M)\}$ on the halting tape if $M$ halts on
$\widehat{0}$, and $0$ otherwise. -/
noncomputable def score (M : FinitaryTM n) : ℕ := by
  classical exact if M.HaltsOnBlank then
    ((Finset.range (M.time + 1)).filter
      (fun i ↦ (M.evalSteps M.time (unaryTape 0)).tape i = true)).card
  else 0

/-- Definitional equality for `FinitaryTM.score`. -/
lemma score_def (M : FinitaryTM n) :
    M.score =
      (by classical exact if M.HaltsOnBlank then
        ((Finset.range (M.time + 1)).filter
          (fun i ↦ (M.evalSteps M.time (unaryTape 0)).tape i = true)).card
      else 0) :=
  rfl

/-- Evaluation of `FinitaryTM.score` when $M$ halts on blank input. -/
lemma score_of_haltsOnBlank {M : FinitaryTM n} (h : M.HaltsOnBlank) :
    M.score = ((Finset.range (M.time + 1)).filter
      (fun i ↦ (M.evalSteps M.time (unaryTape 0)).tape i = true)).card := by
  classical
  dsimp [score]
  rw [ite_eq_left h]

/-- When $M$ does not halt on blank input, `M.score` equals $0$. -/
lemma score_of_not_haltsOnBlank {M : FinitaryTM n} (h : ¬ M.HaltsOnBlank) :
    M.score = 0 := by
  classical
  dsimp [score]
  rw [ite_eq_right h]

/-- Cutoff independence of `FinitaryTM.score`: for any halting machine $M$ and any cutoff
$B \ge M.\mathrm{time}$, counting `true` cells in `Finset.range B` on the halting tape equals
`M.score` because all cells at indices $i \ge M.\mathrm{time}$ are `false`. -/
theorem score_eq_card_filter_of_le {M : FinitaryTM n} (hhalt : M.HaltsOnBlank) {B : ℕ}
    (hB : M.time ≤ B) :
    M.score = ((Finset.range B).filter
      (fun i ↦ (M.evalSteps M.time (unaryTape 0)).tape i = true)).card := by
  rw [score_of_haltsOnBlank hhalt]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨_, ht⟩ ↦ ⟨(lt_time_of_evalSteps_time_tape_eq_true ht).trans_le hB, ht⟩,
    fun ⟨_, ht⟩ ↦ ⟨(lt_time_of_evalSteps_time_tape_eq_true ht).trans (Nat.lt_succ_self _), ht⟩⟩

/-- Strict-cutoff specialization of `FinitaryTM.score_eq_card_filter_of_le` for any cutoff
$B > M.\mathrm{time}$. -/
theorem score_eq_card_filter_of_lt {M : FinitaryTM n} (hhalt : M.HaltsOnBlank) {B : ℕ}
    (hB : M.time < B) :
    M.score = ((Finset.range B).filter
      (fun i ↦ (M.evalSteps M.time (unaryTape 0)).tape i = true)).card :=
  M.score_eq_card_filter_of_le hhalt hB.le

/-- For every finitary Turing machine $M$ (halting or not), its ones-count score on blank input is
at most its halting time: $\sigma(M) \le \tau(M)$. -/
theorem score_le_time (M : FinitaryTM n) : M.score ≤ M.time := by
  by_cases hhalt : M.HaltsOnBlank
  · rw [M.score_eq_card_filter_of_le hhalt le_rfl]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range M.time)
  · rw [M.score_of_not_haltsOnBlank hhalt, M.time_of_not_haltsOnBlank hhalt]

/-- Unary output score $\sigma_{\mathrm{unary}}(M) \in \mathbb{N}$ of $M$ on blank input
$\widehat{0}$, equal to the unique $j \in \mathbb{N}$ such that $M$ halts with tape $\widehat{j}$
when `M.HaltsOnBlankWithUnary` holds, and $0$ otherwise. -/
noncomputable def unaryScore (M : FinitaryTM n) : ℕ := by
  classical exact if h : M.HaltsOnBlankWithUnary then
    Classical.choose (Classical.choose_spec h)
  else 0

/-- Definitional equality for `FinitaryTM.unaryScore`. -/
lemma unaryScore_def (M : FinitaryTM n) :
    M.unaryScore =
      (by classical exact if h : M.HaltsOnBlankWithUnary then
        Classical.choose (Classical.choose_spec h)
      else 0) :=
  rfl

/-- Evaluation of `FinitaryTM.unaryScore` when $M$ halts on blank input with unary output. -/
lemma unaryScore_of_haltsOnBlankWithUnary {M : FinitaryTM n} (h : M.HaltsOnBlankWithUnary) :
    M.unaryScore = Classical.choose (Classical.choose_spec h) := by
  classical
  dsimp [unaryScore]
  rw [dite_eq_left h]

/-- When $M$ does not halt on blank input with unary output, `M.unaryScore` equals $0$. -/
lemma unaryScore_of_not_haltsOnBlankWithUnary {M : FinitaryTM n}
    (h : ¬ M.HaltsOnBlankWithUnary) :
    M.unaryScore = 0 := by
  classical
  dsimp [unaryScore]
  rw [dite_eq_right h]

/-- If $M$ is in the halting state after $k$ steps on $\widehat{0}$ with unary tape $\widehat{j}$,
then $j \le M.\mathrm{time}$. -/
theorem le_time_of_haltsInStepsOnBlank_unaryTape {M : FinitaryTM n} {k j : ℕ}
    (hk : M.HaltsInStepsOnBlank k) (htape : (M.evalSteps k (unaryTape 0)).tape = unaryTape j) :
    j ≤ M.time := by
  have htime : (M.evalSteps M.time (unaryTape 0)).tape = unaryTape j := by
    rw [← M.evalSteps_eq_evalSteps_time_of_haltsInStepsOnBlank hk, htape]
  have hfalse := M.evalSteps_blank_tape_eq_false_of_ge M.time le_rfl
  rw [htime, unaryTape_eq_false_iff] at hfalse
  exact hfalse

/-- If $M$ is in the halting state after $k$ steps on $\widehat{0}$ with unary tape $\widehat{j}$,
then its ones-count score satisfies `M.score = j`. -/
theorem score_eq_of_haltsInStepsOnBlank_unaryTape {M : FinitaryTM n} {k j : ℕ}
    (hk : M.HaltsInStepsOnBlank k) (htape : (M.evalSteps k (unaryTape 0)).tape = unaryTape j) :
    M.score = j := by
  have hhalt : M.HaltsOnBlank := ⟨k, hk⟩
  have htime : (M.evalSteps M.time (unaryTape 0)).tape = unaryTape j := by
    rw [← M.evalSteps_eq_evalSteps_time_of_haltsInStepsOnBlank hk, htape]
  rw [M.score_eq_card_filter_of_le hhalt le_rfl, htime]
  exact card_filter_unaryTape_eq j M.time (M.le_time_of_haltsInStepsOnBlank_unaryTape hk htape)

/-- If $M$ is in the halting state after $k$ steps on $\widehat{0}$ with unary tape $\widehat{j}$,
then its unary score satisfies `M.unaryScore = j`. -/
theorem unaryScore_eq_of_haltsInStepsOnBlank_unaryTape {M : FinitaryTM n} {k j : ℕ}
    (hk : M.HaltsInStepsOnBlank k) (htape : (M.evalSteps k (unaryTape 0)).tape = unaryTape j) :
    M.unaryScore = j := by
  have hu : M.HaltsOnBlankWithUnary := ⟨k, j, hk, htape⟩
  rw [unaryScore_of_haltsOnBlankWithUnary hu]
  have hspec := Classical.choose_spec (Classical.choose_spec hu)
  have heq : (M.evalSteps (Classical.choose hu) (unaryTape 0)).tape =
      (M.evalSteps k (unaryTape 0)).tape := by
    rw [M.evalSteps_eq_evalSteps_time_of_haltsInStepsOnBlank hspec.1,
      M.evalSteps_eq_evalSteps_time_of_haltsInStepsOnBlank hk]
  rw [hspec.2, htape, unaryTape_inj] at heq
  exact heq

/-- For every finitary Turing machine $M$, its unary score is at most its ones-count score:
$\sigma_{\mathrm{unary}}(M) \le \sigma(M)$. -/
theorem unaryScore_le_score (M : FinitaryTM n) : M.unaryScore ≤ M.score := by
  by_cases hu : M.HaltsOnBlankWithUnary
  · rcases hu with ⟨k, j, hk, htape⟩
    rw [M.unaryScore_eq_of_haltsInStepsOnBlank_unaryTape hk htape,
      M.score_eq_of_haltsInStepsOnBlank_unaryTape hk htape]
  · rw [unaryScore_of_not_haltsOnBlankWithUnary hu]
    exact Nat.zero_le _

/-- For every finitary Turing machine $M$, its unary score is at most its blank halting time:
$\sigma_{\mathrm{unary}}(M) \le \tau(M)$. -/
theorem unaryScore_le_time (M : FinitaryTM n) : M.unaryScore ≤ M.time :=
  M.unaryScore_le_score.trans M.score_le_time

end BlankScores

section BlankPadding

variable {m n : ℕ}

/-- State padding preserves halting in $k$ steps on blank input. -/
@[grind =]
theorem haltsInStepsOnBlank_castLE_iff (h : m ≤ n) (M : FinitaryTM m) (k : ℕ) :
    (M.castLE h).HaltsInStepsOnBlank k ↔ M.HaltsInStepsOnBlank k := by
  simp

/-- State padding preserves eventual halting on blank input. -/
@[grind =]
theorem haltsOnBlank_castLE_iff (h : m ≤ n) (M : FinitaryTM m) :
    (M.castLE h).HaltsOnBlank ↔ M.HaltsOnBlank := by
  simp

/-- State padding preserves halting with unary output on blank input. -/
@[grind =]
theorem haltsOnBlankWithUnary_castLE_iff (h : m ≤ n) (M : FinitaryTM m) :
    (M.castLE h).HaltsOnBlankWithUnary ↔ M.HaltsOnBlankWithUnary := by
  simp

/-- State padding preserves the blank halting time `FinitaryTM.time`. -/
@[simp, grind =]
theorem time_castLE (h : m ≤ n) (M : FinitaryTM m) :
    (M.castLE h).time = M.time :=
  M.evalTime_castLE h (unaryTape 0)

/-- State padding preserves the blank-input ones-count `FinitaryTM.score`. -/
@[simp, grind =]
theorem score_castLE (h : m ≤ n) (M : FinitaryTM m) :
    (M.castLE h).score = M.score := by
  classical
  dsimp [score]
  simp only [haltsOnBlank_castLE_iff, time_castLE, evalSteps_castLE]

/-- State padding preserves the blank-input `FinitaryTM.unaryScore`. -/
@[simp, grind =]
theorem unaryScore_castLE (h : m ≤ n) (M : FinitaryTM m) :
    (M.castLE h).unaryScore = M.unaryScore := by
  by_cases hu : M.HaltsOnBlankWithUnary
  · rcases hu with ⟨k, j, hk, htape⟩
    have hk' : (M.castLE h).HaltsInStepsOnBlank k :=
      (haltsInStepsOnBlank_castLE_iff h M k).mpr hk
    have htape' : ((M.castLE h).evalSteps k (unaryTape 0)).tape = unaryTape j := by
      simpa using htape
    rw [(M.castLE h).unaryScore_eq_of_haltsInStepsOnBlank_unaryTape hk' htape',
      M.unaryScore_eq_of_haltsInStepsOnBlank_unaryTape hk htape]
  · have hu' : ¬ (M.castLE h).HaltsOnBlankWithUnary :=
      mt (haltsOnBlankWithUnary_castLE_iff h M).mp hu
    rw [unaryScore_of_not_haltsOnBlankWithUnary hu', unaryScore_of_not_haltsOnBlankWithUnary hu]

end BlankPadding

end FinitaryTM

section WitnessMachines

/-- Explicit $n$-work-state finitary Turing machine $W_n$ that starts in `FinitaryTMState.work` $0$
when $n > 0$ (and `FinitaryTMState.halt` when $n = 0$), writes `true` across cells
$0, \dots, n - 1$ while moving right, and enters `FinitaryTMState.halt` at step $n$ with unary
output tape $\widehat{n}$. -/
def finitaryWriteUnaryTM (n : ℕ) : FinitaryTM n where
  initState := if h : 0 < n then .work ⟨0, h⟩ else .halt
  trans i _ :=
    if h : i.val + 1 < n then
      (.work ⟨i.val + 1, h⟩, true, .right)
    else
      (.halt, true, .right)

/-- Definitional equality for `finitaryWriteUnaryTM`. -/
lemma finitaryWriteUnaryTM_def (n : ℕ) :
    finitaryWriteUnaryTM n =
      { initState := if h : 0 < n then .work ⟨0, h⟩ else .halt
        trans := fun i _ ↦
          if h : i.val + 1 < n then
            (.work ⟨i.val + 1, h⟩, true, .right)
          else
            (.halt, true, .right) } :=
  rfl

/-- Initial control state of `finitaryWriteUnaryTM n`. -/
@[simp, grind =]
lemma finitaryWriteUnaryTM_initState (n : ℕ) :
    (finitaryWriteUnaryTM n).initState = if h : 0 < n then .work ⟨0, h⟩ else .halt :=
  rfl

/-- Transition table evaluation of `finitaryWriteUnaryTM n`. -/
@[simp, grind =]
lemma finitaryWriteUnaryTM_trans (n : ℕ) (i : Fin n) (b : Bool) :
    (finitaryWriteUnaryTM n).trans i b =
      if h : i.val + 1 < n then
        (.work ⟨i.val + 1, h⟩, true, .right)
      else
        (.halt, true, .right) :=
  rfl

/-- Trajectory of `finitaryWriteUnaryTM n` on blank input for steps $k \le n$: at step $k < n$ the
machine is in working state $k$ at head $k$ with tape $\widehat{k}$, and at step $n$ it is in
`FinitaryTMState.halt` at head $n$ with tape $\widehat{n}$. -/
theorem finitaryWriteUnaryTM_evalSteps_of_le (n k : ℕ) (hk : k ≤ n) :
    (finitaryWriteUnaryTM n).evalSteps k (unaryTape 0) =
      ⟨if h : k < n then .work ⟨k, h⟩ else .halt, k, unaryTape k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hklt : k < n := Nat.lt_of_succ_le hk
    rw [FinitaryTM.evalSteps_succ, ih hklt.le]
    simp only [hklt, ↓reduceDIte, FinitaryTM.step_work, finitaryWriteUnaryTM_trans]
    split_ifs with hnext <;> simp

/-- At step $n$, `finitaryWriteUnaryTM n` halts at head $n$ with unary tape $\widehat{n}$. -/
@[simp, grind =]
theorem finitaryWriteUnaryTM_evalSteps_n (n : ℕ) :
    (finitaryWriteUnaryTM n).evalSteps n (unaryTape 0) = ⟨.halt, n, unaryTape n⟩ := by
  simpa using finitaryWriteUnaryTM_evalSteps_of_le n n le_rfl

/-- The unary writer `finitaryWriteUnaryTM n` halts in $n$ steps on blank input. -/
theorem finitaryWriteUnaryTM_haltsInStepsOnBlank (n : ℕ) :
    (finitaryWriteUnaryTM n).HaltsInStepsOnBlank n := by
  simp

/-- For every $k < n$, `finitaryWriteUnaryTM n` has not yet halted at step $k$ on blank input. -/
theorem finitaryWriteUnaryTM_not_haltsInStepsOnBlank_of_lt {n k : ℕ} (hk : k < n) :
    ¬ (finitaryWriteUnaryTM n).HaltsInStepsOnBlank k := by
  rw [FinitaryTM.haltsInStepsOnBlank_iff, finitaryWriteUnaryTM_evalSteps_of_le n k hk.le]
  simp [hk]

/-- The unary writer `finitaryWriteUnaryTM n` halts on blank input with unary output. -/
theorem finitaryWriteUnaryTM_haltsOnBlankWithUnary (n : ℕ) :
    (finitaryWriteUnaryTM n).HaltsOnBlankWithUnary :=
  ⟨n, n, finitaryWriteUnaryTM_haltsInStepsOnBlank n, by simp⟩

/-- The unary writer `finitaryWriteUnaryTM n` halts on blank input. -/
theorem finitaryWriteUnaryTM_haltsOnBlank (n : ℕ) :
    (finitaryWriteUnaryTM n).HaltsOnBlank :=
  (finitaryWriteUnaryTM_haltsOnBlankWithUnary n).haltsOnBlank

/-- The blank halting time of `finitaryWriteUnaryTM n` is $n$. -/
@[simp, grind =]
theorem finitaryWriteUnaryTM_time (n : ℕ) :
    (finitaryWriteUnaryTM n).time = n :=
  FinitaryTM.time_eq_of_first_halt (finitaryWriteUnaryTM_haltsInStepsOnBlank n)
    fun _ hj ↦ finitaryWriteUnaryTM_not_haltsInStepsOnBlank_of_lt hj

/-- The blank-input ones-count score of `finitaryWriteUnaryTM n` is $n$. -/
@[simp, grind =]
theorem finitaryWriteUnaryTM_score (n : ℕ) :
    (finitaryWriteUnaryTM n).score = n :=
  FinitaryTM.score_eq_of_haltsInStepsOnBlank_unaryTape
    (finitaryWriteUnaryTM_haltsInStepsOnBlank n) (by simp)

/-- The blank-input unary score of `finitaryWriteUnaryTM n` is $n$. -/
@[simp, grind =]
theorem finitaryWriteUnaryTM_unaryScore (n : ℕ) :
    (finitaryWriteUnaryTM n).unaryScore = n :=
  FinitaryTM.unaryScore_eq_of_haltsInStepsOnBlank_unaryTape
    (finitaryWriteUnaryTM_haltsInStepsOnBlank n) (by simp)

/-- The immediate halting machine `finitaryHaltTM n` has blank halting time $0$. -/
@[simp, grind =]
theorem finitaryHaltTM_time (n : ℕ) :
    (finitaryHaltTM n).time = 0 := by
  rw [FinitaryTM.time_def, finitaryHaltTM_evalTime]

/-- The immediate halting machine `finitaryHaltTM n` has blank-input ones-count score $0$. -/
@[simp, grind =]
theorem finitaryHaltTM_score (n : ℕ) :
    (finitaryHaltTM n).score = 0 :=
  (finitaryHaltTM n).score_eq_of_haltsInStepsOnBlank_unaryTape
    (((finitaryHaltTM n).haltsInStepsOnBlank_iff_haltsInSteps 0).mpr
      (finitaryHaltTM_haltsInSteps_zero n (unaryTape 0)))
    (congrArg OneTapeTMConfig.tape (finitaryHaltTM_evalSteps n 0 (unaryTape 0)))

/-- The immediate halting machine `finitaryHaltTM n` has blank-input unary score $0$. -/
@[simp, grind =]
theorem finitaryHaltTM_unaryScore (n : ℕ) :
    (finitaryHaltTM n).unaryScore = 0 :=
  (finitaryHaltTM n).unaryScore_eq_of_haltsInStepsOnBlank_unaryTape
    (((finitaryHaltTM n).haltsInStepsOnBlank_iff_haltsInSteps 0).mpr
      (finitaryHaltTM_haltsInSteps_zero n (unaryTape 0)))
    (congrArg OneTapeTMConfig.tape (finitaryHaltTM_evalSteps n 0 (unaryTape 0)))

/-- At every step $k \in \mathbb{N}$, `finitaryLoopTM` on blank input remains at configuration
`(work 0, 0, unaryTape 0)`. -/
@[simp, grind =]
theorem finitaryLoopTM_evalSteps (k : ℕ) :
    finitaryLoopTM.evalSteps k (unaryTape 0) = ⟨.work ⟨0, Nat.zero_lt_one⟩, 0, unaryTape 0⟩ :=
  finitaryLoopTM_evalSteps_of_zero_eq_false k (by simp)

/-- The $1$-state loop machine `finitaryLoopTM` never halts on blank input. -/
theorem not_haltsOnBlank_finitaryLoopTM : ¬ finitaryLoopTM.HaltsOnBlank :=
  mt finitaryLoopTM.haltsOnBlank_iff_halts.mp (not_halts_finitaryLoopTM (unaryTape 0))

/-- The $1$-state loop machine `finitaryLoopTM` never halts on blank input with unary output. -/
theorem not_haltsOnBlankWithUnary_finitaryLoopTM : ¬ finitaryLoopTM.HaltsOnBlankWithUnary :=
  fun h ↦ not_haltsOnBlank_finitaryLoopTM h.haltsOnBlank

/-- The blank halting time of `finitaryLoopTM` is $0$. -/
@[simp, grind =]
theorem finitaryLoopTM_time : finitaryLoopTM.time = 0 :=
  finitaryLoopTM.time_of_not_haltsOnBlank not_haltsOnBlank_finitaryLoopTM

/-- The blank-input ones-count score of `finitaryLoopTM` is $0$. -/
@[simp, grind =]
theorem finitaryLoopTM_score : finitaryLoopTM.score = 0 :=
  finitaryLoopTM.score_of_not_haltsOnBlank not_haltsOnBlank_finitaryLoopTM

/-- The blank-input unary score of `finitaryLoopTM` is $0$. -/
@[simp, grind =]
theorem finitaryLoopTM_unaryScore : finitaryLoopTM.unaryScore = 0 :=
  finitaryLoopTM.unaryScore_of_not_haltsOnBlankWithUnary not_haltsOnBlankWithUnary_finitaryLoopTM

/-- Non-vacuity witness on the nontrivial carrier `FinitaryTM 1`: there exists a $1$-state finitary
Turing machine that halts on blank input. -/
theorem exists_haltsOnBlank : ∃ M : FinitaryTM 1, M.HaltsOnBlank :=
  ⟨finitaryWriteUnaryTM 1, finitaryWriteUnaryTM_haltsOnBlank 1⟩

/-- Non-vacuity witness on the nontrivial carrier `FinitaryTM 1`: there exists a $1$-state finitary
Turing machine that halts on blank input with unary output. -/
theorem exists_haltsOnBlankWithUnary : ∃ M : FinitaryTM 1, M.HaltsOnBlankWithUnary :=
  ⟨finitaryWriteUnaryTM 1, finitaryWriteUnaryTM_haltsOnBlankWithUnary 1⟩

/-- Non-tautology witness on the nontrivial carrier `FinitaryTM 1`: there exists a $1$-state
finitary Turing machine that does not halt on blank input. -/
theorem exists_not_haltsOnBlank : ∃ M : FinitaryTM 1, ¬ M.HaltsOnBlank :=
  ⟨finitaryLoopTM, not_haltsOnBlank_finitaryLoopTM⟩

/-- Non-tautology witness on the nontrivial carrier `FinitaryTM 1`: there exists a $1$-state
finitary Turing machine that does not halt on blank input with unary output. -/
theorem exists_not_haltsOnBlankWithUnary : ∃ M : FinitaryTM 1, ¬ M.HaltsOnBlankWithUnary :=
  ⟨finitaryLoopTM, not_haltsOnBlankWithUnary_finitaryLoopTM⟩

/-- For every $n \ge 1$, the nontrivial carrier `FinitaryTM n` contains a machine (namely
`finitaryLoopTM.castLE hn`) that does not halt on blank input. -/
theorem exists_not_haltsOnBlank_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ M : FinitaryTM n, ¬ M.HaltsOnBlank :=
  ⟨finitaryLoopTM.castLE hn,
    mt (FinitaryTM.haltsOnBlank_castLE_iff hn finitaryLoopTM).mp
      not_haltsOnBlank_finitaryLoopTM⟩

/-- For every $n \ge 1$, the nontrivial carrier `FinitaryTM n` contains a machine (namely
`finitaryLoopTM.castLE hn`) that does not halt on blank input with unary output. -/
theorem exists_not_haltsOnBlankWithUnary_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ M : FinitaryTM n, ¬ M.HaltsOnBlankWithUnary :=
  ⟨finitaryLoopTM.castLE hn,
    mt (FinitaryTM.haltsOnBlankWithUnary_castLE_iff hn finitaryLoopTM).mp
      not_haltsOnBlankWithUnary_finitaryLoopTM⟩

end WitnessMachines

section BusyBeaverFunctions

private lemma eq_finitaryHaltTM_zero (M : FinitaryTM 0) : M = finitaryHaltTM 0 := by
  rw [finitaryHaltTM_def]
  ext : 1
  · cases M.initState with
    | halt => rfl
    | work i => exact Fin.elim0 i
  · funext i
    exact Fin.elim0 i

/-- Radó's classical Busy Beaver ones-count function
$\Sigma(n) := \max_{M \in \mathcal{M}_n} \sigma(M)$ over the nonempty finite set `FinitaryTM n`. -/
noncomputable def finitaryBusyBeaverSigma (n : ℕ) : ℕ :=
  (Finset.univ : Finset (FinitaryTM n)).sup FinitaryTM.score

/-- Definitional equality for `finitaryBusyBeaverSigma`. -/
lemma finitaryBusyBeaverSigma_def (n : ℕ) :
    finitaryBusyBeaverSigma n = (Finset.univ : Finset (FinitaryTM n)).sup FinitaryTM.score :=
  rfl

/-- Radó's classical Busy Beaver shift (halting-time) function
$S(n) := \max_{M \in \mathcal{M}_n} \tau(M)$ over the nonempty finite set `FinitaryTM n`. -/
noncomputable def finitaryBusyBeaverShift (n : ℕ) : ℕ :=
  (Finset.univ : Finset (FinitaryTM n)).sup FinitaryTM.time

/-- Definitional equality for `finitaryBusyBeaverShift`. -/
lemma finitaryBusyBeaverShift_def (n : ℕ) :
    finitaryBusyBeaverShift n = (Finset.univ : Finset (FinitaryTM n)).sup FinitaryTM.time :=
  rfl

/-- Unary-output Busy Beaver function
$\Sigma_{\mathrm{unary}}(n) := \max_{M \in \mathcal{M}_n} \sigma_{\mathrm{unary}}(M)$ over the
nonempty finite set `FinitaryTM n`. -/
noncomputable def unaryFinitaryBusyBeaverSigma (n : ℕ) : ℕ :=
  (Finset.univ : Finset (FinitaryTM n)).sup FinitaryTM.unaryScore

/-- Definitional equality for `unaryFinitaryBusyBeaverSigma`. -/
lemma unaryFinitaryBusyBeaverSigma_def (n : ℕ) :
    unaryFinitaryBusyBeaverSigma n =
      (Finset.univ : Finset (FinitaryTM n)).sup FinitaryTM.unaryScore :=
  rfl

/-- At $0$ working states, Radó's ones-count Busy Beaver value $\Sigma(0)$ equals $0$. -/
@[simp, grind =]
theorem finitaryBusyBeaverSigma_zero : finitaryBusyBeaverSigma 0 = 0 :=
  Nat.eq_zero_of_le_zero <| Finset.sup_le fun M _ ↦ by
    rw [eq_finitaryHaltTM_zero M, finitaryHaltTM_score]

/-- At $0$ working states, Radó's shift Busy Beaver value $S(0)$ equals $0$. -/
@[simp, grind =]
theorem finitaryBusyBeaverShift_zero : finitaryBusyBeaverShift 0 = 0 :=
  Nat.eq_zero_of_le_zero <| Finset.sup_le fun M _ ↦ by
    rw [eq_finitaryHaltTM_zero M, finitaryHaltTM_time]

/-- At $0$ working states, the unary Busy Beaver value $\Sigma_{\mathrm{unary}}(0)$ equals $0$. -/
@[simp, grind =]
theorem unaryFinitaryBusyBeaverSigma_zero : unaryFinitaryBusyBeaverSigma 0 = 0 :=
  Nat.eq_zero_of_le_zero <| Finset.sup_le fun M _ ↦ by
    rw [eq_finitaryHaltTM_zero M, finitaryHaltTM_unaryScore]

/-- For every $n \in \mathbb{N}$, some $n$-state machine attains $\Sigma(n)$. -/
theorem exists_score_eq_finitaryBusyBeaverSigma (n : ℕ) :
    ∃ M : FinitaryTM n, M.score = finitaryBusyBeaverSigma n := by
  obtain ⟨M, -, hM⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty FinitaryTM.score
  exact ⟨M, hM.symm⟩

/-- For every $n \in \mathbb{N}$, some $n$-state machine attains $S(n)$. -/
theorem exists_time_eq_finitaryBusyBeaverShift (n : ℕ) :
    ∃ M : FinitaryTM n, M.time = finitaryBusyBeaverShift n := by
  obtain ⟨M, -, hM⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty FinitaryTM.time
  exact ⟨M, hM.symm⟩

/-- For every $n \in \mathbb{N}$, some $n$-state machine attains $\Sigma_{\mathrm{unary}}(n)$. -/
theorem exists_unaryScore_eq_unaryFinitaryBusyBeaverSigma (n : ℕ) :
    ∃ M : FinitaryTM n, M.unaryScore = unaryFinitaryBusyBeaverSigma n := by
  obtain ⟨M, -, hM⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty FinitaryTM.unaryScore
  exact ⟨M, hM.symm⟩

/-- Every $n$-state machine has ones-count score bounded above by $\Sigma(n)$. -/
theorem score_le_finitaryBusyBeaverSigma {n : ℕ} (M : FinitaryTM n) :
    M.score ≤ finitaryBusyBeaverSigma n :=
  Finset.le_sup (Finset.mem_univ M)

/-- Every $n$-state machine has blank halting time bounded above by $S(n)$. -/
theorem time_le_finitaryBusyBeaverShift {n : ℕ} (M : FinitaryTM n) :
    M.time ≤ finitaryBusyBeaverShift n :=
  Finset.le_sup (Finset.mem_univ M)

/-- Every $n$-state machine has unary score bounded above by $\Sigma_{\mathrm{unary}}(n)$. -/
theorem unaryScore_le_unaryFinitaryBusyBeaverSigma {n : ℕ} (M : FinitaryTM n) :
    M.unaryScore ≤ unaryFinitaryBusyBeaverSigma n :=
  Finset.le_sup (Finset.mem_univ M)

/-- For every $n \in \mathbb{N}$, $\Sigma_{\mathrm{unary}}(n) \le \Sigma(n)$. -/
theorem unaryFinitaryBusyBeaverSigma_le_finitaryBusyBeaverSigma (n : ℕ) :
    unaryFinitaryBusyBeaverSigma n ≤ finitaryBusyBeaverSigma n :=
  Finset.sup_mono_fun fun M _ ↦ M.unaryScore_le_score

/-- For every $n \in \mathbb{N}$, $\Sigma(n) \le S(n)$. -/
theorem finitaryBusyBeaverSigma_le_finitaryBusyBeaverShift (n : ℕ) :
    finitaryBusyBeaverSigma n ≤ finitaryBusyBeaverShift n :=
  Finset.sup_mono_fun fun M _ ↦ M.score_le_time

/-- Linear lower bound $n \le \Sigma_{\mathrm{unary}}(n)$, witnessed by `finitaryWriteUnaryTM n`. -/
theorem le_unaryFinitaryBusyBeaverSigma (n : ℕ) :
    n ≤ unaryFinitaryBusyBeaverSigma n := by
  simpa using unaryScore_le_unaryFinitaryBusyBeaverSigma (finitaryWriteUnaryTM n)

/-- Linear lower bound $n \le \Sigma(n)$. -/
theorem le_finitaryBusyBeaverSigma (n : ℕ) :
    n ≤ finitaryBusyBeaverSigma n :=
  (le_unaryFinitaryBusyBeaverSigma n).trans
    (unaryFinitaryBusyBeaverSigma_le_finitaryBusyBeaverSigma n)

/-- Linear lower bound $n \le S(n)$. -/
theorem le_finitaryBusyBeaverShift (n : ℕ) :
    n ≤ finitaryBusyBeaverShift n :=
  (le_finitaryBusyBeaverSigma n).trans
    (finitaryBusyBeaverSigma_le_finitaryBusyBeaverShift n)

/-- Radó's Busy Beaver ones-count function $\Sigma$ is monotone. -/
theorem finitaryBusyBeaverSigma_mono : Monotone finitaryBusyBeaverSigma :=
  fun _ _ hmn ↦ Finset.sup_le fun M _ ↦
    (M.score_castLE hmn).symm.trans_le (score_le_finitaryBusyBeaverSigma (M.castLE hmn))

/-- Radó's Busy Beaver shift function $S$ is monotone. -/
theorem finitaryBusyBeaverShift_mono : Monotone finitaryBusyBeaverShift :=
  fun _ _ hmn ↦ Finset.sup_le fun M _ ↦
    (M.time_castLE hmn).symm.trans_le (time_le_finitaryBusyBeaverShift (M.castLE hmn))

/-- The unary Busy Beaver function $\Sigma_{\mathrm{unary}}$ is monotone. -/
theorem unaryFinitaryBusyBeaverSigma_mono : Monotone unaryFinitaryBusyBeaverSigma :=
  fun _ _ hmn ↦ Finset.sup_le fun M _ ↦
    (M.unaryScore_castLE hmn).symm.trans_le
      (unaryScore_le_unaryFinitaryBusyBeaverSigma (M.castLE hmn))

end BusyBeaverFunctions
