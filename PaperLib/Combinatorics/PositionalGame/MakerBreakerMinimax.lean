module

public import PaperLib.Combinatorics.PositionalGame.PassMakerBreaker

/-!
# Recursive Minimax Objective Values for Terminal Maker–Breaker Games

Recursive integer minimax objective values for standard and pass-once terminal-evaluation
Maker–Breaker positional games played on a finite board $B \subseteq X$ with an arbitrary integer
terminal payoff $\mathrm{cost} \colon \mathcal{P}_{\mathrm{fin}}(X) \to \mathbb{Z}$ minimized by
Maker and maximized by Breaker.

## Main declarations

- `Combinatorics.terminalMbMinimaxVal`, `Combinatorics.terminalMbMinimaxPassFrom`,
  `Combinatorics.terminalMbMinimaxPassVal`: recursive integer minimax objective values for the
  standard and pass-once terminal Maker–Breaker games.
- `Combinatorics.terminalMbMinimaxVal_terminal`, `Combinatorics.terminalMbMinimaxVal_true_step`,
  `Combinatorics.terminalMbMinimaxVal_false_step`,
  `Combinatorics.terminalMbMinimaxPassFrom_terminal`,
  `Combinatorics.terminalMbMinimaxPassFrom_true_step`,
  `Combinatorics.terminalMbMinimaxPassFrom_false_false_step`,
  `Combinatorics.terminalMbMinimaxPassFrom_false_true_step`,
  `Combinatorics.terminalMbMinimaxPassVal_def`, `Combinatorics.terminalMbMinimaxPassVal_empty`,
  `Combinatorics.terminalMbMinimaxPassVal_nonempty`: `@[simp, grind =]` recursive unfolding API.
- `Combinatorics.terminalMbMinimaxVal_le_iff`,
  `Combinatorics.terminalMbMinimaxVal_true_empty_le_iff`,
  `Combinatorics.terminalMbMinimaxVal_false_empty_le_iff`,
  `Combinatorics.terminalMbMinimaxPassFrom_le_iff`,
  `Combinatorics.terminalMbMinimaxPassVal_le_iff`: exact threshold equivalences reducing
  minimax values to terminal Maker–Breaker winning predicates.
- `Combinatorics.terminalMbMinimaxVal_mono`, `Combinatorics.terminalMbMinimaxPassVal_mono`,
  `Combinatorics.terminalMbMinimaxVal_false_le_terminalMbMinimaxPassVal`,
  `Combinatorics.terminalMbMinimaxVal_map_of_subset`,
  `Combinatorics.terminalMbMinimaxPassVal_map_of_subset`, `Combinatorics.terminalMbMinimaxVal_map`,
  `Combinatorics.terminalMbMinimaxPassVal_map`: payoff monotonicity, pass-once monotonicity, and
  embedding/bijection equivariance.
- `Combinatorics.terminalMbMinimaxVal_fin3_true_empty`,
  `Combinatorics.terminalMbMinimaxVal_fin3_false_empty`,
  `Combinatorics.terminalMbMinimaxPassVal_fin3`,
  `Combinatorics.exists_terminalMbMinimaxVal_false_lt_pass_fin3`: exact `Fin 3` evaluations and
  strict separation between standard and pass-once Breaker-starts minimax values.

## References

* Elliot Krop, Aryan Mittal, Michael C. Wigal, *The Cordiality Game and the Game Cordiality
  Number*, arXiv:2403.18060 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

section Minimax
variable {X : Type*} [DecidableEq X]

private lemma minimax_card_left_lt {B A C : Finset X} {m : X} (hm : m ∈ B \ (A ∪ C)) :
    (B \ (insert m A ∪ C)).card < (B \ (A ∪ C)).card := by
  have hSub : B \ (insert m A ∪ C) ⊂ B \ (A ∪ C) := by
    refine ⟨fun x hx ↦ ?_, fun hEq ↦ ?_⟩
    · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hx ⊢
      exact ⟨hx.1, fun h ↦ hx.2 (h.elim (Or.inl ∘ Or.inr) Or.inr)⟩
    · have hm' := hEq hm
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hm'
      exact hm'.2 (Or.inl (Or.inl True.intro))
  exact Finset.card_lt_card hSub

private lemma minimax_card_right_lt {B A C : Finset X} {r : X} (hr : r ∈ B \ (A ∪ C)) :
    (B \ (A ∪ insert r C)).card < (B \ (A ∪ C)).card := by
  have hSub : B \ (A ∪ insert r C) ⊂ B \ (A ∪ C) := by
    refine ⟨fun x hx ↦ ?_, fun hEq ↦ ?_⟩
    · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hx ⊢
      exact ⟨hx.1, fun h ↦ hx.2 (h.elim Or.inl (Or.inr ∘ Or.inr))⟩
    · have hr' := hEq hr
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hr'
      exact hr'.2 (Or.inr (Or.inl True.intro))
  exact Finset.card_lt_card hSub

/-- Standard recursive minimax value of the terminal Maker–Breaker game on `(B, cost)` (Maker
minimizes, Breaker maximizes) from `(makerTurn, A, C)`. -/
def terminalMbMinimaxVal (B : Finset X) (cost : Finset X → ℤ) (makerTurn : Bool)
    (A C : Finset X) : ℤ :=
  if h : (B \ (A ∪ C)).Nonempty then
    match makerTurn with
    | true => (B \ (A ∪ C)).inf' h fun m ↦
        if _hm : m ∈ B \ (A ∪ C) then
          terminalMbMinimaxVal B cost false (insert m A) C
        else 0
    | false => (B \ (A ∪ C)).sup' h fun r ↦
        if _hr : r ∈ B \ (A ∪ C) then
          terminalMbMinimaxVal B cost true A (insert r C)
        else 0
  else cost A
termination_by (B \ (A ∪ C)).card
decreasing_by
  · exact minimax_card_left_lt _hm
  · exact minimax_card_right_lt _hr

/-- Terminal evaluation of `Combinatorics.terminalMbMinimaxVal`. -/
@[simp, grind =] lemma terminalMbMinimaxVal_terminal (B : Finset X) (cost : Finset X → ℤ)
    (makerTurn : Bool) {A C : Finset X} (hEnd : B \ (A ∪ C) = ∅) :
    terminalMbMinimaxVal B cost makerTurn A C = cost A := by
  rw [terminalMbMinimaxVal, dite_eq_right (by simp [hEnd])]

/-- Maker's turn recurrence for `Combinatorics.terminalMbMinimaxVal`. -/
@[simp, grind =] lemma terminalMbMinimaxVal_true_step (B : Finset X) (cost : Finset X → ℤ)
    {A C : Finset X} (hne : (B \ (A ∪ C)).Nonempty) :
    terminalMbMinimaxVal B cost true A C =
      (B \ (A ∪ C)).inf' hne fun m ↦ terminalMbMinimaxVal B cost false (insert m A) C := by
  rw [terminalMbMinimaxVal, dite_eq_left hne]
  exact Finset.inf'_congr hne rfl fun m hm ↦ dite_eq_left hm

/-- Breaker's turn recurrence for `Combinatorics.terminalMbMinimaxVal`. -/
@[simp, grind =] lemma terminalMbMinimaxVal_false_step (B : Finset X) (cost : Finset X → ℤ)
    {A C : Finset X} (hne : (B \ (A ∪ C)).Nonempty) :
    terminalMbMinimaxVal B cost false A C =
      (B \ (A ∪ C)).sup' hne fun r ↦ terminalMbMinimaxVal B cost true A (insert r C) := by
  rw [terminalMbMinimaxVal, dite_eq_left hne]
  exact Finset.sup'_congr hne rfl fun r hr ↦ dite_eq_left hr

/-- Pass-once recursive minimax value on `(B, cost)` from `(makerTurn, canPass, A, C)`. -/
def terminalMbMinimaxPassFrom (B : Finset X) (cost : Finset X → ℤ) (makerTurn canPass : Bool)
    (A C : Finset X) : ℤ :=
  if h : (B \ (A ∪ C)).Nonempty then
    match makerTurn, canPass with
    | true, cp => (B \ (A ∪ C)).inf' h fun m ↦
        if _hm : m ∈ B \ (A ∪ C) then
          terminalMbMinimaxPassFrom B cost false cp (insert m A) C
        else 0
    | false, false => (B \ (A ∪ C)).sup' h fun r ↦
        if _hr : r ∈ B \ (A ∪ C) then
          terminalMbMinimaxPassFrom B cost true false A (insert r C)
        else 0
    | false, true =>
      max (terminalMbMinimaxPassFrom B cost true false A C)
        ((B \ (A ∪ C)).sup' h fun r ↦
          if _hr : r ∈ B \ (A ∪ C) then
            terminalMbMinimaxPassFrom B cost true true A (insert r C)
          else 0)
  else cost A
termination_by 2 * (B \ (A ∪ C)).card + canPass.toNat
decreasing_by
  · have := minimax_card_left_lt _hm; omega
  · have := minimax_card_right_lt _hr; omega
  · simp
  · have := minimax_card_right_lt _hr; omega

/-- Terminal evaluation of `Combinatorics.terminalMbMinimaxPassFrom`. -/
@[simp, grind =] lemma terminalMbMinimaxPassFrom_terminal (B : Finset X) (cost : Finset X → ℤ)
    (makerTurn canPass : Bool) {A C : Finset X} (hEnd : B \ (A ∪ C) = ∅) :
    terminalMbMinimaxPassFrom B cost makerTurn canPass A C = cost A := by
  rw [terminalMbMinimaxPassFrom, dite_eq_right (by simp [hEnd])]

/-- Maker's turn recurrence for `Combinatorics.terminalMbMinimaxPassFrom`. -/
@[simp, grind =] lemma terminalMbMinimaxPassFrom_true_step (B : Finset X) (cost : Finset X → ℤ)
    (canPass : Bool) {A C : Finset X} (hne : (B \ (A ∪ C)).Nonempty) :
    terminalMbMinimaxPassFrom B cost true canPass A C =
      (B \ (A ∪ C)).inf' hne fun m ↦
        terminalMbMinimaxPassFrom B cost false canPass (insert m A) C := by
  rw [terminalMbMinimaxPassFrom, dite_eq_left hne]
  exact Finset.inf'_congr hne rfl fun m hm ↦ dite_eq_left hm

/-- Breaker's turn recurrence without remaining pass for
`Combinatorics.terminalMbMinimaxPassFrom`. -/
@[simp, grind =] lemma terminalMbMinimaxPassFrom_false_false_step (B : Finset X)
    (cost : Finset X → ℤ) {A C : Finset X} (hne : (B \ (A ∪ C)).Nonempty) :
    terminalMbMinimaxPassFrom B cost false false A C =
      (B \ (A ∪ C)).sup' hne fun r ↦
        terminalMbMinimaxPassFrom B cost true false A (insert r C) := by
  rw [terminalMbMinimaxPassFrom, dite_eq_left hne]
  exact Finset.sup'_congr hne rfl fun r hr ↦ dite_eq_left hr

/-- Breaker's turn recurrence with pass available for `Combinatorics.terminalMbMinimaxPassFrom`. -/
@[simp, grind =] lemma terminalMbMinimaxPassFrom_false_true_step (B : Finset X)
    (cost : Finset X → ℤ) {A C : Finset X} (hne : (B \ (A ∪ C)).Nonempty) :
    terminalMbMinimaxPassFrom B cost false true A C =
      max (terminalMbMinimaxPassFrom B cost true false A C)
        ((B \ (A ∪ C)).sup' hne fun r ↦
          terminalMbMinimaxPassFrom B cost true true A (insert r C)) := by
  rw [terminalMbMinimaxPassFrom, dite_eq_left hne]
  exact congrArg (max _) (Finset.sup'_congr hne rfl fun r hr ↦ dite_eq_left hr)

/-- Initial Breaker-starts pass-once minimax value on `(B, cost)`. -/
def terminalMbMinimaxPassVal (B : Finset X) (cost : Finset X → ℤ) : ℤ :=
  if h : B.Nonempty then
    B.sup' h fun r ↦ terminalMbMinimaxPassFrom B cost true true ∅ {r}
  else cost ∅

/-- Definitional unfolding of `Combinatorics.terminalMbMinimaxPassVal`. -/
lemma terminalMbMinimaxPassVal_def (B : Finset X) (cost : Finset X → ℤ) :
    terminalMbMinimaxPassVal B cost =
      if h : B.Nonempty then B.sup' h fun r ↦ terminalMbMinimaxPassFrom B cost true true ∅ {r}
      else cost ∅ := rfl

/-- Empty-board evaluation of `Combinatorics.terminalMbMinimaxPassVal`. -/
@[simp, grind =] lemma terminalMbMinimaxPassVal_empty (cost : Finset X → ℤ) :
    terminalMbMinimaxPassVal (∅ : Finset X) cost = cost ∅ := by
  rw [terminalMbMinimaxPassVal_def, dite_eq_right (by simp)]

/-- Nonempty-board evaluation of `Combinatorics.terminalMbMinimaxPassVal`. -/
@[simp, grind =] lemma terminalMbMinimaxPassVal_nonempty {B : Finset X} (hB : B.Nonempty)
    (cost : Finset X → ℤ) :
    terminalMbMinimaxPassVal B cost =
      B.sup' hB fun r ↦ terminalMbMinimaxPassFrom B cost true true ∅ {r} := by
  rw [terminalMbMinimaxPassVal_def, dite_eq_left hB]

/-- Exact threshold equivalence for `Combinatorics.terminalMbMinimaxPassFrom`. -/
theorem terminalMbMinimaxPassFrom_le_iff (B : Finset X) (cost : Finset X → ℤ)
    (makerTurn canPass : Bool) (A C : Finset X) (k : ℤ) :
    terminalMbMinimaxPassFrom B cost makerTurn canPass A C ≤ k ↔
      TerminalMakerWinsAnyPassFrom B {S | cost S ≤ k} makerTurn canPass A C := by
  suffices ∀ n : ℕ, ∀ mt cp : Bool, ∀ A C : Finset X,
      2 * (B \ (A ∪ C)).card + cp.toNat = n →
      (terminalMbMinimaxPassFrom B cost mt cp A C ≤ k ↔
        TerminalMakerWinsAnyPassFrom B {S | cost S ≤ k} mt cp A C) from
    this _ makerTurn canPass A C rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro mt cp A C hn
    by_cases hEnd : B \ (A ∪ C) = ∅
    · rw [terminalMbMinimaxPassFrom_terminal B cost mt cp hEnd,
        terminalMakerWinsAnyPassFrom_terminal_iff hEnd, Set.mem_ofPred_eq]
    · have hne : (B \ (A ∪ C)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEnd
      cases mt
      · cases cp
        · rw [terminalMbMinimaxPassFrom_false_false_step B cost hne, Finset.sup'_le_iff,
            terminalMakerWinsAnyPassFrom_false_false_step_iff hne]
          refine forall₂_congr fun r hr ↦ ih _ ?_ true false A (insert r C) rfl
          have := minimax_card_right_lt hr; simp only [Bool.toNat_false] at hn ⊢; omega
        · rw [terminalMbMinimaxPassFrom_false_true_step B cost hne, max_le_iff, Finset.sup'_le_iff,
            terminalMakerWinsAnyPassFrom_false_true_step_iff hne]
          refine and_congr ?_ (forall₂_congr fun r hr ↦ ih _ ?_ true true A (insert r C) rfl)
          · exact ih _ (by simp only [Bool.toNat_true, Bool.toNat_false] at hn ⊢; omega)
              true false A C rfl
          · have := minimax_card_right_lt hr; simp only [Bool.toNat_true] at hn ⊢; omega
      · rw [terminalMbMinimaxPassFrom_true_step B cost cp hne, Finset.inf'_le_iff,
          terminalMakerWinsAnyPassFrom_true_step_iff hne]
        refine exists_congr fun m ↦ and_congr_right fun hm ↦
          ih _ ?_ false cp (insert m A) C rfl
        have := minimax_card_left_lt hm; omega

/-- Exact threshold equivalence for `Combinatorics.terminalMbMinimaxVal`. -/
theorem terminalMbMinimaxVal_le_iff (B : Finset X) (cost : Finset X → ℤ) (makerTurn : Bool)
    (A C : Finset X) (k : ℤ) :
    terminalMbMinimaxVal B cost makerTurn A C ≤ k ↔
      TerminalMakerWinsFrom B {S | cost S ≤ k} makerTurn A C := by
  suffices ∀ n : ℕ, ∀ mt : Bool, ∀ A C : Finset X, (B \ (A ∪ C)).card = n →
      (terminalMbMinimaxVal B cost mt A C ≤ k ↔
        TerminalMakerWinsFrom B {S | cost S ≤ k} mt A C) from
    this _ makerTurn A C rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro mt A C hn
    by_cases hEnd : B \ (A ∪ C) = ∅
    · rw [terminalMbMinimaxVal_terminal B cost mt hEnd,
        terminalMakerWinsFrom_terminal_iff hEnd, Set.mem_ofPred_eq]
    · have hne : (B \ (A ∪ C)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEnd
      cases mt
      · rw [terminalMbMinimaxVal_false_step B cost hne, Finset.sup'_le_iff,
          terminalMakerWinsFrom_false_step_iff hne]
        exact forall₂_congr fun r hr ↦ ih _ (hn ▸ minimax_card_right_lt hr) true A (insert r C) rfl
      · rw [terminalMbMinimaxVal_true_step B cost hne, Finset.inf'_le_iff,
          terminalMakerWinsFrom_true_step_iff hne]
        exact exists_congr fun m ↦ and_congr_right fun hm ↦
          ih _ (hn ▸ minimax_card_left_lt hm) false (insert m A) C rfl

/-- Exact Maker-starts minimax threshold equivalence. -/
theorem terminalMbMinimaxVal_true_empty_le_iff (B : Finset X) (cost : Finset X → ℤ) (k : ℤ) :
    terminalMbMinimaxVal B cost true ∅ ∅ ≤ k ↔ TerminalMakerWins B {A | cost A ≤ k} :=
  terminalMbMinimaxVal_le_iff B cost true ∅ ∅ k

/-- Exact Breaker-starts minimax threshold equivalence. -/
theorem terminalMbMinimaxVal_false_empty_le_iff (B : Finset X) (cost : Finset X → ℤ) (k : ℤ) :
    terminalMbMinimaxVal B cost false ∅ ∅ ≤ k ↔ SecondTerminalMakerWins B {A | cost A ≤ k} :=
  terminalMbMinimaxVal_le_iff B cost false ∅ ∅ k

/-- Exact Breaker-starts pass-once minimax threshold equivalence. -/
theorem terminalMbMinimaxPassVal_le_iff (B : Finset X) (cost : Finset X → ℤ) (k : ℤ) :
    terminalMbMinimaxPassVal B cost ≤ k ↔ SecondTerminalMakerWinsPass B {A | cost A ≤ k} := by
  by_cases hB : B = ∅
  · subst hB; simp
  · have hne : B.Nonempty := Finset.ne_empty_iff_nonempty.mp hB
    rw [terminalMbMinimaxPassVal_nonempty hne, Finset.sup'_le_iff,
      secondTerminalMakerWinsPass_nonempty_iff hne]
    exact forall₂_congr fun r _ ↦ terminalMbMinimaxPassFrom_le_iff B cost true true ∅ {r} k

/-- Pointwise payoff monotonicity for `Combinatorics.terminalMbMinimaxVal`. -/
theorem terminalMbMinimaxVal_mono (B : Finset X) {cost₁ cost₂ : Finset X → ℤ}
    (hLe : ∀ A, cost₁ A ≤ cost₂ A) (makerTurn : Bool) (A C : Finset X) :
    terminalMbMinimaxVal B cost₁ makerTurn A C ≤ terminalMbMinimaxVal B cost₂ makerTurn A C := by
  rw [terminalMbMinimaxVal_le_iff]
  exact ((terminalMbMinimaxVal_le_iff B cost₂ makerTurn A C _).mp le_rfl).mono_family
    fun S hS ↦ (hLe S).trans hS

/-- Pointwise payoff monotonicity for `Combinatorics.terminalMbMinimaxPassVal`. -/
theorem terminalMbMinimaxPassVal_mono (B : Finset X) {cost₁ cost₂ : Finset X → ℤ}
    (hLe : ∀ A, cost₁ A ≤ cost₂ A) :
    terminalMbMinimaxPassVal B cost₁ ≤ terminalMbMinimaxPassVal B cost₂ := by
  rw [terminalMbMinimaxPassVal_le_iff]
  exact ((terminalMbMinimaxPassVal_le_iff B cost₂ _).mp le_rfl).mono_family
    fun S hS ↦ (hLe S).trans hS

/-- Giving Breaker a one-time pass cannot decrease the Breaker-starts minimax value. -/
theorem terminalMbMinimaxVal_false_le_terminalMbMinimaxPassVal (B : Finset X)
    (cost : Finset X → ℤ) :
    terminalMbMinimaxVal B cost false ∅ ∅ ≤ terminalMbMinimaxPassVal B cost := by
  rw [terminalMbMinimaxVal_false_empty_le_iff]
  exact ((terminalMbMinimaxPassVal_le_iff B cost _).mp le_rfl).secondTerminalMakerWins

section MinimaxEquivariance
variable {Y : Type*} [DecidableEq Y]

/-- Embedding invariance of `Combinatorics.terminalMbMinimaxVal` on positions contained in `B`. -/
theorem terminalMbMinimaxVal_map_of_subset (f : X ↪ Y) {B : Finset X}
    {cost : Finset X → ℤ} {cost' : Finset Y → ℤ} (hCost : ∀ S ⊆ B, cost' (S.map f) = cost S)
    (makerTurn : Bool) {A C : Finset X} (hA : A ⊆ B) (hC : C ⊆ B) :
    terminalMbMinimaxVal (B.map f) cost' makerTurn (A.map f) (C.map f) =
      terminalMbMinimaxVal B cost makerTurn A C := by
  apply le_antisymm
  · rw [terminalMbMinimaxVal_le_iff]
    exact (terminalMakerWinsFrom_map_iff_of_subset f
      (ℱ := {S | cost S ≤ terminalMbMinimaxVal B cost makerTurn A C})
      (fun S hS ↦ by simp [hCost S hS]) hA hC).mpr
      ((terminalMbMinimaxVal_le_iff B cost makerTurn A C _).mp le_rfl)
  · rw [terminalMbMinimaxVal_le_iff]
    exact (terminalMakerWinsFrom_map_iff_of_subset f
      (ℱ' := {T | cost' T ≤ terminalMbMinimaxVal (B.map f) cost' makerTurn (A.map f) (C.map f)})
      (fun S hS ↦ by simp [hCost S hS]) hA hC).mp
      ((terminalMbMinimaxVal_le_iff (B.map f) cost' makerTurn (A.map f) (C.map f) _).mp le_rfl)

/-- Embedding invariance of `Combinatorics.terminalMbMinimaxPassVal`. -/
theorem terminalMbMinimaxPassVal_map_of_subset (f : X ↪ Y) {B : Finset X}
    {cost : Finset X → ℤ} {cost' : Finset Y → ℤ} (hCost : ∀ S ⊆ B, cost' (S.map f) = cost S) :
    terminalMbMinimaxPassVal (B.map f) cost' = terminalMbMinimaxPassVal B cost := by
  apply le_antisymm
  · rw [terminalMbMinimaxPassVal_le_iff]
    exact (secondTerminalMakerWinsPass_map_iff_of_subset f
      (ℱ := {S | cost S ≤ terminalMbMinimaxPassVal B cost}) (fun S hS ↦ by simp [hCost S hS])).mpr
      ((terminalMbMinimaxPassVal_le_iff B cost _).mp le_rfl)
  · rw [terminalMbMinimaxPassVal_le_iff]
    exact (secondTerminalMakerWinsPass_map_iff_of_subset f
      (ℱ' := {T | cost' T ≤ terminalMbMinimaxPassVal (B.map f) cost'})
      (fun S hS ↦ by simp [hCost S hS])).mp
      ((terminalMbMinimaxPassVal_le_iff (B.map f) cost' _).mp le_rfl)

/-- Bijection invariance of `Combinatorics.terminalMbMinimaxVal` from the empty board. -/
theorem terminalMbMinimaxVal_map (e : X ≃ Y) {B : Finset X}
    {cost : Finset X → ℤ} {cost' : Finset Y → ℤ}
    (hCost : ∀ S ⊆ B, cost' (S.map e.toEmbedding) = cost S) (makerTurn : Bool) :
    terminalMbMinimaxVal (B.map e.toEmbedding) cost' makerTurn ∅ ∅ =
      terminalMbMinimaxVal B cost makerTurn ∅ ∅ := by
  simpa [Finset.map_empty] using terminalMbMinimaxVal_map_of_subset e.toEmbedding hCost makerTurn
    (Finset.empty_subset B) (Finset.empty_subset B)

/-- Bijection invariance of `Combinatorics.terminalMbMinimaxPassVal`. -/
theorem terminalMbMinimaxPassVal_map (e : X ≃ Y) {B : Finset X} {cost : Finset X → ℤ}
    {cost' : Finset Y → ℤ} (hCost : ∀ S ⊆ B, cost' (S.map e.toEmbedding) = cost S) :
    terminalMbMinimaxPassVal (B.map e.toEmbedding) cost' = terminalMbMinimaxPassVal B cost :=
  terminalMbMinimaxPassVal_map_of_subset e.toEmbedding hCost

end MinimaxEquivariance

end Minimax

/-! ### Benchmark Evaluations on `Fin 3` -/

section Benchmarks

private lemma terminalMbMinimaxVal_const {X : Type*} [DecidableEq X] (B : Finset X) (c : ℤ)
    (makerTurn : Bool) : terminalMbMinimaxVal B (fun _ ↦ c) makerTurn ∅ ∅ = c := by
  apply le_antisymm
  · rw [terminalMbMinimaxVal_le_iff]
    exact TerminalMakerWinsFrom.of_mem (fun _ _ _ h ↦ h) (by simp)
  · by_contra hLt; push Not at hLt
    have hW := (terminalMbMinimaxVal_le_iff B (fun _ ↦ c) makerTurn ∅ ∅ (c - 1)).mp (by omega)
    have hB : TerminalBreakerWinsFrom B {A | c ≤ c - 1} makerTurn ∅ ∅ :=
      terminalBreakerWinsFrom_of_pairing (Finset.empty_subset _) ∅ (by simp) (by simp) (by simp)
        fun W hW _ ↦ by simp only [Set.mem_ofPred_eq] at hW; omega
    exact (terminalBreakerWinsFrom_iff_not_makerWinsFrom _ _ _ _ _).mp hB hW

private def fin3SepCost (A : Finset (Fin 3)) : ℤ := if A = {0, 2} then 2 else 0

/-- Maker-starts evaluation of the separation benchmark on `Fin 3` (`Nontrivial`). -/
theorem terminalMbMinimaxVal_fin3_true_empty :
    terminalMbMinimaxVal (Finset.univ : Finset (Fin 3))
      (fun A ↦ if A = {0, 2} then (2 : ℤ) else 0) true ∅ ∅ = 0 := by
  have h0 : (0 : ℤ) ≤
      terminalMbMinimaxVal (Finset.univ : Finset (Fin 3)) fin3SepCost true ∅ ∅ := by
    rw [← terminalMbMinimaxVal_const (Finset.univ : Finset (Fin 3)) 0 true]
    exact terminalMbMinimaxVal_mono _
      (fun A ↦ by unfold fin3SepCost; split_ifs <;> omega) true ∅ ∅
  have hLe : terminalMbMinimaxVal (Finset.univ : Finset (Fin 3)) fin3SepCost true ∅ ∅ ≤ 0 := by
    rw [terminalMbMinimaxVal_true_empty_le_iff]
    refine TerminalMakerWinsFrom.makerStep (1 : Fin 3) (by simp) ?_
    refine (TerminalMakerWinsFrom.of_mem (ℱ := {A : Finset (Fin 3) | (1 : Fin 3) ∈ A})
      (fun _ _ hSub h ↦ hSub h) (by simp)).mono_family fun A hA ↦ ?_
    have hNe : A ≠ {0, 2} := fun hEq ↦ by subst hEq; simp at hA
    simp [fin3SepCost, hNe]
  exact le_antisymm hLe h0

/-- Breaker-starts evaluation of the separation benchmark on `Fin 3` (`Nontrivial`). -/
theorem terminalMbMinimaxVal_fin3_false_empty :
    terminalMbMinimaxVal (Finset.univ : Finset (Fin 3))
      (fun A ↦ if A = {0, 2} then (2 : ℤ) else 0) false ∅ ∅ = 0 := by
  have h0 : (0 : ℤ) ≤
      terminalMbMinimaxVal (Finset.univ : Finset (Fin 3)) fin3SepCost false ∅ ∅ := by
    rw [← terminalMbMinimaxVal_const (Finset.univ : Finset (Fin 3)) 0 false]
    exact terminalMbMinimaxVal_mono _
      (fun A ↦ by unfold fin3SepCost; split_ifs <;> omega) false ∅ ∅
  have hLe : terminalMbMinimaxVal (Finset.univ : Finset (Fin 3)) fin3SepCost false ∅ ∅ ≤ 0 := by
    rw [terminalMbMinimaxVal_false_empty_le_iff, secondTerminalMakerWins_iff_card]
    refine ((secondTerminalMakerWins_iff_card (Finset.univ : Finset (Fin 3)) Set.univ).mp
      (TerminalMakerWinsFrom.of_mem (fun _ _ _ h ↦ h) trivial)).mono_family ?_
    rintro A ⟨hSub, hCard, -⟩; refine ⟨hSub, hCard, ?_⟩
    have hNe : A ≠ {0, 2} := fun hEq ↦ by subst hEq; exact absurd hCard (by decide)
    simp [fin3SepCost, hNe]
  exact le_antisymm hLe h0

/-- Pass-once Breaker-starts evaluation of the separation benchmark on `Fin 3` (`Nontrivial`). -/
theorem terminalMbMinimaxPassVal_fin3 :
    terminalMbMinimaxPassVal (Finset.univ : Finset (Fin 3))
      (fun A ↦ if A = {0, 2} then (2 : ℤ) else 0) = 2 := by
  have hLe : terminalMbMinimaxPassVal (Finset.univ : Finset (Fin 3)) fin3SepCost ≤ 2 := by
    have hUniv : ∀ n : ℕ, ∀ mt cp : Bool, ∀ A C : Finset (Fin 3),
        2 * ((Finset.univ : Finset (Fin 3)) \ (A ∪ C)).card + cp.toNat = n →
        TerminalMakerWinsAnyPassFrom (Finset.univ : Finset (Fin 3))
          {A | fin3SepCost A ≤ 2} mt cp A C := by
      intro n; induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro mt cp A C hn
        by_cases hEnd : (Finset.univ : Finset (Fin 3)) \ (A ∪ C) = ∅
        · exact TerminalMakerWinsAnyPassFrom.terminal hEnd
            (by simp only [Set.mem_ofPred_eq, fin3SepCost]; split_ifs <;> omega)
        · have hne : ((Finset.univ : Finset (Fin 3)) \ (A ∪ C)).Nonempty :=
            Finset.ne_empty_iff_nonempty.mp hEnd
          cases mt
          · cases cp
            · exact TerminalMakerWinsAnyPassFrom.breakerNoPass hne fun x hx ↦ ih _
                (by have := minimax_card_right_lt hx; simp only [Bool.toNat_false] at hn ⊢; omega)
                true false A (insert x C) rfl
            · exact TerminalMakerWinsAnyPassFrom.breakerCanPass hne
                (ih _ (by simp only [Bool.toNat_true, Bool.toNat_false] at hn ⊢; omega)
                  true false A C rfl) fun x hx ↦ ih _
                (by have := minimax_card_right_lt hx; simp only [Bool.toNat_true] at hn ⊢; omega)
                true true A (insert x C) rfl
          · obtain ⟨m, hm⟩ := hne
            exact TerminalMakerWinsAnyPassFrom.makerStep m hm <|
              ih _ (by have := minimax_card_left_lt hm; omega) false cp (insert m A) C rfl
    rw [terminalMbMinimaxPassVal_le_iff,
      secondTerminalMakerWinsPass_nonempty_iff ⟨0, Finset.mem_univ 0⟩]
    exact fun r _ ↦ hUniv _ true true ∅ {r} rfl
  have hGe : (2 : ℤ) ≤ terminalMbMinimaxPassVal (Finset.univ : Finset (Fin 3)) fin3SepCost := by
    by_contra hLt; push Not at hLt
    have hP : SecondTerminalMakerWinsPass (Finset.univ : Finset (Fin 3)) {A | fin3SepCost A ≤ 1} :=
      (terminalMbMinimaxPassVal_le_iff _ _ 1).mp (by omega)
    have h1 := (secondTerminalMakerWinsPass_nonempty_iff ⟨0, Finset.mem_univ 0⟩).mp hP (1 : Fin 3)
      (Finset.mem_univ _)
    have hU1 : (Finset.univ : Finset (Fin 3)) \ (∅ ∪ {(1 : Fin 3)}) = {0, 2} := by decide
    obtain ⟨m, hm, hNext⟩ := (terminalMakerWinsAnyPassFrom_true_step_iff
      (by rw [hU1]; exact ⟨0, by simp⟩)).mp h1
    rw [hU1] at hm
    have hFinish : ∀ (a b : Fin 3),
        (Finset.univ : Finset (Fin 3)) \ ({a} ∪ {(1 : Fin 3)}) = {b} →
        insert b {a} = ({0, 2} : Finset (Fin 3)) →
        (Finset.univ : Finset (Fin 3)) \ (insert b {a} ∪ {(1 : Fin 3)}) = ∅ →
        ¬ TerminalMakerWinsAnyPassFrom (Finset.univ : Finset (Fin 3)) {A | fin3SepCost A ≤ 1}
          false true {a} {1} := by
      intro a b hU2 hEq hFin hN
      have hPass := ((terminalMakerWinsAnyPassFrom_false_true_step_iff
        (by rw [hU2]; exact Finset.singleton_nonempty b)).mp hN).1
      obtain ⟨m', hm', hEnd⟩ := (terminalMakerWinsAnyPassFrom_true_step_iff
        (by rw [hU2]; exact Finset.singleton_nonempty b)).mp hPass
      rw [hU2, Finset.mem_singleton] at hm'; subst hm'
      have hMem := (terminalMakerWinsAnyPassFrom_terminal_iff hFin).mp hEnd
      rw [Set.mem_ofPred_eq, hEq] at hMem; simp [fin3SepCost] at hMem
    rcases (by simpa using hm : m = 0 ∨ m = 2) with rfl | rfl
    · exact hFinish 0 2 (by decide) (by decide) (by decide) (by simpa using hNext)
    · exact hFinish 2 0 (by decide) (by decide) (by decide) (by simpa using hNext)
  exact le_antisymm hLe hGe

/-- Strict separation on `Fin 3` (`Nontrivial`): Breaker's one-time pass strictly increases the
Breaker-starts minimax value (`0 < 2`). -/
theorem exists_terminalMbMinimaxVal_false_lt_pass_fin3 :
    ∃ (cost : Finset (Fin 3) → ℤ),
      terminalMbMinimaxVal (Finset.univ : Finset (Fin 3)) cost false ∅ ∅ <
        terminalMbMinimaxPassVal (Finset.univ : Finset (Fin 3)) cost := by
  refine ⟨fun A ↦ if A = {0, 2} then 2 else 0, ?_⟩
  rw [terminalMbMinimaxVal_fin3_false_empty, terminalMbMinimaxPassVal_fin3]; omega

end Benchmarks

end Combinatorics
