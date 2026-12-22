module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.UpperLower.Basic

/-!
# Terminal-Evaluation and Pass-Once Maker–Breaker Positional Games

General theory of terminal-evaluation Maker–Breaker positional games played on a finite board
$B \subseteq X$ with an arbitrary target family $\mathcal{F} \subseteq \mathcal{P}(X)$, together
with the pass-once variant, finite Zermelo determinacy, equivariance, balanced terminal-size
invariance, Hales–Jewett pairing, and disjoint-board decomposition theorems.

Two players, Maker and Breaker, alternate claiming elements from $U(A, C) = B \setminus (A \cup C)$
until $U(A, C) = \emptyset$, at which point Maker wins iff $A \in \mathcal{F}$ and Breaker wins
otherwise. In the pass-once variant (`Combinatorics.TerminalMakerWinsAnyPassFrom`,
`Combinatorics.SecondTerminalMakerWinsPass`), Breaker may additionally pass at most once on a
subsequent turn while unclaimed elements remain, handing Maker two consecutive moves.

## Main declarations

- `Combinatorics.TerminalMakerWinsFrom`, `Combinatorics.TerminalBreakerWinsFrom`,
  `Combinatorics.TerminalMakerWins`, `Combinatorics.TerminalBreakerWins`,
  `Combinatorics.SecondTerminalMakerWins`, `Combinatorics.FirstTerminalBreakerWins`,
  `Combinatorics.terminalMakerWins_def`, `Combinatorics.terminalBreakerWins_def`,
  `Combinatorics.secondTerminalMakerWins_def`, `Combinatorics.firstTerminalBreakerWins_def`,
  `Combinatorics.terminalMakerWinsFrom_terminal_iff`,
  `Combinatorics.terminalMakerWinsFrom_true_step_iff`,
  `Combinatorics.terminalMakerWinsFrom_false_step_iff`,
  `Combinatorics.terminalBreakerWinsFrom_terminal_iff`,
  `Combinatorics.terminalBreakerWinsFrom_true_step_iff`,
  `Combinatorics.terminalBreakerWinsFrom_false_step_iff`
- `Combinatorics.TerminalMakerWinsAnyPassFrom`, `Combinatorics.SecondTerminalMakerWinsPass`,
  `Combinatorics.secondTerminalMakerWinsPass_def`,
  `Combinatorics.terminalMakerWinsAnyPassFrom_terminal_iff`,
  `Combinatorics.terminalMakerWinsAnyPassFrom_true_step_iff`,
  `Combinatorics.terminalMakerWinsAnyPassFrom_false_false_step_iff`,
  `Combinatorics.terminalMakerWinsAnyPassFrom_false_true_step_iff`,
  `Combinatorics.terminalMakerWinsAnyPassFrom_canPass_false_iff`,
  `Combinatorics.terminalMakerWinsAnyPassFrom_false_true_empty_iff`,
  `Combinatorics.SecondTerminalMakerWinsPass.secondTerminalMakerWins`
- `Combinatorics.terminalBreakerWinsFrom_iff_not_makerWinsFrom`,
  `Combinatorics.terminalBreakerWins_iff_not_makerWins`,
  `Combinatorics.firstTerminalBreakerWins_iff_not_secondMakerWins`,
  `Combinatorics.TerminalMakerWinsFrom.mono_family`,
  `Combinatorics.TerminalBreakerWinsFrom.anti_family`,
  `Combinatorics.TerminalMakerWinsAnyPassFrom.mono_family`,
  `Combinatorics.SecondTerminalMakerWinsPass.mono_family`,
  `Combinatorics.TerminalMakerWinsFrom.of_mem`, `Combinatorics.TerminalMakerWinsFrom.mono_state`,
  `Combinatorics.TerminalMakerWinsFrom.insert_left`,
  `Combinatorics.SecondTerminalMakerWins.terminalMakerWins`
- `Combinatorics.terminalMakerWinsFrom_map_iff_of_subset`,
  `Combinatorics.terminalBreakerWinsFrom_map_iff_of_subset`,
  `Combinatorics.terminalMakerWinsAnyPassFrom_map_iff_of_subset`,
  `Combinatorics.secondTerminalMakerWinsPass_map_iff_of_subset`,
  `Combinatorics.terminalMakerWins_map_iff`, `Combinatorics.secondTerminalMakerWins_map_iff`,
  `Combinatorics.secondTerminalMakerWinsPass_map_iff`
- `Combinatorics.terminalMakerWins_iff_card`, `Combinatorics.secondTerminalMakerWins_iff_card`,
  `Combinatorics.secondTerminalMakerWinsPass_iff_card`
- `Combinatorics.terminalBreakerWinsFrom_of_pairing`,
  `Combinatorics.terminalBreakerWins_of_pairing`,
  `Combinatorics.firstTerminalBreakerWins_of_pairing`
- `Combinatorics.terminalMakerWins_union_of_even_card`,
  `Combinatorics.terminalBreakerWins_union_pair`

## References

* Elliot Krop, Aryan Mittal, Michael C. Wigal, *The Cordiality Game and the Game Cordiality
  Number*, arXiv:2403.18060 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

section MakerBreaker
variable {X : Type*} [DecidableEq X]

/-! ### Board Helpers -/

private lemma mb_sdiff_insert_left {B A C : Finset X} {m : X} :
    B \ (insert m A ∪ C) = (B \ (A ∪ C)).erase m := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]; tauto

private lemma mb_sdiff_insert_right {B A C : Finset X} {r : X} :
    B \ (A ∪ insert r C) = (B \ (A ∪ C)).erase r := by
  rw [Finset.union_comm, Finset.insert_union, Finset.union_comm, ← Finset.insert_union]
  exact mb_sdiff_insert_left

private lemma mb_card_sdiff_left {B A C : Finset X} {m : X} (hm : m ∈ B \ (A ∪ C)) :
    (B \ (insert m A ∪ C)).card = (B \ (A ∪ C)).card - 1 := by
  rw [mb_sdiff_insert_left, Finset.card_erase_of_mem hm]

private lemma mb_card_sdiff_right {B A C : Finset X} {r : X} (hr : r ∈ B \ (A ∪ C)) :
    (B \ (A ∪ insert r C)).card = (B \ (A ∪ C)).card - 1 := by
  rw [mb_sdiff_insert_right, Finset.card_erase_of_mem hr]

private lemma mb_card_left_lt {B A C : Finset X} {m : X} (hm : m ∈ B \ (A ∪ C)) :
    (B \ (insert m A ∪ C)).card < (B \ (A ∪ C)).card := by
  have := Finset.card_pos.mpr ⟨m, hm⟩; rw [mb_card_sdiff_left hm]; omega

private lemma mb_card_right_lt {B A C : Finset X} {r : X} (hr : r ∈ B \ (A ∪ C)) :
    (B \ (A ∪ insert r C)).card < (B \ (A ∪ C)).card := by
  have := Finset.card_pos.mpr ⟨r, hr⟩; rw [mb_card_sdiff_right hr]; omega

private lemma mb_sdiff_union_disj {B₁ B₂ A₁ A₂ C₁ C₂ : Finset X} (hD : Disjoint B₁ B₂)
    (hA₁ : A₁ ⊆ B₁) (hC₁ : C₁ ⊆ B₁) (hA₂ : A₂ ⊆ B₂) (hC₂ : C₂ ⊆ B₂) :
    (B₁ ∪ B₂) \ ((A₁ ∪ A₂) ∪ (C₁ ∪ C₂)) = (B₁ \ (A₁ ∪ C₁)) ∪ (B₂ \ (A₂ ∪ C₂)) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
  have h1 : ∀ h : x ∈ B₁, x ∉ A₂ ∧ x ∉ C₂ := fun hx ↦
    ⟨fun h ↦ Finset.disjoint_left.mp hD hx (hA₂ h), fun h ↦ Finset.disjoint_left.mp hD hx (hC₂ h)⟩
  have h2 : ∀ h : x ∈ B₂, x ∉ A₁ ∧ x ∉ C₁ := fun hx ↦
    ⟨fun h ↦ Finset.disjoint_right.mp hD hx (hA₁ h), fun h ↦ Finset.disjoint_right.mp hD hx (hC₁ h)⟩
  tauto

private lemma mb_inter_left {B₁ B₂ A₁ A₂ : Finset X} (hD : Disjoint B₁ B₂)
    (hA₁ : A₁ ⊆ B₁) (hA₂ : A₂ ⊆ B₂) : (A₁ ∪ A₂) ∩ B₁ = A₁ := by
  ext x; simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨hx, hxB⟩ ↦ hx.elim id fun h₂ ↦ absurd (hA₂ h₂) (Finset.disjoint_left.mp hD hxB),
    fun hx ↦ ⟨.inl hx, hA₁ hx⟩⟩

private lemma mb_inter_right {B₁ B₂ A₁ A₂ : Finset X} (hD : Disjoint B₁ B₂)
    (hA₁ : A₁ ⊆ B₁) (hA₂ : A₂ ⊆ B₂) : (A₁ ∪ A₂) ∩ B₂ = A₂ := by
  rw [Finset.union_comm]; exact mb_inter_left hD.symm hA₂ hA₁

/-! ### Standard and Pass-Once Game Predicates -/

/-- Maker forces a win in the terminal-evaluation Maker–Breaker game on `(B, ℱ)` from turn
`makerTurn` (`true` for Maker, `false` for Breaker) and claimed sets `(A, C)`. -/
inductive TerminalMakerWinsFrom (B : Finset X) (ℱ : Set (Finset X)) :
    Bool → Finset X → Finset X → Prop where
  | terminal {makerTurn : Bool} {A C : Finset X} (hEnd : B \ (A ∪ C) = ∅) (hWin : A ∈ ℱ) :
      TerminalMakerWinsFrom B ℱ makerTurn A C
  | makerStep {A C : Finset X} (m : X) (hm : m ∈ B \ (A ∪ C))
      (hNext : TerminalMakerWinsFrom B ℱ false (insert m A) C) : TerminalMakerWinsFrom B ℱ true A C
  | breakerStep {A C : Finset X} (hne : (B \ (A ∪ C)).Nonempty)
      (hNext : ∀ r ∈ B \ (A ∪ C), TerminalMakerWinsFrom B ℱ true A (insert r C)) :
      TerminalMakerWinsFrom B ℱ false A C

/-- Breaker forces a win in the terminal-evaluation Maker–Breaker game on `(B, ℱ)` from turn
`makerTurn` (`true` for Maker, `false` for Breaker) and claimed sets `(A, C)`. -/
inductive TerminalBreakerWinsFrom (B : Finset X) (ℱ : Set (Finset X)) :
    Bool → Finset X → Finset X → Prop where
  | terminal {makerTurn : Bool} {A C : Finset X} (hEnd : B \ (A ∪ C) = ∅) (hLose : A ∉ ℱ) :
      TerminalBreakerWinsFrom B ℱ makerTurn A C
  | makerStep {A C : Finset X} (hne : (B \ (A ∪ C)).Nonempty)
      (hNext : ∀ m ∈ B \ (A ∪ C), TerminalBreakerWinsFrom B ℱ false (insert m A) C) :
      TerminalBreakerWinsFrom B ℱ true A C
  | breakerStep {A C : Finset X} (r : X) (hr : r ∈ B \ (A ∪ C))
      (hNext : TerminalBreakerWinsFrom B ℱ true A (insert r C)) :
      TerminalBreakerWinsFrom B ℱ false A C

/-- Maker forces a win moving first from `(∅, ∅)` on `(B, ℱ)`. -/
def TerminalMakerWins (B : Finset X) (ℱ : Set (Finset X)) : Prop :=
  TerminalMakerWinsFrom B ℱ true ∅ ∅

/-- Breaker forces a win moving second (Maker starts) from `(∅, ∅)` on `(B, ℱ)`. -/
def TerminalBreakerWins (B : Finset X) (ℱ : Set (Finset X)) : Prop :=
  TerminalBreakerWinsFrom B ℱ true ∅ ∅

/-- Maker forces a win moving second (Breaker starts) from `(∅, ∅)` on `(B, ℱ)`. -/
def SecondTerminalMakerWins (B : Finset X) (ℱ : Set (Finset X)) : Prop :=
  TerminalMakerWinsFrom B ℱ false ∅ ∅

/-- Breaker forces a win moving first from `(∅, ∅)` on `(B, ℱ)`. -/
def FirstTerminalBreakerWins (B : Finset X) (ℱ : Set (Finset X)) : Prop :=
  TerminalBreakerWinsFrom B ℱ false ∅ ∅

/-- Definitional unfolding of `Combinatorics.TerminalMakerWins`. -/
lemma terminalMakerWins_def (B : Finset X) (ℱ : Set (Finset X)) :
    TerminalMakerWins B ℱ ↔ TerminalMakerWinsFrom B ℱ true ∅ ∅ := Iff.rfl

/-- Definitional unfolding of `Combinatorics.TerminalBreakerWins`. -/
lemma terminalBreakerWins_def (B : Finset X) (ℱ : Set (Finset X)) :
    TerminalBreakerWins B ℱ ↔ TerminalBreakerWinsFrom B ℱ true ∅ ∅ := Iff.rfl

/-- Definitional unfolding of `Combinatorics.SecondTerminalMakerWins`. -/
lemma secondTerminalMakerWins_def (B : Finset X) (ℱ : Set (Finset X)) :
    SecondTerminalMakerWins B ℱ ↔ TerminalMakerWinsFrom B ℱ false ∅ ∅ := Iff.rfl

/-- Definitional unfolding of `Combinatorics.FirstTerminalBreakerWins`. -/
lemma firstTerminalBreakerWins_def (B : Finset X) (ℱ : Set (Finset X)) :
    FirstTerminalBreakerWins B ℱ ↔ TerminalBreakerWinsFrom B ℱ false ∅ ∅ := Iff.rfl

@[simp, grind =] lemma terminalMakerWinsFrom_terminal_iff {B : Finset X} {ℱ : Set (Finset X)}
    {makerTurn : Bool} {A C : Finset X} (hEnd : B \ (A ∪ C) = ∅) :
    TerminalMakerWinsFrom B ℱ makerTurn A C ↔ A ∈ ℱ :=
  ⟨fun h ↦ by cases h with
    | terminal _ hWin => exact hWin
    | makerStep m hm _ => exact absurd (hEnd ▸ hm) (Finset.notMem_empty m)
    | breakerStep hne _ => exact absurd hEnd hne.ne_empty,
   TerminalMakerWinsFrom.terminal hEnd⟩

@[simp, grind =] lemma terminalMakerWinsFrom_true_step_iff {B : Finset X} {ℱ : Set (Finset X)}
    {A C : Finset X} (hne : (B \ (A ∪ C)).Nonempty) :
    TerminalMakerWinsFrom B ℱ true A C ↔
      ∃ m ∈ B \ (A ∪ C), TerminalMakerWinsFrom B ℱ false (insert m A) C :=
  ⟨fun h ↦ by cases h with
    | terminal hEnd _ => exact absurd hEnd hne.ne_empty
    | makerStep m hm hNext => exact ⟨m, hm, hNext⟩,
   fun ⟨m, hm, hNext⟩ ↦ TerminalMakerWinsFrom.makerStep m hm hNext⟩

@[simp, grind =] lemma terminalMakerWinsFrom_false_step_iff {B : Finset X} {ℱ : Set (Finset X)}
    {A C : Finset X} (hne : (B \ (A ∪ C)).Nonempty) :
    TerminalMakerWinsFrom B ℱ false A C ↔
      ∀ r ∈ B \ (A ∪ C), TerminalMakerWinsFrom B ℱ true A (insert r C) :=
  ⟨fun h ↦ by cases h with
    | terminal hEnd _ => exact absurd hEnd hne.ne_empty
    | breakerStep _ hNext => exact hNext,
   TerminalMakerWinsFrom.breakerStep hne⟩

@[simp, grind =] lemma terminalBreakerWinsFrom_terminal_iff {B : Finset X} {ℱ : Set (Finset X)}
    {makerTurn : Bool} {A C : Finset X} (hEnd : B \ (A ∪ C) = ∅) :
    TerminalBreakerWinsFrom B ℱ makerTurn A C ↔ A ∉ ℱ :=
  ⟨fun h ↦ by cases h with
    | terminal _ hLose => exact hLose
    | makerStep hne _ => exact absurd hEnd hne.ne_empty
    | breakerStep r hr _ => exact absurd (hEnd ▸ hr) (Finset.notMem_empty r),
   TerminalBreakerWinsFrom.terminal hEnd⟩

@[simp, grind =] lemma terminalBreakerWinsFrom_true_step_iff {B : Finset X} {ℱ : Set (Finset X)}
    {A C : Finset X} (hne : (B \ (A ∪ C)).Nonempty) :
    TerminalBreakerWinsFrom B ℱ true A C ↔
      ∀ m ∈ B \ (A ∪ C), TerminalBreakerWinsFrom B ℱ false (insert m A) C :=
  ⟨fun h ↦ by cases h with
    | terminal hEnd _ => exact absurd hEnd hne.ne_empty
    | makerStep _ hNext => exact hNext,
   TerminalBreakerWinsFrom.makerStep hne⟩

@[simp, grind =] lemma terminalBreakerWinsFrom_false_step_iff {B : Finset X} {ℱ : Set (Finset X)}
    {A C : Finset X} (hne : (B \ (A ∪ C)).Nonempty) :
    TerminalBreakerWinsFrom B ℱ false A C ↔
      ∃ r ∈ B \ (A ∪ C), TerminalBreakerWinsFrom B ℱ true A (insert r C) :=
  ⟨fun h ↦ by cases h with
    | terminal hEnd _ => exact absurd hEnd hne.ne_empty
    | breakerStep r hr hNext => exact ⟨r, hr, hNext⟩,
   fun ⟨r, hr, hNext⟩ ↦ TerminalBreakerWinsFrom.breakerStep r hr hNext⟩

@[simp, grind =] lemma terminalMakerWins_empty_board (ℱ : Set (Finset X)) :
    TerminalMakerWins (∅ : Finset X) ℱ ↔ ∅ ∈ ℱ := terminalMakerWinsFrom_terminal_iff (by simp)

@[simp, grind =] lemma terminalBreakerWins_empty_board (ℱ : Set (Finset X)) :
    TerminalBreakerWins (∅ : Finset X) ℱ ↔ ∅ ∉ ℱ := terminalBreakerWinsFrom_terminal_iff (by simp)

@[simp, grind =] lemma secondTerminalMakerWins_empty_board (ℱ : Set (Finset X)) :
    SecondTerminalMakerWins (∅ : Finset X) ℱ ↔ ∅ ∈ ℱ := terminalMakerWinsFrom_terminal_iff (by simp)

@[simp, grind =] lemma firstTerminalBreakerWins_empty_board (ℱ : Set (Finset X)) :
    FirstTerminalBreakerWins (∅ : Finset X) ℱ ↔ ∅ ∉ ℱ :=
  terminalBreakerWinsFrom_terminal_iff (by simp)

/-- Maker forces a win in the pass-once Maker–Breaker game on `(B, ℱ)` from `(makerTurn, canPass,
A, C)`. When `makerTurn = false`, `canPass = true`, and `(B \ (A ∪ C)).Nonempty`, Breaker may
either claim any `r ∈ B \ (A ∪ C)` or pass to `TerminalMakerWinsAnyPassFrom B ℱ true false A C`. -/
inductive TerminalMakerWinsAnyPassFrom (B : Finset X) (ℱ : Set (Finset X)) :
    Bool → Bool → Finset X → Finset X → Prop where
  | terminal {makerTurn canPass : Bool} {A C : Finset X} (hEnd : B \ (A ∪ C) = ∅) (hWin : A ∈ ℱ) :
      TerminalMakerWinsAnyPassFrom B ℱ makerTurn canPass A C
  | makerStep {canPass : Bool} {A C : Finset X} (m : X) (hm : m ∈ B \ (A ∪ C))
      (hNext : TerminalMakerWinsAnyPassFrom B ℱ false canPass (insert m A) C) :
      TerminalMakerWinsAnyPassFrom B ℱ true canPass A C
  | breakerNoPass {A C : Finset X} (hne : (B \ (A ∪ C)).Nonempty)
      (hNext : ∀ r ∈ B \ (A ∪ C), TerminalMakerWinsAnyPassFrom B ℱ true false A (insert r C)) :
      TerminalMakerWinsAnyPassFrom B ℱ false false A C
  | breakerCanPass {A C : Finset X} (hne : (B \ (A ∪ C)).Nonempty)
      (hPass : TerminalMakerWinsAnyPassFrom B ℱ true false A C)
      (hNext : ∀ r ∈ B \ (A ∪ C), TerminalMakerWinsAnyPassFrom B ℱ true true A (insert r C)) :
      TerminalMakerWinsAnyPassFrom B ℱ false true A C

/-- Maker wins the Breaker-starts pass-once Maker–Breaker game on `(B, ℱ)`: `∅ ∈ ℱ` if `B = ∅`,
and `∀ r ∈ B, TerminalMakerWinsAnyPassFrom B ℱ true true ∅ {r}` if `B.Nonempty`. -/
def SecondTerminalMakerWinsPass (B : Finset X) (ℱ : Set (Finset X)) : Prop :=
  if B = ∅ then ∅ ∈ ℱ else ∀ r ∈ B, TerminalMakerWinsAnyPassFrom B ℱ true true ∅ {r}

/-- Definitional unfolding of `Combinatorics.SecondTerminalMakerWinsPass`. -/
lemma secondTerminalMakerWinsPass_def (B : Finset X) (ℱ : Set (Finset X)) :
    SecondTerminalMakerWinsPass B ℱ ↔
      if B = ∅ then ∅ ∈ ℱ else ∀ r ∈ B, TerminalMakerWinsAnyPassFrom B ℱ true true ∅ {r} := Iff.rfl

@[simp, grind =] lemma secondTerminalMakerWinsPass_empty_board (ℱ : Set (Finset X)) :
    SecondTerminalMakerWinsPass (∅ : Finset X) ℱ ↔ ∅ ∈ ℱ := by
  rw [secondTerminalMakerWinsPass_def, ite_eq_left rfl]

@[simp, grind =]
lemma secondTerminalMakerWinsPass_nonempty_iff {B : Finset X} {ℱ : Set (Finset X)}
    (hB : B.Nonempty) :
    SecondTerminalMakerWinsPass B ℱ ↔
      ∀ r ∈ B, TerminalMakerWinsAnyPassFrom B ℱ true true ∅ {r} := by
  rw [secondTerminalMakerWinsPass_def, ite_eq_right hB.ne_empty]

@[simp, grind =]
lemma terminalMakerWinsAnyPassFrom_terminal_iff {B : Finset X} {ℱ : Set (Finset X)}
    {makerTurn canPass : Bool} {A C : Finset X} (hEnd : B \ (A ∪ C) = ∅) :
    TerminalMakerWinsAnyPassFrom B ℱ makerTurn canPass A C ↔ A ∈ ℱ :=
  ⟨fun h ↦ by cases h with
    | terminal _ hWin => exact hWin
    | makerStep m hm _ => exact absurd (hEnd ▸ hm) (Finset.notMem_empty m)
    | breakerNoPass hne _ => exact absurd hEnd hne.ne_empty
    | breakerCanPass hne _ _ => exact absurd hEnd hne.ne_empty,
   TerminalMakerWinsAnyPassFrom.terminal hEnd⟩

@[simp, grind =]
lemma terminalMakerWinsAnyPassFrom_true_step_iff {B : Finset X} {ℱ : Set (Finset X)}
    {canPass : Bool} {A C : Finset X} (hne : (B \ (A ∪ C)).Nonempty) :
    TerminalMakerWinsAnyPassFrom B ℱ true canPass A C ↔
      ∃ m ∈ B \ (A ∪ C), TerminalMakerWinsAnyPassFrom B ℱ false canPass (insert m A) C :=
  ⟨fun h ↦ by cases h with
    | terminal hEnd _ => exact absurd hEnd hne.ne_empty
    | makerStep m hm hNext => exact ⟨m, hm, hNext⟩,
   fun ⟨m, hm, hNext⟩ ↦ TerminalMakerWinsAnyPassFrom.makerStep m hm hNext⟩

@[grind =]
lemma terminalMakerWinsAnyPassFrom_false_false_step_iff {B : Finset X} {ℱ : Set (Finset X)}
    {A C : Finset X} (hne : (B \ (A ∪ C)).Nonempty) :
    TerminalMakerWinsAnyPassFrom B ℱ false false A C ↔
      ∀ r ∈ B \ (A ∪ C), TerminalMakerWinsAnyPassFrom B ℱ true false A (insert r C) :=
  ⟨fun h ↦ by cases h with
    | terminal hEnd _ => exact absurd hEnd hne.ne_empty
    | breakerNoPass _ hNext => exact hNext,
   TerminalMakerWinsAnyPassFrom.breakerNoPass hne⟩

@[simp, grind =]
lemma terminalMakerWinsAnyPassFrom_false_true_step_iff {B : Finset X} {ℱ : Set (Finset X)}
    {A C : Finset X} (hne : (B \ (A ∪ C)).Nonempty) :
    TerminalMakerWinsAnyPassFrom B ℱ false true A C ↔
      TerminalMakerWinsAnyPassFrom B ℱ true false A C ∧
      ∀ r ∈ B \ (A ∪ C), TerminalMakerWinsAnyPassFrom B ℱ true true A (insert r C) :=
  ⟨fun h ↦ by cases h with
    | terminal hEnd _ => exact absurd hEnd hne.ne_empty
    | breakerCanPass _ hPass hNext => exact ⟨hPass, hNext⟩,
   fun ⟨hPass, hNext⟩ ↦ TerminalMakerWinsAnyPassFrom.breakerCanPass hne hPass hNext⟩

/-- With no passes remaining (`canPass = false`), `Combinatorics.TerminalMakerWinsAnyPassFrom`
coincides
with `Combinatorics.TerminalMakerWinsFrom`. -/
@[simp, grind =]
theorem terminalMakerWinsAnyPassFrom_canPass_false_iff {B : Finset X} {ℱ : Set (Finset X)}
    {makerTurn : Bool} {A C : Finset X} :
    TerminalMakerWinsAnyPassFrom B ℱ makerTurn false A C ↔
      TerminalMakerWinsFrom B ℱ makerTurn A C := by
  constructor
  · intro h; generalize hcp : false = canPass at h
    induction h with
    | terminal hEnd hWin => exact TerminalMakerWinsFrom.terminal hEnd hWin
    | makerStep m hm _ ih => exact TerminalMakerWinsFrom.makerStep m hm (ih hcp)
    | breakerNoPass hne _ ih => exact TerminalMakerWinsFrom.breakerStep hne fun r hr ↦ ih r hr rfl
    | breakerCanPass _ _ _ => cases hcp
  · intro h; induction h with
    | terminal hEnd hWin => exact TerminalMakerWinsAnyPassFrom.terminal hEnd hWin
    | makerStep m hm _ ih => exact TerminalMakerWinsAnyPassFrom.makerStep m hm ih
    | breakerStep hne _ ih => exact TerminalMakerWinsAnyPassFrom.breakerNoPass hne ih

/-- Ignoring Breaker's pass option converts any pass-once winning strategy for Maker into a standard
winning strategy. -/
theorem TerminalMakerWinsAnyPassFrom.toMakerWinsFrom {B : Finset X} {ℱ : Set (Finset X)}
    {makerTurn canPass : Bool} {A C : Finset X}
    (h : TerminalMakerWinsAnyPassFrom B ℱ makerTurn canPass A C) :
    TerminalMakerWinsFrom B ℱ makerTurn A C := by
  induction h with
  | terminal hEnd hWin => exact TerminalMakerWinsFrom.terminal hEnd hWin
  | makerStep m hm _ ih => exact TerminalMakerWinsFrom.makerStep m hm ih
  | breakerNoPass hne _ ih => exact TerminalMakerWinsFrom.breakerStep hne ih
  | breakerCanPass hne _ _ _ ihNext => exact TerminalMakerWinsFrom.breakerStep hne ihNext

/-- Starting from `(false, true, ∅, ∅)` with a pass available, Maker wins iff Maker wins both the
standard Maker-starts game and the Breaker-starts pass-once game. -/
theorem terminalMakerWinsAnyPassFrom_false_true_empty_iff (B : Finset X) (ℱ : Set (Finset X)) :
    TerminalMakerWinsAnyPassFrom B ℱ false true ∅ ∅ ↔
      TerminalMakerWins B ℱ ∧ SecondTerminalMakerWinsPass B ℱ := by
  by_cases hB : B = ∅
  · subst hB; simp [terminalMakerWinsAnyPassFrom_terminal_iff]
  · have hne : B.Nonempty := Finset.ne_empty_iff_nonempty.mp hB
    rw [terminalMakerWinsAnyPassFrom_false_true_step_iff (by simpa using hne),
      terminalMakerWinsAnyPassFrom_canPass_false_iff,
      secondTerminalMakerWinsPass_nonempty_iff hne, terminalMakerWins_def]
    simp

/-- Winning the Breaker-starts pass-once game implies winning the standard Breaker-starts game. -/
theorem SecondTerminalMakerWinsPass.secondTerminalMakerWins {B : Finset X} {ℱ : Set (Finset X)}
    (h : SecondTerminalMakerWinsPass B ℱ) : SecondTerminalMakerWins B ℱ := by
  by_cases hB : B = ∅
  · subst hB; simpa using h
  · have hne : B.Nonempty := Finset.ne_empty_iff_nonempty.mp hB
    rw [secondTerminalMakerWinsPass_nonempty_iff hne] at h
    rw [secondTerminalMakerWins_def, terminalMakerWinsFrom_false_step_iff (by simpa using hne)]
    intro r hr; simp only [Finset.empty_union, Finset.sdiff_empty] at hr
    simpa using (h r hr).toMakerWinsFrom

/-! ### Determinacy, Family Monotonicity, and Upward-Closed Properties -/

/-- **Finite Zermelo Determinacy** for Maker–Breaker games (for an arbitrary family `ℱ`). -/
theorem terminalBreakerWinsFrom_iff_not_makerWinsFrom (B : Finset X) (ℱ : Set (Finset X))
    (makerTurn : Bool) (A C : Finset X) :
    TerminalBreakerWinsFrom B ℱ makerTurn A C ↔ ¬ TerminalMakerWinsFrom B ℱ makerTurn A C := by
  suffices ∀ k : ℕ, ∀ mt : Bool, ∀ A C : Finset X, (B \ (A ∪ C)).card = k →
      (TerminalBreakerWinsFrom B ℱ mt A C ↔ ¬ TerminalMakerWinsFrom B ℱ mt A C) from
    this _ makerTurn A C rfl
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro mt A C hk
    by_cases hEnd : B \ (A ∪ C) = ∅
    · rw [terminalBreakerWinsFrom_terminal_iff hEnd, terminalMakerWinsFrom_terminal_iff hEnd]
    · have hne : (B \ (A ∪ C)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEnd
      cases mt
      · rw [terminalBreakerWinsFrom_false_step_iff hne, terminalMakerWinsFrom_false_step_iff hne]
        push Not
        exact exists_congr fun r ↦ and_congr_right fun hr ↦
          ih _ (hk ▸ mb_card_right_lt hr) true A (insert r C) rfl
      · rw [terminalBreakerWinsFrom_true_step_iff hne, terminalMakerWinsFrom_true_step_iff hne]
        push Not
        exact forall₂_congr fun m hm ↦ ih _ (hk ▸ mb_card_left_lt hm) false (insert m A) C rfl

/-- Finite determinacy for the Maker-starts game from `(∅, ∅)`. -/
theorem terminalBreakerWins_iff_not_makerWins (B : Finset X) (ℱ : Set (Finset X)) :
    TerminalBreakerWins B ℱ ↔ ¬ TerminalMakerWins B ℱ :=
  terminalBreakerWinsFrom_iff_not_makerWinsFrom B ℱ true ∅ ∅

/-- Finite determinacy for the Breaker-starts game from `(∅, ∅)`. -/
theorem firstTerminalBreakerWins_iff_not_secondMakerWins (B : Finset X) (ℱ : Set (Finset X)) :
    FirstTerminalBreakerWins B ℱ ↔ ¬ SecondTerminalMakerWins B ℱ :=
  terminalBreakerWinsFrom_iff_not_makerWinsFrom B ℱ false ∅ ∅

/-- Family monotonicity for `Combinatorics.TerminalMakerWinsFrom`. -/
theorem TerminalMakerWinsFrom.mono_family {B : Finset X} {ℱ₁ ℱ₂ : Set (Finset X)} (hSub : ℱ₁ ⊆ ℱ₂)
    {makerTurn : Bool} {A C : Finset X} (h : TerminalMakerWinsFrom B ℱ₁ makerTurn A C) :
    TerminalMakerWinsFrom B ℱ₂ makerTurn A C := by
  induction h with
  | terminal hEnd hWin => exact TerminalMakerWinsFrom.terminal hEnd (hSub hWin)
  | makerStep m hm _ ih => exact TerminalMakerWinsFrom.makerStep m hm ih
  | breakerStep hne _ ih => exact TerminalMakerWinsFrom.breakerStep hne ih

/-- Family antitonicity for `Combinatorics.TerminalBreakerWinsFrom`. -/
theorem TerminalBreakerWinsFrom.anti_family {B : Finset X} {ℱ₁ ℱ₂ : Set (Finset X)} (hSub : ℱ₁ ⊆ ℱ₂)
    {makerTurn : Bool} {A C : Finset X} (h : TerminalBreakerWinsFrom B ℱ₂ makerTurn A C) :
    TerminalBreakerWinsFrom B ℱ₁ makerTurn A C := by
  rw [terminalBreakerWinsFrom_iff_not_makerWinsFrom] at h ⊢; exact fun hM ↦ h (hM.mono_family hSub)

/-- Family monotonicity for `Combinatorics.TerminalMakerWinsAnyPassFrom`. -/
theorem TerminalMakerWinsAnyPassFrom.mono_family {B : Finset X} {ℱ₁ ℱ₂ : Set (Finset X)}
    (hSub : ℱ₁ ⊆ ℱ₂)
    {makerTurn canPass : Bool} {A C : Finset X}
    (h : TerminalMakerWinsAnyPassFrom B ℱ₁ makerTurn canPass A C) :
    TerminalMakerWinsAnyPassFrom B ℱ₂ makerTurn canPass A C := by
  induction h with
  | terminal hEnd hWin => exact TerminalMakerWinsAnyPassFrom.terminal hEnd (hSub hWin)
  | makerStep m hm _ ih => exact TerminalMakerWinsAnyPassFrom.makerStep m hm ih
  | breakerNoPass hne _ ih => exact TerminalMakerWinsAnyPassFrom.breakerNoPass hne ih
  | breakerCanPass hne _ _ ihP ihN => exact TerminalMakerWinsAnyPassFrom.breakerCanPass hne ihP ihN

/-- Family monotonicity for `Combinatorics.SecondTerminalMakerWinsPass`. -/
theorem SecondTerminalMakerWinsPass.mono_family {B : Finset X} {ℱ₁ ℱ₂ : Set (Finset X)}
    (hSub : ℱ₁ ⊆ ℱ₂)
    (h : SecondTerminalMakerWinsPass B ℱ₁) : SecondTerminalMakerWinsPass B ℱ₂ := by
  by_cases hB : B = ∅
  · subst hB; simpa using hSub (by simpa using h)
  · have hne : B.Nonempty := Finset.ne_empty_iff_nonempty.mp hB
    rw [secondTerminalMakerWinsPass_nonempty_iff hne] at h ⊢
    exact fun r hr ↦ (h r hr).mono_family hSub

/-- Upward-closed early win: if `ℱ` is upward closed and `A ∈ ℱ`, then Maker wins from
`(makerTurn, A, C)` for every turn `makerTurn` and Breaker set `C`. -/
theorem TerminalMakerWinsFrom.of_mem {B : Finset X} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {makerTurn : Bool} {A C : Finset X} (hA : A ∈ ℱ) : TerminalMakerWinsFrom B ℱ makerTurn A C := by
  suffices ∀ k : ℕ, ∀ mt : Bool, ∀ A C : Finset X, (B \ (A ∪ C)).card = k → A ∈ ℱ →
      TerminalMakerWinsFrom B ℱ mt A C from this _ makerTurn A C rfl hA
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro mt A C hk hA
    by_cases hEnd : B \ (A ∪ C) = ∅
    · exact TerminalMakerWinsFrom.terminal hEnd hA
    · have hne : (B \ (A ∪ C)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEnd
      cases mt
      · exact TerminalMakerWinsFrom.breakerStep hne fun r hr ↦
          ih _ (hk ▸ mb_card_right_lt hr) true A (insert r C) rfl hA
      · obtain ⟨m, hm⟩ := hne
        exact TerminalMakerWinsFrom.makerStep m hm <| ih _ (hk ▸ mb_card_left_lt hm) false
          (insert m A) C rfl (hℱ (Finset.subset_insert m A) hA)

/-- State monotonicity for upward-closed families: enlarging Maker's stones `A₁ ⊆ A₂` with
`C₂ ⊆ A₂ ∪ C₁` preserves Maker's winning strategy. -/
theorem TerminalMakerWinsFrom.mono_state {B : Finset X} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {makerTurn : Bool} {A₁ C₁ A₂ C₂ : Finset X} (hA : A₁ ⊆ A₂) (hC : C₂ ⊆ A₂ ∪ C₁)
    (h : TerminalMakerWinsFrom B ℱ makerTurn A₁ C₁) :
    TerminalMakerWinsFrom B ℱ makerTurn A₂ C₂ := by
  suffices ∀ k : ℕ, ∀ mt : Bool, ∀ A₁ C₁ A₂ C₂ : Finset X,
      (B \ (A₁ ∪ C₁)).card + (B \ (A₂ ∪ C₂)).card = k → A₁ ⊆ A₂ → C₂ ⊆ A₂ ∪ C₁ →
      TerminalMakerWinsFrom B ℱ mt A₁ C₁ → TerminalMakerWinsFrom B ℱ mt A₂ C₂ from
    this _ makerTurn A₁ C₁ A₂ C₂ rfl hA hC h
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro mt A₁ C₁ A₂ C₂ hk hA hC hWin
    have hMemA₂ : ∀ x ∈ B \ (A₁ ∪ C₁), x ∉ B \ (A₂ ∪ C₂) → x ∈ A₂ := fun x hx hx2 ↦ by
      have hxS := Finset.mem_sdiff.mp hx; rw [Finset.mem_sdiff, not_and_or, not_not] at hx2
      exact (Finset.mem_union.mp (hx2.resolve_left (not_not.mpr hxS.1))).elim id fun hxC₂ ↦
        (Finset.mem_union.mp (hC hxC₂)).resolve_right fun hxC₁ ↦
          hxS.2 (Finset.mem_union_right _ hxC₁)
    by_cases hEnd₂ : B \ (A₂ ∪ C₂) = ∅
    · by_cases hEnd₁ : B \ (A₁ ∪ C₁) = ∅
      · exact TerminalMakerWinsFrom.terminal hEnd₂
          (hℱ hA ((terminalMakerWinsFrom_terminal_iff hEnd₁).mp hWin))
      · have hne₁ : (B \ (A₁ ∪ C₁)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEnd₁
        cases mt
        · obtain ⟨r, hr⟩ := hne₁
          have hC' : C₂ ⊆ A₂ ∪ insert r C₁ :=
            hC.trans (Finset.union_subset_union (Finset.Subset.refl _) (Finset.subset_insert r C₁))
          have hW2 := ih _ (hk ▸ Nat.add_lt_add_right (mb_card_right_lt hr) _) true A₁ (insert r C₁)
            A₂ C₂ rfl hA hC' ((terminalMakerWinsFrom_false_step_iff ⟨r, hr⟩).mp hWin r hr)
          exact TerminalMakerWinsFrom.terminal hEnd₂
            ((terminalMakerWinsFrom_terminal_iff hEnd₂).mp hW2)
        · obtain ⟨m, hm, hNext⟩ := (terminalMakerWinsFrom_true_step_iff hne₁).mp hWin
          have hW2 := ih _ (hk ▸ Nat.add_lt_add_right (mb_card_left_lt hm) _) false (insert m A₁) C₁
            A₂ C₂ rfl (Finset.insert_subset_iff.mpr ⟨hMemA₂ m hm (by simp [hEnd₂]), hA⟩) hC hNext
          exact TerminalMakerWinsFrom.terminal hEnd₂
            ((terminalMakerWinsFrom_terminal_iff hEnd₂).mp hW2)
    · have hne₂ : (B \ (A₂ ∪ C₂)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEnd₂
      cases mt
      · refine TerminalMakerWinsFrom.breakerStep hne₂ fun r hr₂ ↦ ?_
        by_cases hr₁ : r ∈ B \ (A₁ ∪ C₁)
        · exact ih _ (hk ▸ Nat.add_lt_add (mb_card_right_lt hr₁) (mb_card_right_lt hr₂)) true A₁
            (insert r C₁) A₂ (insert r C₂) rfl hA
            (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (Finset.mem_insert_self r C₁),
              hC.trans (Finset.union_subset_union (Finset.Subset.refl _)
                (Finset.subset_insert r C₁))⟩)
            ((terminalMakerWinsFrom_false_step_iff ⟨r, hr₁⟩).mp hWin r hr₁)
        · have hrC₁ : r ∈ C₁ := by
            have hrS := Finset.mem_sdiff.mp hr₂; rw [Finset.mem_sdiff, not_and_or, not_not] at hr₁
            exact (Finset.mem_union.mp (hr₁.resolve_left (not_not.mpr hrS.1))).resolve_left
              fun h ↦ hrS.2 (Finset.mem_union_left _ (hA h))
          by_cases hEnd₁ : B \ (A₁ ∪ C₁) = ∅
          · exact TerminalMakerWinsFrom.of_mem hℱ
              (hℱ hA ((terminalMakerWinsFrom_terminal_iff hEnd₁).mp hWin))
          · obtain ⟨r', hr'⟩ := Finset.ne_empty_iff_nonempty.mp hEnd₁
            exact ih _ (hk ▸ Nat.add_lt_add (mb_card_right_lt hr') (mb_card_right_lt hr₂)) true A₁
              (insert r' C₁) A₂ (insert r C₂) rfl hA
              ((Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ hrC₁, hC⟩).trans
                (Finset.union_subset_union (Finset.Subset.refl _) (Finset.subset_insert r' C₁)))
              ((terminalMakerWinsFrom_false_step_iff ⟨r', hr'⟩).mp hWin r' hr')
      · by_cases hEnd₁ : B \ (A₁ ∪ C₁) = ∅
        · exact TerminalMakerWinsFrom.of_mem hℱ
            (hℱ hA ((terminalMakerWinsFrom_terminal_iff hEnd₁).mp hWin))
        · obtain ⟨m, hm₁, hNext⟩ :=
            (terminalMakerWinsFrom_true_step_iff (Finset.ne_empty_iff_nonempty.mp hEnd₁)).mp hWin
          by_cases hm₂ : m ∈ B \ (A₂ ∪ C₂)
          · exact TerminalMakerWinsFrom.makerStep m hm₂ <|
              ih _ (hk ▸ Nat.add_lt_add (mb_card_left_lt hm₁) (mb_card_left_lt hm₂)) false
                (insert m A₁) C₁ (insert m A₂) C₂ rfl (Finset.insert_subset_insert m hA)
                (hC.trans (Finset.union_subset_union (Finset.subset_insert m A₂)
                  (Finset.Subset.refl _))) hNext
          · obtain ⟨m', hm'⟩ := hne₂
            exact TerminalMakerWinsFrom.makerStep m' hm' <|
              ih _ (hk ▸ Nat.add_lt_add (mb_card_left_lt hm₁) (mb_card_left_lt hm')) false
                (insert m A₁) C₁ (insert m' A₂) C₂ rfl
                (Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_of_mem (hMemA₂ m hm₁ hm₂),
                  hA.trans (Finset.subset_insert m' A₂)⟩)
                (hC.trans (Finset.union_subset_union (Finset.subset_insert m' A₂)
                  (Finset.Subset.refl _))) hNext

/-- Extra-stone monotonicity for upward-closed families. -/
theorem TerminalMakerWinsFrom.insert_left {B : Finset X} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {makerTurn : Bool} {A C : Finset X} (x : X) (h : TerminalMakerWinsFrom B ℱ makerTurn A C) :
    TerminalMakerWinsFrom B ℱ makerTurn (insert x A) C :=
  h.mono_state hℱ (Finset.subset_insert x A) Finset.subset_union_right

/-- For an upward-closed family `ℱ`, winning moving second implies winning moving first. -/
theorem SecondTerminalMakerWins.terminalMakerWins {B : Finset X} {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ)
    (h : SecondTerminalMakerWins B ℱ) : TerminalMakerWins B ℱ := by
  by_cases hB : B = ∅
  · subst hB; simpa using h
  · obtain ⟨m, hm⟩ : (B \ (∅ ∪ ∅)).Nonempty := by simpa using Finset.ne_empty_iff_nonempty.mp hB
    exact TerminalMakerWinsFrom.makerStep m hm (h.insert_left hℱ m)

/-! ### Embedding and Bijection Equivariance -/

section Equivariance
variable {Y : Type*} [DecidableEq Y]

private lemma mb_insert_map (f : X ↪ Y) (x : X) (S : Finset X) :
    insert (f x) (S.map f) = (insert x S).map f := by ext y; simp

private lemma mb_map_sdiff_union (f : X ↪ Y) (B A C : Finset X) :
    B.map f \ (A.map f ∪ C.map f) = (B \ (A ∪ C)).map f := by
  ext y; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro ⟨⟨x, hxB, rfl⟩, hN⟩
    exact ⟨x, ⟨hxB, fun h ↦ hN (h.elim (fun a ↦ .inl ⟨x, a, rfl⟩) (fun c ↦ .inr ⟨x, c, rfl⟩))⟩,
      rfl⟩
  · rintro ⟨x, ⟨hxB, hAC⟩, rfl⟩; refine ⟨⟨x, hxB, rfl⟩, ?_⟩
    rintro (⟨x', hx', hEq⟩ | ⟨x', hx', hEq⟩)
    · exact hAC (.inl (f.injective hEq ▸ hx'))
    · exact hAC (.inr (f.injective hEq ▸ hx'))

/-- Embedding equivariance of `Combinatorics.TerminalMakerWinsAnyPassFrom` on positions inside
`B`. -/
theorem terminalMakerWinsAnyPassFrom_map_iff_of_subset (f : X ↪ Y) {B : Finset X}
    {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S ⊆ B, S.map f ∈ ℱ' ↔ S ∈ ℱ) {makerTurn canPass : Bool}
    {A C : Finset X} (hA : A ⊆ B) (hC : C ⊆ B) :
    TerminalMakerWinsAnyPassFrom (B.map f) ℱ' makerTurn canPass (A.map f) (C.map f) ↔
      TerminalMakerWinsAnyPassFrom B ℱ makerTurn canPass A C := by
  suffices ∀ k : ℕ, ∀ mt cp : Bool, ∀ A C : Finset X,
      2 * (B \ (A ∪ C)).card + cp.toNat = k → A ⊆ B → C ⊆ B →
      (TerminalMakerWinsAnyPassFrom (B.map f) ℱ' mt cp (A.map f) (C.map f) ↔
        TerminalMakerWinsAnyPassFrom B ℱ mt cp A C) from this _ makerTurn canPass A C rfl hA hC
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro mt cp A C hk hA hC
    by_cases hEnd : B \ (A ∪ C) = ∅
    · have hEnd' : B.map f \ (A.map f ∪ C.map f) = ∅ := by
        rw [mb_map_sdiff_union, hEnd, Finset.map_empty]
      rw [terminalMakerWinsAnyPassFrom_terminal_iff hEnd',
        terminalMakerWinsAnyPassFrom_terminal_iff hEnd, hℱ A hA]
    · have hne : (B \ (A ∪ C)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEnd
      have hne' : (B.map f \ (A.map f ∪ C.map f)).Nonempty := by
        rw [mb_map_sdiff_union]; exact hne.map
      cases mt
      · cases cp
        · rw [terminalMakerWinsAnyPassFrom_false_false_step_iff hne',
            terminalMakerWinsAnyPassFrom_false_false_step_iff hne, mb_map_sdiff_union]
          simp only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
          refine forall₂_congr fun r hr ↦ ?_; rw [mb_insert_map]
          have hLt : 2 * (B \ (A ∪ insert r C)).card + false.toNat < k := by
            have := mb_card_right_lt hr; simp only [Bool.toNat_false] at hk ⊢; omega
          exact ih _ hLt true false A (insert r C) rfl hA
            (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hr).1, hC⟩)
        · rw [terminalMakerWinsAnyPassFrom_false_true_step_iff hne',
            terminalMakerWinsAnyPassFrom_false_true_step_iff hne, mb_map_sdiff_union]
          simp only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
          refine and_congr ?_ (forall₂_congr fun r hr ↦ ?_)
          · exact ih _ (by simp only [Bool.toNat_true, Bool.toNat_false] at hk ⊢; omega)
              true false A C rfl hA hC
          · rw [mb_insert_map]
            have hLt : 2 * (B \ (A ∪ insert r C)).card + true.toNat < k := by
              have := mb_card_right_lt hr; simp only [Bool.toNat_true] at hk ⊢; omega
            exact ih _ hLt true true A (insert r C) rfl hA
              (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hr).1, hC⟩)
      · rw [terminalMakerWinsAnyPassFrom_true_step_iff hne',
          terminalMakerWinsAnyPassFrom_true_step_iff hne,
          mb_map_sdiff_union]
        simp only [Finset.mem_map, exists_exists_and_eq_and]
        refine exists_congr fun m ↦ and_congr_right fun hm ↦ ?_; rw [mb_insert_map]
        have hLt : 2 * (B \ (insert m A ∪ C)).card + cp.toNat < k := by
          have := mb_card_left_lt hm; omega
        exact ih _ hLt false cp (insert m A) C rfl
          (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hm).1, hA⟩) hC

/-- Embedding equivariance of `Combinatorics.TerminalMakerWinsFrom` on positions contained in
`B`. -/
theorem terminalMakerWinsFrom_map_iff_of_subset (f : X ↪ Y) {B : Finset X} {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S ⊆ B, S.map f ∈ ℱ' ↔ S ∈ ℱ) {makerTurn : Bool}
    {A C : Finset X} (hA : A ⊆ B) (hC : C ⊆ B) :
    TerminalMakerWinsFrom (B.map f) ℱ' makerTurn (A.map f) (C.map f) ↔
      TerminalMakerWinsFrom B ℱ makerTurn A C := by
  simpa only [terminalMakerWinsAnyPassFrom_canPass_false_iff] using
    terminalMakerWinsAnyPassFrom_map_iff_of_subset f hℱ
      (makerTurn := makerTurn) (canPass := false) hA hC

/-- Embedding equivariance of `Combinatorics.TerminalBreakerWinsFrom` on positions contained in
`B`. -/
theorem terminalBreakerWinsFrom_map_iff_of_subset (f : X ↪ Y) {B : Finset X} {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S ⊆ B, S.map f ∈ ℱ' ↔ S ∈ ℱ) {makerTurn : Bool}
    {A C : Finset X} (hA : A ⊆ B) (hC : C ⊆ B) :
    TerminalBreakerWinsFrom (B.map f) ℱ' makerTurn (A.map f) (C.map f) ↔
      TerminalBreakerWinsFrom B ℱ makerTurn A C := by
  rw [terminalBreakerWinsFrom_iff_not_makerWinsFrom, terminalBreakerWinsFrom_iff_not_makerWinsFrom,
    terminalMakerWinsFrom_map_iff_of_subset f hℱ hA hC]

/-- Embedding equivariance of `Combinatorics.SecondTerminalMakerWinsPass`. -/
theorem secondTerminalMakerWinsPass_map_iff_of_subset (f : X ↪ Y) {B : Finset X}
    {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S ⊆ B, S.map f ∈ ℱ' ↔ S ∈ ℱ) :
    SecondTerminalMakerWinsPass (B.map f) ℱ' ↔ SecondTerminalMakerWinsPass B ℱ := by
  by_cases hB : B = ∅
  · subst hB; simpa [Finset.map_empty] using hℱ ∅ (Finset.Subset.refl _)
  · have hne : B.Nonempty := Finset.ne_empty_iff_nonempty.mp hB
    rw [secondTerminalMakerWinsPass_nonempty_iff hne.map,
      secondTerminalMakerWinsPass_nonempty_iff hne]
    simp only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun r hr ↦ ?_
    have hSing : ({r} : Finset X).map f = {f r} := by simp
    simpa [Finset.map_empty, hSing] using
      terminalMakerWinsAnyPassFrom_map_iff_of_subset f hℱ (makerTurn := true) (canPass := true)
        (Finset.empty_subset B) (Finset.singleton_subset_iff.mpr hr)

/-- Embedding equivariance of `Combinatorics.TerminalMakerWins`. -/
theorem terminalMakerWins_map_iff (f : X ↪ Y) {B : Finset X} {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)}
    (hℱ : ∀ S ⊆ B, S.map f ∈ ℱ' ↔ S ∈ ℱ) :
    TerminalMakerWins (B.map f) ℱ' ↔ TerminalMakerWins B ℱ := by
  simpa [terminalMakerWins_def, Finset.map_empty] using
    terminalMakerWinsFrom_map_iff_of_subset f hℱ (makerTurn := true) (Finset.empty_subset B)
      (Finset.empty_subset B)

/-- Embedding equivariance of `Combinatorics.SecondTerminalMakerWins`. -/
theorem secondTerminalMakerWins_map_iff (f : X ↪ Y) {B : Finset X} {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S ⊆ B, S.map f ∈ ℱ' ↔ S ∈ ℱ) :
    SecondTerminalMakerWins (B.map f) ℱ' ↔ SecondTerminalMakerWins B ℱ := by
  simpa [secondTerminalMakerWins_def, Finset.map_empty] using
    terminalMakerWinsFrom_map_iff_of_subset f hℱ (makerTurn := false) (Finset.empty_subset B)
      (Finset.empty_subset B)

/-- Bijection equivariance of `Combinatorics.SecondTerminalMakerWinsPass`. -/
theorem secondTerminalMakerWinsPass_map_iff (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S ⊆ B, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ) :
    SecondTerminalMakerWinsPass (B.map e.toEmbedding) ℱ' ↔ SecondTerminalMakerWinsPass B ℱ :=
  secondTerminalMakerWinsPass_map_iff_of_subset e.toEmbedding hℱ

end Equivariance

/-! ### Terminal Balanced-Bipartition Size Invariance -/

private lemma terminalMakerWinsFrom_iff_card_aux {B : Finset X} {ℱ : Set (Finset X)} :
    ∀ k : ℕ, ∀ mt : Bool, ∀ A C : Finset X, (B \ (A ∪ C)).card = k → A ⊆ B →
      (TerminalMakerWinsFrom B ℱ mt A C ↔
        TerminalMakerWinsFrom B {S | S ⊆ B ∧ S.card = A.card + (if mt then (k + 1) / 2 else k / 2) ∧
          S ∈ ℱ} mt A C) := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro mt A C hk hA
    by_cases hEnd : B \ (A ∪ C) = ∅
    · have hk0 : k = 0 := by rw [← hk, hEnd, Finset.card_empty]
      subst hk0
      rw [terminalMakerWinsFrom_terminal_iff hEnd, terminalMakerWinsFrom_terminal_iff hEnd]
      cases mt <;> simp [hA]
    · have hne : (B \ (A ∪ C)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEnd
      have hkPos : 0 < k := by rw [← hk]; exact Finset.card_pos.mpr hne
      cases mt
      · rw [terminalMakerWinsFrom_false_step_iff hne, terminalMakerWinsFrom_false_step_iff hne]
        refine forall₂_congr fun r hr ↦ ?_
        have hEq : k / 2 = (k - 1 + 1) / 2 := by omega
        simpa only [Bool.false_eq_true, ↓reduceIte, ← hEq] using
          ih (k - 1) (by omega) true A (insert r C) (by rw [mb_card_sdiff_right hr, hk]) hA
      · rw [terminalMakerWinsFrom_true_step_iff hne, terminalMakerWinsFrom_true_step_iff hne]
        refine exists_congr fun m ↦ and_congr_right fun hm ↦ ?_
        have hmS := Finset.mem_sdiff.mp hm
        have hmA : m ∉ A := fun hMem ↦ hmS.2 (Finset.mem_union_left _ hMem)
        have hEq : (insert m A).card + (k - 1) / 2 = A.card + (k + 1) / 2 := by
          rw [Finset.card_insert_of_notMem hmA]; omega
        simpa only [Bool.false_eq_true, ↓reduceIte, hEq] using
          ih (k - 1) (by omega) false (insert m A) C (by rw [mb_card_sdiff_left hm, hk])
            (Finset.insert_subset_iff.mpr ⟨hmS.1, hA⟩)

/-- Terminal balanced-size characterization for `Combinatorics.TerminalMakerWins`. -/
theorem terminalMakerWins_iff_card (B : Finset X) (ℱ : Set (Finset X)) :
    TerminalMakerWins B ℱ ↔
      TerminalMakerWins B {A | A ⊆ B ∧ A.card = (B.card + 1) / 2 ∧ A ∈ ℱ} := by
  simpa [terminalMakerWins_def] using
    terminalMakerWinsFrom_iff_card_aux (B := B) (ℱ := ℱ) B.card true ∅ ∅
      (by simp) (Finset.empty_subset B)

/-- Terminal balanced-size characterization for `Combinatorics.SecondTerminalMakerWins`. -/
theorem secondTerminalMakerWins_iff_card (B : Finset X) (ℱ : Set (Finset X)) :
    SecondTerminalMakerWins B ℱ ↔
      SecondTerminalMakerWins B {A | A ⊆ B ∧ A.card = B.card / 2 ∧ A ∈ ℱ} := by
  simpa [secondTerminalMakerWins_def] using
    terminalMakerWinsFrom_iff_card_aux (B := B) (ℱ := ℱ) B.card false ∅ ∅
      (by simp) (Finset.empty_subset B)

private lemma terminalMakerWinsAnyPassFrom_iff_card_aux {B : Finset X} {ℱ : Set (Finset X)} :
    ∀ n : ℕ, ∀ mt : Bool, ∀ A C : Finset X, (B \ (A ∪ C)).card = n → A ⊆ B →
      (TerminalMakerWinsAnyPassFrom B ℱ mt true A C ↔
        TerminalMakerWinsAnyPassFrom B {S | S ⊆ B ∧
          (if mt then (S.card = A.card + (n + 1) / 2 ∨ S.card = A.card + n / 2 + 1)
           else (S.card = A.card + n / 2 ∨ S.card = A.card + (n + 1) / 2)) ∧ S ∈ ℱ}
          mt true A C) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro mt A C hn hA
    by_cases hEnd : B \ (A ∪ C) = ∅
    · have hn0 : n = 0 := by rw [← hn, hEnd, Finset.card_empty]
      subst hn0
      rw [terminalMakerWinsAnyPassFrom_terminal_iff hEnd,
        terminalMakerWinsAnyPassFrom_terminal_iff hEnd]
      cases mt <;> simp [hA]
    · have hne : (B \ (A ∪ C)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEnd
      have hnPos : 0 < n := by rw [← hn]; exact Finset.card_pos.mpr hne
      cases mt
      · rw [terminalMakerWinsAnyPassFrom_false_true_step_iff hne,
          terminalMakerWinsAnyPassFrom_false_true_step_iff hne]
        refine and_congr ?_ (forall₂_congr fun r hr ↦ ?_)
        · rw [terminalMakerWinsAnyPassFrom_canPass_false_iff,
            terminalMakerWinsAnyPassFrom_canPass_false_iff]
          let ℱ' : Set (Finset X) :=
            {S | S ⊆ B ∧ (S.card = A.card + n / 2 ∨ S.card = A.card + (n + 1) / 2) ∧ S ∈ ℱ}
          have hL := terminalMakerWinsFrom_iff_card_aux (B := B) (ℱ := ℱ) n true A C hn hA
          have hR := terminalMakerWinsFrom_iff_card_aux (B := B) (ℱ := ℱ') n true A C hn hA
          have hEq : {S : Finset X | S ⊆ B ∧ S.card = A.card + (n + 1) / 2 ∧ S ∈ ℱ} =
              {S : Finset X | S ⊆ B ∧ S.card = A.card + (n + 1) / 2 ∧ S ∈ ℱ'} := by
            ext S; simp only [Set.mem_ofPred_eq, ℱ']; tauto
          simp only [Bool.false_eq_true, ↓reduceIte] at hL hR ⊢
          exact hL.trans
            ((congrArg (fun G ↦ TerminalMakerWinsFrom B G true A C) hEq).to_iff.trans hR.symm)
        · have h1 : A.card + (n - 1 + 1) / 2 = A.card + n / 2 := by omega
          have h2 : A.card + (n - 1) / 2 + 1 = A.card + (n + 1) / 2 := by omega
          simpa only [Bool.false_eq_true, ↓reduceIte, h1, h2] using
            ih (n - 1) (by omega) true A (insert r C) (by rw [mb_card_sdiff_right hr, hn]) hA
      · rw [terminalMakerWinsAnyPassFrom_true_step_iff hne,
          terminalMakerWinsAnyPassFrom_true_step_iff hne]
        refine exists_congr fun m ↦ and_congr_right fun hm ↦ ?_
        have hmS := Finset.mem_sdiff.mp hm
        have hmA : m ∉ A := fun hMem ↦ hmS.2 (Finset.mem_union_left _ hMem)
        have h1 : (insert m A).card + (n - 1) / 2 = A.card + (n + 1) / 2 := by
          rw [Finset.card_insert_of_notMem hmA]; omega
        have h2 : (insert m A).card + (n - 1 + 1) / 2 = A.card + n / 2 + 1 := by
          rw [Finset.card_insert_of_notMem hmA]; omega
        simpa only [Bool.false_eq_true, ↓reduceIte, h1, h2] using
          ih (n - 1) (by omega) false (insert m A) C (by rw [mb_card_sdiff_left hm, hn])
            (Finset.insert_subset_iff.mpr ⟨hmS.1, hA⟩)

/-- Terminal balanced-size characterization for `Combinatorics.SecondTerminalMakerWinsPass`: every
reachable terminal Maker set `A` has `A.card = B.card / 2` or `A.card = (B.card + 1) / 2`. -/
theorem secondTerminalMakerWinsPass_iff_card (B : Finset X) (ℱ : Set (Finset X)) :
    SecondTerminalMakerWinsPass B ℱ ↔
      SecondTerminalMakerWinsPass B
        {A | A ⊆ B ∧ (A.card = B.card / 2 ∨ A.card = (B.card + 1) / 2) ∧ A ∈ ℱ} := by
  by_cases hB : B = ∅
  · subst hB; simp
  · have hne : B.Nonempty := Finset.ne_empty_iff_nonempty.mp hB
    have hPos : 0 < B.card := Finset.card_pos.mpr hne
    rw [secondTerminalMakerWinsPass_nonempty_iff hne, secondTerminalMakerWinsPass_nonempty_iff hne]
    refine forall₂_congr fun r hr ↦ ?_
    have hCard : (B \ (∅ ∪ {r})).card = B.card - 1 := by
      rw [Finset.empty_union, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hr]
    have h1 : (B.card - 1 + 1) / 2 = B.card / 2 := by omega
    have h2 : (B.card - 1) / 2 + 1 = (B.card + 1) / 2 := by omega
    simpa only [↓reduceIte, Finset.card_empty, zero_add, h1, h2] using
      terminalMakerWinsAnyPassFrom_iff_card_aux (B := B) (ℱ := ℱ) (B.card - 1) true ∅ {r}
        hCard (Finset.empty_subset B)

/-! ### Hales–Jewett Pairing Criterion for Breaker -/

private lemma mb_pairing_filter_cov {B C : Finset X} {ℱ : Set (Finset X)}
    {P : Finset (Finset X)} {r : X} (hPCov : ∀ W ∈ ℱ, W ⊆ B \ C → ∃ p ∈ P, p ⊆ W) :
    ∀ W ∈ ℱ, W ⊆ B \ insert r C → ∃ p ∈ P.filter (fun p ↦ r ∉ p), p ⊆ W := by
  intro W hW hWSub
  obtain ⟨p, hpP, hpW⟩ := hPCov W hW fun x hx ↦
    have hxS := Finset.mem_sdiff.mp (hWSub hx)
    Finset.mem_sdiff.mpr ⟨hxS.1, fun hxC ↦ hxS.2 (Finset.mem_insert_of_mem hxC)⟩
  exact ⟨p, Finset.mem_filter.mpr ⟨hpP, fun hrp ↦
    (Finset.mem_sdiff.mp (hWSub (hpW hrp))).2 (Finset.mem_insert_self r C)⟩, hpW⟩

/-- **Hales–Jewett Pairing Criterion for Maker–Breaker Games**. -/
theorem terminalBreakerWinsFrom_of_pairing {B : Finset X} {ℱ : Set (Finset X)} {makerTurn : Bool}
    {A C : Finset X} (hAC : A ⊆ B \ C) (P : Finset (Finset X)) (hSub : ∀ p ∈ P, p ⊆ B \ (A ∪ C))
    (hCard : ∀ p ∈ P, p.card = 2) (hDisj : (P : Set (Finset X)).PairwiseDisjoint id)
    (hCov : ∀ W ∈ ℱ, W ⊆ B \ C → ∃ p ∈ P, p ⊆ W) : TerminalBreakerWinsFrom B ℱ makerTurn A C := by
  suffices ∀ k : ℕ, ∀ mt : Bool, ∀ A C : Finset X, ∀ P : Finset (Finset X),
      (B \ (A ∪ C)).card = k → A ⊆ B \ C → (∀ p ∈ P, p ⊆ B \ (A ∪ C)) → (∀ p ∈ P, p.card = 2) →
      (P : Set (Finset X)).PairwiseDisjoint id → (∀ W ∈ ℱ, W ⊆ B \ C → ∃ p ∈ P, p ⊆ W) →
      TerminalBreakerWinsFrom B ℱ mt A C from this _ makerTurn A C P rfl hAC hSub hCard hDisj hCov
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro mt A C P hk hAC hPSub hPCard hPDisj hPCov
    by_cases hEnd : B \ (A ∪ C) = ∅
    · refine TerminalBreakerWinsFrom.terminal hEnd fun hWin ↦ ?_
      obtain ⟨p, hpP, _⟩ := hPCov A hWin hAC
      have hLe := Finset.card_le_card (hEnd ▸ hPSub p hpP)
      have := hPCard p hpP; simp only [Finset.card_empty] at hLe; omega
    · have hne : (B \ (A ∪ C)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEnd
      cases mt
      · obtain ⟨r, hr⟩ := hne; refine TerminalBreakerWinsFrom.breakerStep r hr ?_
        have hrS := Finset.mem_sdiff.mp hr
        have hAC' : A ⊆ B \ insert r C := fun x hx ↦ Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp (hAC hx)).1, fun hM ↦ (Finset.mem_insert.mp hM).elim
            (fun hE ↦ hrS.2 (Finset.mem_union_left _ (hE ▸ hx)))
            (fun hC ↦ (Finset.mem_sdiff.mp (hAC hx)).2 hC)⟩
        let P' := P.filter (fun p ↦ r ∉ p)
        have hP'Sub : ∀ p ∈ P', p ⊆ B \ (A ∪ insert r C) := fun p hp x hx ↦ by
          obtain ⟨hpP, hrp⟩ := Finset.mem_filter.mp hp
          have hxS := Finset.mem_sdiff.mp (hPSub p hpP hx)
          refine Finset.mem_sdiff.mpr ⟨hxS.1, fun hU ↦ (Finset.mem_union.mp hU).elim
            (fun h ↦ hxS.2 (Finset.mem_union_left _ h)) fun h ↦
              (Finset.mem_insert.mp h).elim (fun hE ↦ hrp (hE ▸ hx))
                (fun hC ↦ hxS.2 (Finset.mem_union_right _ hC))⟩
        exact ih _ (hk ▸ mb_card_right_lt hr) true A (insert r C) P' rfl hAC' hP'Sub
          (fun p hp ↦ hPCard p (Finset.mem_filter.mp hp).1)
          (hPDisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
          (mb_pairing_filter_cov hPCov)
      · refine TerminalBreakerWinsFrom.makerStep hne fun m hm ↦ ?_
        have hmS := Finset.mem_sdiff.mp hm
        by_cases hEnd' : B \ (insert m A ∪ C) = ∅
        · refine TerminalBreakerWinsFrom.terminal hEnd' fun hWin ↦ ?_
          obtain ⟨p, hpP, hpSub⟩ := hPCov (insert m A) hWin (Finset.insert_subset_iff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hmS.1, fun hC ↦ hmS.2 (Finset.mem_union_right _ hC)⟩, hAC⟩)
          have hSing : p ⊆ {m} := fun x hx ↦ (Finset.mem_insert.mp (hpSub hx)).elim
            (fun hE ↦ hE ▸ Finset.mem_singleton_self m)
            (fun hA ↦ absurd (Finset.mem_union_left _ hA) (Finset.mem_sdiff.mp (hPSub p hpP hx)).2)
          have hLe := (Finset.card_le_card hSing).trans (Finset.card_singleton m).le
          have := hPCard p hpP; omega
        · have hStep : ∀ r ∈ B \ (insert m A ∪ C), (∀ p ∈ P, r ∉ p → m ∉ p) →
              TerminalBreakerWinsFrom B ℱ true (insert m A) (insert r C) := by
            intro r hr hNoM; have hrS := Finset.mem_sdiff.mp hr
            have hAC' : insert m A ⊆ B \ insert r C := fun x hx ↦ Finset.mem_sdiff.mpr
              ⟨(Finset.mem_insert.mp hx).elim (fun hE ↦ hE ▸ hmS.1)
                (fun hA ↦ (Finset.mem_sdiff.mp (hAC hA)).1),
               fun hM ↦ (Finset.mem_insert.mp hM).elim
                (fun hE ↦ hrS.2 (Finset.mem_union_left _ (hE ▸ hx)))
                ((Finset.mem_insert.mp hx).elim
                  (fun hE hC ↦ hmS.2 (Finset.mem_union_right _ (hE ▸ hC)))
                  (fun hA ↦ (Finset.mem_sdiff.mp (hAC hA)).2))⟩
            let P' := P.filter (fun p ↦ r ∉ p)
            have hP'Sub : ∀ p ∈ P', p ⊆ B \ (insert m A ∪ insert r C) := fun p hp x hx ↦ by
              obtain ⟨hpP, hrp⟩ := Finset.mem_filter.mp hp
              have hxS := Finset.mem_sdiff.mp (hPSub p hpP hx)
              refine Finset.mem_sdiff.mpr ⟨hxS.1, fun hU ↦ (Finset.mem_union.mp hU).elim
                (fun h ↦ (Finset.mem_insert.mp h).elim (fun hE ↦ hNoM p hpP hrp (hE ▸ hx))
                  (fun hA ↦ hxS.2 (Finset.mem_union_left _ hA)))
                (fun h ↦ (Finset.mem_insert.mp h).elim (fun hE ↦ hrp (hE ▸ hx))
                  (fun hC ↦ hxS.2 (Finset.mem_union_right _ hC)))⟩
            exact ih _ (hk ▸ (mb_card_right_lt hr).trans (mb_card_left_lt hm)) true (insert m A)
              (insert r C) P' rfl hAC' hP'Sub (fun p hp ↦ hPCard p (Finset.mem_filter.mp hp).1)
              (hPDisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
              (mb_pairing_filter_cov hPCov)
          by_cases hHit : ∃ p₀ ∈ P, m ∈ p₀
          · obtain ⟨p₀, hp₀P, hmp₀⟩ := hHit; have hCard2 := hPCard p₀ hp₀P
            obtain ⟨r, hrEr⟩ := Finset.card_pos.mp
              (show 0 < (p₀.erase m).card by rw [Finset.card_erase_of_mem hmp₀, hCard2]; omega)
            obtain ⟨hrm, hrp₀⟩ := Finset.mem_erase.mp hrEr
            have hrSdiff : r ∈ B \ (insert m A ∪ C) := by
              rw [mb_sdiff_insert_left]; exact Finset.mem_erase.mpr ⟨hrm, hPSub p₀ hp₀P hrp₀⟩
            exact TerminalBreakerWinsFrom.breakerStep r hrSdiff (hStep r hrSdiff fun p hp hrp hmp ↦
              Finset.disjoint_left.mp (hPDisj hp hp₀P fun hEq ↦ hrp (hEq ▸ hrp₀)) hmp hmp₀)
          · push Not at hHit; obtain ⟨r, hr⟩ := Finset.ne_empty_iff_nonempty.mp hEnd'
            exact TerminalBreakerWinsFrom.breakerStep r hr (hStep r hr fun p hp _ ↦ hHit p hp)

/-- Hales–Jewett pairing criterion from the empty board (Maker starts). -/
theorem terminalBreakerWins_of_pairing {B : Finset X} {ℱ : Set (Finset X)} (P : Finset (Finset X))
    (hSub : ∀ p ∈ P, p ⊆ B) (hCard : ∀ p ∈ P, p.card = 2)
    (hDisj : (P : Set (Finset X)).PairwiseDisjoint id)
    (hCov : ∀ W ∈ ℱ, W ⊆ B → ∃ p ∈ P, p ⊆ W) : TerminalBreakerWins B ℱ :=
  terminalBreakerWinsFrom_of_pairing (Finset.empty_subset _) P
    (by simpa only [Finset.empty_union, Finset.sdiff_empty] using hSub) hCard hDisj
    (by simpa only [Finset.sdiff_empty] using hCov)

/-- Hales–Jewett pairing criterion from the empty board (Breaker starts). -/
theorem firstTerminalBreakerWins_of_pairing {B : Finset X} {ℱ : Set (Finset X)}
    (P : Finset (Finset X))
    (hSub : ∀ p ∈ P, p ⊆ B) (hCard : ∀ p ∈ P, p.card = 2)
    (hDisj : (P : Set (Finset X)).PairwiseDisjoint id)
    (hCov : ∀ W ∈ ℱ, W ⊆ B → ∃ p ∈ P, p ⊆ W) : FirstTerminalBreakerWins B ℱ :=
  terminalBreakerWinsFrom_of_pairing (Finset.empty_subset _) P
    (by simpa only [Finset.empty_union, Finset.sdiff_empty] using hSub) hCard hDisj
    (by simpa only [Finset.sdiff_empty] using hCov)

/-! ### Disjoint-Board Follow-the-Leader Decomposition Theorems -/

private lemma terminalMakerWinsFrom_union_exhausted {B₁ B₂ : Finset X} {ℱ ℱ₂ : Set (Finset X)}
    (hD : Disjoint B₁ B₂) {A₁ C₁ : Finset X} (hA₁ : A₁ ⊆ B₁) (hC₁ : C₁ ⊆ B₁)
    (hEnd₁ : B₁ \ (A₁ ∪ C₁) = ∅) (hJoin : ∀ A₂ ⊆ B₂, A₂ ∈ ℱ₂ → A₁ ∪ A₂ ∈ ℱ) :
    ∀ k : ℕ, ∀ mt : Bool, ∀ A₂ C₂ : Finset X, (B₂ \ (A₂ ∪ C₂)).card = k → A₂ ⊆ B₂ → C₂ ⊆ B₂ →
      TerminalMakerWinsFrom B₂ ℱ₂ mt A₂ C₂ →
      TerminalMakerWinsFrom (B₁ ∪ B₂) ℱ mt (A₁ ∪ A₂) (C₁ ∪ C₂) := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro mt A₂ C₂ hk hA₂ hC₂ hW₂
    have hU : (B₁ ∪ B₂) \ ((A₁ ∪ A₂) ∪ (C₁ ∪ C₂)) = B₂ \ (A₂ ∪ C₂) := by
      rw [mb_sdiff_union_disj hD hA₁ hC₁ hA₂ hC₂, hEnd₁, Finset.empty_union]
    by_cases hEnd₂ : B₂ \ (A₂ ∪ C₂) = ∅
    · exact TerminalMakerWinsFrom.terminal (hU.trans hEnd₂)
        (hJoin A₂ hA₂ ((terminalMakerWinsFrom_terminal_iff hEnd₂).mp hW₂))
    · have hne₂ : (B₂ \ (A₂ ∪ C₂)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEnd₂
      cases mt
      · refine TerminalMakerWinsFrom.breakerStep (hU.symm ▸ hne₂) fun r hr ↦ ?_
        have hr₂ : r ∈ B₂ \ (A₂ ∪ C₂) := hU ▸ hr; rw [← Finset.union_insert]
        exact ih _ (hk ▸ mb_card_right_lt hr₂) true A₂ (insert r C₂) rfl hA₂
          (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hr₂).1, hC₂⟩)
          ((terminalMakerWinsFrom_false_step_iff hne₂).mp hW₂ r hr₂)
      · obtain ⟨m, hm₂, hW₂'⟩ := (terminalMakerWinsFrom_true_step_iff hne₂).mp hW₂
        refine TerminalMakerWinsFrom.makerStep m (hU.symm ▸ hm₂) ?_; rw [← Finset.union_insert]
        exact ih _ (hk ▸ mb_card_left_lt hm₂) false (insert m A₂) C₂ rfl
          (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hm₂).1, hA₂⟩) hC₂ hW₂'

/-- **Maker's Even-Subgame Follow-the-Leader Theorem**: if `B₁` and `B₂` are disjoint with
`B₁.Nonempty` and `Even B₂.card`, Maker wins `(B₁, ℱ₁)` moving first, and Maker wins `(B₂, ℱ₂)`
both moving first and in the Breaker-starts pass-once game, then Maker wins `(B₁ ∪ B₂, ℱ)` moving
first whenever `A₁ ∈ ℱ₁` and `A₂ ∈ ℱ₂` (with `Aᵢ ⊆ Bᵢ`) imply `A₁ ∪ A₂ ∈ ℱ`. -/
theorem terminalMakerWins_union_of_even_card {B₁ B₂ : Finset X} {ℱ₁ ℱ₂ ℱ : Set (Finset X)}
    (hDisj : Disjoint B₁ B₂) (hB₁ : B₁.Nonempty) (hEven : Even B₂.card)
    (hM₁ : TerminalMakerWins B₁ ℱ₁) (hM₂ : TerminalMakerWins B₂ ℱ₂)
    (hP₂ : SecondTerminalMakerWinsPass B₂ ℱ₂)
    (hJoin : ∀ A₁ ⊆ B₁, ∀ A₂ ⊆ B₂, A₁ ∈ ℱ₁ → A₂ ∈ ℱ₂ → A₁ ∪ A₂ ∈ ℱ) :
    TerminalMakerWins (B₁ ∪ B₂) ℱ := by
  have hMain : ∀ k : ℕ, ∀ A₁ C₁ A₂ C₂ : Finset X,
      (B₁ \ (A₁ ∪ C₁)).card + (B₂ \ (A₂ ∪ C₂)).card = k →
      A₁ ⊆ B₁ → C₁ ⊆ B₁ → A₂ ⊆ B₂ → C₂ ⊆ B₂ → Even (B₂ \ (A₂ ∪ C₂)).card →
      TerminalMakerWinsFrom B₁ ℱ₁ false A₁ C₁ →
      TerminalMakerWinsAnyPassFrom B₂ ℱ₂ false true A₂ C₂ →
      TerminalMakerWinsFrom (B₁ ∪ B₂) ℱ false (A₁ ∪ A₂) (C₁ ∪ C₂) := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro A₁ C₁ A₂ C₂ hk hA₁ hC₁ hA₂ hC₂ hEv hW₁ hW₂
      have hU := mb_sdiff_union_disj hDisj hA₁ hC₁ hA₂ hC₂
      by_cases hEnd : (B₁ ∪ B₂) \ ((A₁ ∪ A₂) ∪ (C₁ ∪ C₂)) = ∅
      · rw [hU, Finset.union_eq_empty] at hEnd
        exact TerminalMakerWinsFrom.terminal (by rw [hU, hEnd.1, hEnd.2, Finset.empty_union])
          (hJoin A₁ hA₁ A₂ hA₂ ((terminalMakerWinsFrom_terminal_iff hEnd.1).mp hW₁)
            ((terminalMakerWinsAnyPassFrom_terminal_iff hEnd.2).mp hW₂))
      · refine TerminalMakerWinsFrom.breakerStep
          (Finset.ne_empty_iff_nonempty.mp hEnd) fun r hr ↦ ?_
        rw [hU, Finset.mem_union] at hr; rcases hr with hr₁ | hr₂
        · have hW₁' := (terminalMakerWinsFrom_false_step_iff ⟨r, hr₁⟩).mp hW₁ r hr₁
          have hC₁' : insert r C₁ ⊆ B₁ := Finset.insert_subset_iff.mpr
            ⟨(Finset.mem_sdiff.mp hr₁).1, hC₁⟩
          rw [← Finset.insert_union]
          by_cases hEnd₁' : B₁ \ (A₁ ∪ insert r C₁) = ∅
          · have hWin₁ : A₁ ∈ ℱ₁ := (terminalMakerWinsFrom_terminal_iff hEnd₁').mp hW₁'
            by_cases hEnd₂ : B₂ \ (A₂ ∪ C₂) = ∅
            · exact TerminalMakerWinsFrom.terminal
                (by rw [mb_sdiff_union_disj hDisj hA₁ hC₁' hA₂ hC₂, hEnd₁', hEnd₂,
                  Finset.empty_union])
                (hJoin A₁ hA₁ A₂ hA₂ hWin₁
                  ((terminalMakerWinsAnyPassFrom_terminal_iff hEnd₂).mp hW₂))
            · have hPass : TerminalMakerWinsFrom B₂ ℱ₂ true A₂ C₂ :=
                terminalMakerWinsAnyPassFrom_canPass_false_iff.mp
                  ((terminalMakerWinsAnyPassFrom_false_true_step_iff
                    (Finset.ne_empty_iff_nonempty.mp hEnd₂)).mp hW₂).1
              exact terminalMakerWinsFrom_union_exhausted hDisj hA₁ hC₁' hEnd₁'
                (fun A₂' hA₂' hWin₂' ↦ hJoin A₁ hA₁ A₂' hA₂' hWin₁ hWin₂')
                _ true A₂ C₂ rfl hA₂ hC₂ hPass
          · obtain ⟨m₁, hm₁, hW₁''⟩ :=
              (terminalMakerWinsFrom_true_step_iff
                (Finset.ne_empty_iff_nonempty.mp hEnd₁')).mp hW₁'
            refine TerminalMakerWinsFrom.makerStep m₁ (by
              rw [mb_sdiff_union_disj hDisj hA₁ hC₁' hA₂ hC₂]; exact Finset.mem_union_left _ hm₁) ?_
            rw [← Finset.insert_union]
            exact ih _ (hk ▸ Nat.add_lt_add_right
              ((mb_card_left_lt hm₁).trans (mb_card_right_lt hr₁)) _)
              (insert m₁ A₁) (insert r C₁) A₂ C₂ rfl
              (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hm₁).1, hA₁⟩) hC₁' hA₂ hC₂
              hEv hW₁'' hW₂
        · have hne₂ : (B₂ \ (A₂ ∪ C₂)).Nonempty := ⟨r, hr₂⟩
          have hW₂' := ((terminalMakerWinsAnyPassFrom_false_true_step_iff hne₂).mp hW₂).2 r hr₂
          have hC₂' : insert r C₂ ⊆ B₂ := Finset.insert_subset_iff.mpr
            ⟨(Finset.mem_sdiff.mp hr₂).1, hC₂⟩
          have hPos : 0 < (B₂ \ (A₂ ∪ C₂)).card := Finset.card_pos.mpr hne₂
          obtain ⟨t, ht⟩ := hEv
          have hCard₂' : (B₂ \ (A₂ ∪ insert r C₂)).card = 2 * t - 1 := by
            rw [mb_card_sdiff_right hr₂]; omega
          obtain ⟨m₂, hm₂, hW₂''⟩ :=
            (terminalMakerWinsAnyPassFrom_true_step_iff (Finset.card_pos.mp (by omega))).mp hW₂'
          rw [← Finset.union_insert]
          refine TerminalMakerWinsFrom.makerStep m₂ (by
            rw [mb_sdiff_union_disj hDisj hA₁ hC₁ hA₂ hC₂']; exact Finset.mem_union_right _ hm₂) ?_
          rw [← Finset.union_insert]
          exact ih _ (hk ▸ Nat.add_lt_add_left
            ((mb_card_left_lt hm₂).trans (mb_card_right_lt hr₂)) _)
            A₁ C₁ (insert m₂ A₂) (insert r C₂) rfl hA₁ hC₁
            (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hm₂).1, hA₂⟩) hC₂'
            ⟨t - 1, by rw [mb_card_sdiff_left hm₂, hCard₂']; omega⟩ hW₁ hW₂''
  obtain ⟨m₁, hm₁, hW₁⟩ := (terminalMakerWinsFrom_true_step_iff (by simpa using hB₁)).mp hM₁
  have hm₁B₁ : m₁ ∈ B₁ := (Finset.mem_sdiff.mp hm₁).1
  refine TerminalMakerWinsFrom.makerStep m₁ (by simpa using Finset.mem_union_left B₂ hm₁B₁) ?_
  simpa using hMain _ {m₁} ∅ ∅ ∅ rfl (Finset.singleton_subset_iff.mpr hm₁B₁)
    (Finset.empty_subset B₁) (Finset.empty_subset B₂) (Finset.empty_subset B₂)
    (by simpa using hEven) (by simpa using hW₁)
    ((terminalMakerWinsAnyPassFrom_false_true_empty_iff B₂ ℱ₂).mpr ⟨hM₂, hP₂⟩)

private lemma terminalBreakerWinsFrom_union_pair_resolved {B₁ : Finset X} {u v : X}
    {ℱ₁ ℱ : Set (Finset X)}
    (hD : Disjoint B₁ {u, v})
    (hJoin : ∀ A ⊆ B₁ ∪ {u, v}, A ∩ B₁ ∉ ℱ₁ → (A ∩ {u, v}).card = 1 → A ∉ ℱ) :
    ∀ k : ℕ, ∀ A₁ C₁ A₂ C₂ : Finset X, (B₁ \ (A₁ ∪ C₁)).card = k → A₁ ⊆ B₁ → C₁ ⊆ B₁ →
      A₂ ⊆ {u, v} → C₂ ⊆ {u, v} → A₂.card = 1 → {u, v} \ (A₂ ∪ C₂) = ∅ →
      TerminalBreakerWinsFrom B₁ ℱ₁ true A₁ C₁ →
      TerminalBreakerWinsFrom (B₁ ∪ {u, v}) ℱ true (A₁ ∪ A₂) (C₁ ∪ C₂) := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A₁ C₁ A₂ C₂ hk hA₁ hC₁ hA₂ hC₂ hCardA₂ hEnd₂ hB₁
    have hU : (B₁ ∪ {u, v}) \ ((A₁ ∪ A₂) ∪ (C₁ ∪ C₂)) = B₁ \ (A₁ ∪ C₁) := by
      rw [mb_sdiff_union_disj hD hA₁ hC₁ hA₂ hC₂, hEnd₂, Finset.union_empty]
    by_cases hEnd₁ : B₁ \ (A₁ ∪ C₁) = ∅
    · exact TerminalBreakerWinsFrom.terminal (hU.trans hEnd₁) <|
        hJoin (A₁ ∪ A₂) (Finset.union_subset_union hA₁ hA₂)
          (by
            rw [mb_inter_left hD hA₁ hA₂]
            exact (terminalBreakerWinsFrom_terminal_iff hEnd₁).mp hB₁)
          (by rw [mb_inter_right hD hA₁ hA₂]; exact hCardA₂)
    · have hne₁ : (B₁ \ (A₁ ∪ C₁)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEnd₁
      refine TerminalBreakerWinsFrom.makerStep (hU.symm ▸ hne₁) fun m hm ↦ ?_
      have hm₁ : m ∈ B₁ \ (A₁ ∪ C₁) := hU ▸ hm
      have hB₁' := (terminalBreakerWinsFrom_true_step_iff hne₁).mp hB₁ m hm₁
      have hA₁' : insert m A₁ ⊆ B₁ := Finset.insert_subset_iff.mpr
        ⟨(Finset.mem_sdiff.mp hm₁).1, hA₁⟩
      rw [← Finset.insert_union]
      have hU' : (B₁ ∪ {u, v}) \ ((insert m A₁ ∪ A₂) ∪ (C₁ ∪ C₂)) = B₁ \ (insert m A₁ ∪ C₁) := by
        rw [mb_sdiff_union_disj hD hA₁' hC₁ hA₂ hC₂, hEnd₂, Finset.union_empty]
      by_cases hEnd₁' : B₁ \ (insert m A₁ ∪ C₁) = ∅
      · exact TerminalBreakerWinsFrom.terminal (hU'.trans hEnd₁') <|
          hJoin (insert m A₁ ∪ A₂) (Finset.union_subset_union hA₁' hA₂)
            (by
              rw [mb_inter_left hD hA₁' hA₂]
              exact (terminalBreakerWinsFrom_terminal_iff hEnd₁').mp hB₁')
            (by rw [mb_inter_right hD hA₁' hA₂]; exact hCardA₂)
      · obtain ⟨r, hr₁, hB₁''⟩ :=
          (terminalBreakerWinsFrom_false_step_iff (Finset.ne_empty_iff_nonempty.mp hEnd₁')).mp hB₁'
        refine TerminalBreakerWinsFrom.breakerStep r (hU'.symm ▸ hr₁) ?_; rw [← Finset.insert_union]
        exact ih _ (hk ▸ (mb_card_right_lt hr₁).trans (mb_card_left_lt hm₁)) (insert m A₁)
          (insert r C₁) A₂ C₂ rfl hA₁'
          (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hr₁).1, hC₁⟩)
          hA₂ hC₂ hCardA₂ hEnd₂ hB₁''

/-- **Breaker's Pair-Extension Theorem**: if `B₁` is disjoint from `{u, v}` (`u ≠ v`),
`B₁.Nonempty`, and Breaker wins `(B₁, ℱ₁)` when Maker starts, then when Maker starts on
`B₁ ∪ {u, v}`, Breaker forces `A ∩ B₁ ∉ ℱ₁` and `(A ∩ {u, v}).card = 1`. -/
theorem terminalBreakerWins_union_pair {B₁ : Finset X} {u v : X} {ℱ₁ ℱ : Set (Finset X)}
    (hDisj : Disjoint B₁ {u, v}) (_hB₁ : B₁.Nonempty) (huv : u ≠ v) (hB : TerminalBreakerWins B₁ ℱ₁)
    (hJoin : ∀ A ⊆ B₁ ∪ {u, v}, A ∩ B₁ ∉ ℱ₁ → (A ∩ {u, v}).card = 1 → A ∉ ℱ) :
    TerminalBreakerWins (B₁ ∪ {u, v}) ℱ := by
  suffices ∀ k : ℕ, ∀ A₁ C₁ : Finset X, (B₁ \ (A₁ ∪ C₁)).card = k → A₁ ⊆ B₁ → C₁ ⊆ B₁ →
      TerminalBreakerWinsFrom B₁ ℱ₁ true A₁ C₁ →
      TerminalBreakerWinsFrom (B₁ ∪ {u, v}) ℱ true A₁ C₁ from
    this _ ∅ ∅ rfl (Finset.empty_subset B₁) (Finset.empty_subset B₁) hB
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A₁ C₁ hk hA₁ hC₁ hB₁
    have hU : (B₁ ∪ {u, v}) \ (A₁ ∪ C₁) = (B₁ \ (A₁ ∪ C₁)) ∪ {u, v} := by
      simpa using mb_sdiff_union_disj hDisj hA₁ hC₁
        (Finset.empty_subset {u, v}) (Finset.empty_subset {u, v})
    refine TerminalBreakerWinsFrom.makerStep
      (by rw [hU]; exact ⟨u, Finset.mem_union_right _ (Finset.mem_insert_self u {v})⟩) fun m hm ↦ ?_
    rw [hU, Finset.mem_union] at hm; rcases hm with hm₁ | hm₂
    · have hB₁' := (terminalBreakerWinsFrom_true_step_iff ⟨m, hm₁⟩).mp hB₁ m hm₁
      have hA₁' : insert m A₁ ⊆ B₁ := Finset.insert_subset_iff.mpr
        ⟨(Finset.mem_sdiff.mp hm₁).1, hA₁⟩
      have hU' : (B₁ ∪ {u, v}) \ (insert m A₁ ∪ C₁) = (B₁ \ (insert m A₁ ∪ C₁)) ∪ {u, v} := by
        simpa using mb_sdiff_union_disj hDisj hA₁' hC₁
          (Finset.empty_subset {u, v}) (Finset.empty_subset {u, v})
      by_cases hEnd₁' : B₁ \ (insert m A₁ ∪ C₁) = ∅
      · refine TerminalBreakerWinsFrom.breakerStep u
          (by rw [hU']; exact Finset.mem_union_right _ (Finset.mem_insert_self u {v})) ?_
        have hP : ({u, v} : Finset X) \ (∅ ∪ {u}) = {v} := by
          ext x; simp only [Finset.empty_union, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun hx ↦ ⟨.inr hx, hx ▸ huv.symm⟩⟩
        have hU'' : (B₁ ∪ {u, v}) \ (insert m A₁ ∪ insert u C₁) = {v} := by
          have h := mb_sdiff_union_disj hDisj hA₁' hC₁ (Finset.empty_subset {u, v})
            (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u {v}))
          rw [hEnd₁', hP, Finset.empty_union, Finset.union_empty] at h
          rwa [show insert u C₁ = C₁ ∪ {u} by ext x; simp]
        refine TerminalBreakerWinsFrom.makerStep
          (by rw [hU'']; exact Finset.singleton_nonempty v) fun m' hm' ↦ ?_
        rw [hU'', Finset.mem_singleton] at hm'
        have hEndFin : (B₁ ∪ {u, v}) \ (insert m' (insert m A₁) ∪ insert u C₁) = ∅ := by
          rw [mb_sdiff_insert_left, hU'', hm', Finset.erase_singleton]
        have hvSub : ({v} : Finset X) ⊆ {u, v} :=
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        refine TerminalBreakerWinsFrom.terminal hEndFin ?_
        rw [hm', show insert v (insert m A₁) = insert m A₁ ∪ {v} by ext x; simp; tauto]
        exact hJoin _ (Finset.union_subset_union hA₁' hvSub)
          (by rw [mb_inter_left hDisj hA₁' hvSub]
              exact (terminalBreakerWinsFrom_terminal_iff hEnd₁').mp hB₁')
          (by rw [mb_inter_right hDisj hA₁' hvSub, Finset.card_singleton])
      · obtain ⟨r, hr₁, hB₁''⟩ :=
          (terminalBreakerWinsFrom_false_step_iff (Finset.ne_empty_iff_nonempty.mp hEnd₁')).mp hB₁'
        refine TerminalBreakerWinsFrom.breakerStep r
          (by rw [hU']; exact Finset.mem_union_left _ hr₁) ?_
        exact ih _ (hk ▸ (mb_card_right_lt hr₁).trans (mb_card_left_lt hm₁)) (insert m A₁)
          (insert r C₁) rfl hA₁'
          (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hr₁).1, hC₁⟩) hB₁''
    · have hPair : ∀ {a b : X}, a ∈ ({u, v} : Finset X) → b ∈ ({u, v} : Finset X) → a ≠ b →
          ({u, v} : Finset X) \ ({a} ∪ {b}) = ∅ →
          TerminalBreakerWinsFrom (B₁ ∪ {u, v}) ℱ false (insert a A₁) C₁ := by
        intro a b ha hb hab hPE
        have hbU : b ∈ (B₁ ∪ {u, v}) \ (insert a A₁ ∪ C₁) := by
          have h := mb_sdiff_union_disj hDisj hA₁ hC₁
            (Finset.singleton_subset_iff.mpr ha) (Finset.empty_subset {u, v})
          rw [show insert a A₁ ∪ C₁ = (A₁ ∪ {a}) ∪ (C₁ ∪ ∅) by simp [Finset.union_comm], h]
          exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb, by simp [hab.symm]⟩)
        refine TerminalBreakerWinsFrom.breakerStep b hbU ?_
        simpa [Finset.union_comm] using
          terminalBreakerWinsFrom_union_pair_resolved hDisj hJoin _ A₁ C₁ {a} {b} rfl hA₁ hC₁
            (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_subset_iff.mpr hb)
            (Finset.card_singleton a) hPE hB₁
      rcases (by simpa using hm₂ : m = u ∨ m = v) with rfl | rfl
      · exact hPair (Finset.mem_insert_self m {v})
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv (by ext x; simp)
      · exact hPair (Finset.mem_insert_of_mem (Finset.mem_singleton_self m))
          (Finset.mem_insert_self u {m}) huv.symm (by ext x; simp; tauto)

end MakerBreaker

end Combinatorics
