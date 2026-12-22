module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.UpperLower.Basic

/-!
# Maker–Maker (Achievement) Positional Games

General theory of strong (Maker–Maker / achievement) positional games played on a finite board
$B \subseteq X$ with winning family $\mathcal{F} \subseteq \mathcal{P}(X)$. Two players alternate
claiming unclaimed elements of $B \setminus (A \cup C)$, where $A$ is the current mover's stone set
and $C$ is the opponent's stone set; the first player whose stone set belongs to $\mathcal{F}$
wins immediately, and a full board with no winner is a draw.

## Main declarations

- `Combinatorics.MoverWins`, `Combinatorics.OpponentWins`, `Combinatorics.OpponentDraws`,
  `Combinatorics.MoverDraws`, `Combinatorics.MoverWins.nonempty_sdiff`,
  `Combinatorics.OpponentWins.nonempty_sdiff`, `Combinatorics.moverWins_iff`,
  `Combinatorics.opponentWins_iff`, `Combinatorics.opponentDraws_iff`,
  `Combinatorics.moverDraws_def`, `Combinatorics.moverDraws_iff`,
  `Combinatorics.opponentDraws_iff_moverDraws`, `Combinatorics.OpponentDraws.of_step`,
  `Combinatorics.OpponentDraws.full`, `Combinatorics.MoverDraws.full`,
  `Combinatorics.MoverDraws.now`, `Combinatorics.MoverDraws.step`
- `Combinatorics.MoverWins.insert_left_or`, `Combinatorics.MoverWins.insert_left`,
  `Combinatorics.MoverWins.of_opponentWins_empty`, `Combinatorics.not_opponentWins_empty`
- `Combinatorics.MoverWins.not_opponentDraws`, `Combinatorics.MoverWins.not_opponentWins`,
  `Combinatorics.OpponentWins.not_moverDraws`, `Combinatorics.moverWins_or_opponentDraws`,
  `Combinatorics.opponentWins_or_moverDraws`, `Combinatorics.opponentDraws_iff_not_moverWins`,
  `Combinatorics.moverDraws_iff_not_opponentWins`, `Combinatorics.MoverWins.moverDraws`,
  `Combinatorics.OpponentWins.opponentDraws`, `Combinatorics.moverDraws_empty`,
  `Combinatorics.moverWins_or_opponentDraws_empty`
- `Combinatorics.MoverWins.map`, `Combinatorics.OpponentWins.map`,
  `Combinatorics.OpponentDraws.map`, `Combinatorics.MoverDraws.map`,
  `Combinatorics.moverWins_map_iff_of_subset`, `Combinatorics.opponentWins_map_iff_of_subset`,
  `Combinatorics.opponentDraws_map_iff_of_subset`, `Combinatorics.moverDraws_map_iff_of_subset`,
  `Combinatorics.moverWins_map_iff`, `Combinatorics.opponentWins_map_iff`,
  `Combinatorics.opponentDraws_map_iff`, `Combinatorics.moverDraws_map_iff`,
  `Combinatorics.moverWins_map_preimage_iff`, `Combinatorics.opponentWins_map_preimage_iff`,
  `Combinatorics.opponentDraws_map_preimage_iff`, `Combinatorics.moverDraws_map_preimage_iff`,
  `Combinatorics.moverWins_map_perm_iff`, `Combinatorics.opponentWins_map_perm_iff`,
  `Combinatorics.opponentDraws_map_perm_iff`, `Combinatorics.moverDraws_map_perm_iff`
- `Combinatorics.opponentDraws_of_pairing`, `Combinatorics.opponentDraws_empty_of_pairing`
- `Combinatorics.exists_moverWins_fin_two`, `Combinatorics.exists_not_moverWins_fin_two`,
  `Combinatorics.exists_opponentDraws_fin_two`, `Combinatorics.exists_not_opponentDraws_fin_two`

## References

* Sean Reid, *The square achievement game on $n \times n$ boards*, arXiv:2610.22410 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

/-! ### Game Positions and Winning / Drawing Predicates -/

section GamePredicates
variable {X : Type*} [DecidableEq X]

/-- The current mover (holding `A` against the opponent's `C` on board `B`) can force a win in
the Maker–Maker achievement game with winning family $\mathcal{F}$. -/
inductive MoverWins (B : Finset X) (ℱ : Set (Finset X)) : Finset X → Finset X → Prop where
  | now {A C : Finset X} (m : X) (hm : m ∈ B \ (A ∪ C)) (hWin : insert m A ∈ ℱ) :
      MoverWins B ℱ A C
  | step {A C : Finset X} (m : X) (hm : m ∈ B \ (A ∪ C))
      (hne : (B \ (insert m A ∪ C)).Nonempty)
      (hSafe : ∀ r ∈ B \ (insert m A ∪ C), insert r C ∉ ℱ)
      (hWins : ∀ r ∈ B \ (insert m A ∪ C), MoverWins B ℱ (insert m A) (insert r C)) :
      MoverWins B ℱ A C

/-- The opponent (holding `C`, moving second against the current mover `A` on board `B`) can
force a win in the Maker–Maker achievement game with winning family $\mathcal{F}$. -/
inductive OpponentWins (B : Finset X) (ℱ : Set (Finset X)) : Finset X → Finset X → Prop where
  | step {A C : Finset X} (hne : (B \ (A ∪ C)).Nonempty)
      (hSafe : ∀ m ∈ B \ (A ∪ C), insert m A ∉ ℱ)
      (hWins : ∀ m ∈ B \ (A ∪ C), MoverWins B ℱ C (insert m A)) :
      OpponentWins B ℱ A C

/-- The opponent (holding `C`, moving second against the current mover `A` on board `B`) can
force at least a draw in the Maker–Maker achievement game with winning family $\mathcal{F}$
(two-ply inductive formulation using explicit choice functions for second-player replies). -/
inductive OpponentDraws (B : Finset X) (ℱ : Set (Finset X)) : Finset X → Finset X → Prop where
  | step {A C : Finset X}
      (hSafe : ∀ m ∈ B \ (A ∪ C), insert m A ∉ ℱ)
      (reply : ∀ m ∈ B \ (A ∪ C), (B \ (insert m A ∪ C)).Nonempty → X)
      (hMem : ∀ (m : X) (hm : m ∈ B \ (A ∪ C)) (hne : (B \ (insert m A ∪ C)).Nonempty),
        reply m hm hne ∈ B \ (insert m A ∪ C))
      (hNext : ∀ (m : X) (hm : m ∈ B \ (A ∪ C)) (hne : (B \ (insert m A ∪ C)).Nonempty),
        insert (reply m hm hne) C ∉ ℱ →
        OpponentDraws B ℱ (insert m A) (insert (reply m hm hne) C)) :
      OpponentDraws B ℱ A C

/-- The current mover (holding `A` against the opponent's `C` on board `B`) can force at least
a draw in the Maker–Maker achievement game with winning family $\mathcal{F}$. -/
def MoverDraws (B : Finset X) (ℱ : Set (Finset X)) (A C : Finset X) : Prop :=
  B \ (A ∪ C) = ∅ ∨
    (∃ m ∈ B \ (A ∪ C), insert m A ∈ ℱ) ∨
    (∃ m ∈ B \ (A ∪ C), OpponentDraws B ℱ C (insert m A))

private lemma sdiff_union_comm (B A C : Finset X) : B \ (A ∪ C) = B \ (C ∪ A) := by
  rw [Finset.union_comm]

private lemma sdiff_insert_left_eq_right (B A C : Finset X) (x : X) :
    B \ (insert x A ∪ C) = B \ (A ∪ insert x C) := by
  rw [Finset.insert_union, Finset.union_insert]

private lemma sdiff_anti_left {B A A' C : Finset X} (h : A ⊆ A') :
    B \ (A' ∪ C) ⊆ B \ (A ∪ C) := by
  intro x hx
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hx ⊢
  exact ⟨hx.1, fun hxA ↦ hx.2.1 (h hxA), hx.2.2⟩

private lemma card_sdiff_insert_left_lt {B A C : Finset X} {m : X} (hm : m ∈ B \ (A ∪ C)) :
    (B \ (insert m A ∪ C)).card < (B \ (A ∪ C)).card := by
  refine Finset.card_lt_card ⟨sdiff_anti_left (Finset.subset_insert m A), fun hSub ↦ ?_⟩
  have hMem := hSub hm
  rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hMem
  exact hMem.2 (Or.inl (Or.inl rfl))

private lemma card_sdiff_insert_right_lt {B A C : Finset X} {r : X} (hr : r ∈ B \ (A ∪ C)) :
    (B \ (A ∪ insert r C)).card < (B \ (A ∪ C)).card := by
  rw [sdiff_union_comm B A (insert r C), sdiff_union_comm B A C]
  rw [sdiff_union_comm] at hr
  exact card_sdiff_insert_left_lt hr

/-- A winning position for the current mover always has at least one unclaimed cell. -/
lemma MoverWins.nonempty_sdiff {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X}
    (h : MoverWins B ℱ A C) : (B \ (A ∪ C)).Nonempty := by
  cases h with
  | now m hm _ => exact ⟨m, hm⟩
  | step m hm _ _ _ => exact ⟨m, hm⟩

/-- A winning position for the opponent always has at least one unclaimed cell. -/
lemma OpponentWins.nonempty_sdiff {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X}
    (h : OpponentWins B ℱ A C) : (B \ (A ∪ C)).Nonempty := by
  cases h with
  | step hne _ _ => exact hne

/-- Unfolding characterization of `Combinatorics.MoverWins`. -/
lemma moverWins_iff {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X} :
    MoverWins B ℱ A C ↔
      ∃ m ∈ B \ (A ∪ C),
        insert m A ∈ ℱ ∨
        ((B \ (insert m A ∪ C)).Nonempty ∧
         (∀ r ∈ B \ (insert m A ∪ C), insert r C ∉ ℱ) ∧
         (∀ r ∈ B \ (insert m A ∪ C), MoverWins B ℱ (insert m A) (insert r C))) := by
  constructor
  · intro h
    cases h with
    | now m hm hWin => exact ⟨m, hm, Or.inl hWin⟩
    | step m hm hne hSafe hWins => exact ⟨m, hm, Or.inr ⟨hne, hSafe, hWins⟩⟩
  · rintro ⟨m, hm, hWin | ⟨hne, hSafe, hWins⟩⟩
    · exact MoverWins.now m hm hWin
    · exact MoverWins.step m hm hne hSafe hWins

/-- Unfolding characterization of `Combinatorics.OpponentWins`. -/
lemma opponentWins_iff {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X} :
    OpponentWins B ℱ A C ↔
      (B \ (A ∪ C)).Nonempty ∧
      (∀ m ∈ B \ (A ∪ C), insert m A ∉ ℱ) ∧
      (∀ m ∈ B \ (A ∪ C), MoverWins B ℱ C (insert m A)) := by
  constructor
  · rintro ⟨hne, hSafe, hWins⟩; exact ⟨hne, hSafe, hWins⟩
  · rintro ⟨hne, hSafe, hWins⟩; exact OpponentWins.step hne hSafe hWins

/-- Existential two-ply introduction rule for `Combinatorics.OpponentDraws`. -/
lemma OpponentDraws.of_step {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X}
    (hSafe : ∀ m ∈ B \ (A ∪ C), insert m A ∉ ℱ)
    (hReply : ∀ m ∈ B \ (A ∪ C),
      B \ (insert m A ∪ C) = ∅ ∨
      (∃ r ∈ B \ (insert m A ∪ C), insert r C ∈ ℱ) ∨
      (∃ r ∈ B \ (insert m A ∪ C), OpponentDraws B ℱ (insert m A) (insert r C))) :
    OpponentDraws B ℱ A C := by
  classical
  have hEx : ∀ (m : X) (hm : m ∈ B \ (A ∪ C)) (_ : (B \ (insert m A ∪ C)).Nonempty),
      ∃ r ∈ B \ (insert m A ∪ C),
        insert r C ∈ ℱ ∨ OpponentDraws B ℱ (insert m A) (insert r C) := by
    intro m hm hne
    rcases hReply m hm with hEmpty | ⟨r, hr, hW⟩ | ⟨r, hr, hD⟩
    · exact absurd hEmpty hne.ne_empty
    · exact ⟨r, hr, Or.inl hW⟩
    · exact ⟨r, hr, Or.inr hD⟩
  exact OpponentDraws.step hSafe
    (fun m hm hne ↦ (hEx m hm hne).choose)
    (fun m hm hne ↦ (hEx m hm hne).choose_spec.1)
    (fun m hm hne hNotWin ↦ (hEx m hm hne).choose_spec.2.resolve_left hNotWin)

/-- Two-ply unfolding characterization of `Combinatorics.OpponentDraws`. -/
lemma opponentDraws_iff {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X} :
    OpponentDraws B ℱ A C ↔
      (∀ m ∈ B \ (A ∪ C), insert m A ∉ ℱ) ∧
      (∀ m ∈ B \ (A ∪ C),
        B \ (insert m A ∪ C) = ∅ ∨
        (∃ r ∈ B \ (insert m A ∪ C), insert r C ∈ ℱ) ∨
        (∃ r ∈ B \ (insert m A ∪ C), OpponentDraws B ℱ (insert m A) (insert r C))) := by
  constructor
  · rintro ⟨hSafe, reply, hMem, hNext⟩
    refine ⟨hSafe, fun m hm ↦ ?_⟩
    by_cases hEmpty : B \ (insert m A ∪ C) = ∅
    · exact Or.inl hEmpty
    · have hne : (B \ (insert m A ∪ C)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
      by_cases hWin : insert (reply m hm hne) C ∈ ℱ
      · exact Or.inr (Or.inl ⟨reply m hm hne, hMem m hm hne, hWin⟩)
      · exact Or.inr (Or.inr ⟨reply m hm hne, hMem m hm hne, hNext m hm hne hWin⟩)
  · rintro ⟨hSafe, hReply⟩
    exact OpponentDraws.of_step hSafe hReply

/-- Definitional unfolding of `Combinatorics.MoverDraws`. -/
lemma moverDraws_def (B : Finset X) (ℱ : Set (Finset X)) (A C : Finset X) :
    MoverDraws B ℱ A C ↔
      B \ (A ∪ C) = ∅ ∨
      (∃ m ∈ B \ (A ∪ C), insert m A ∈ ℱ) ∨
      (∃ m ∈ B \ (A ∪ C), OpponentDraws B ℱ C (insert m A)) :=
  Iff.rfl

/-- Compact characterization of `Combinatorics.MoverDraws`. -/
lemma moverDraws_iff {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X} :
    MoverDraws B ℱ A C ↔
      B \ (A ∪ C) = ∅ ∨
      ∃ m ∈ B \ (A ∪ C), insert m A ∈ ℱ ∨ OpponentDraws B ℱ C (insert m A) := by
  rw [moverDraws_def]
  constructor
  · rintro (h | ⟨m, hm, hW⟩ | ⟨m, hm, hD⟩)
    · exact Or.inl h
    · exact Or.inr ⟨m, hm, Or.inl hW⟩
    · exact Or.inr ⟨m, hm, Or.inr hD⟩
  · rintro (h | ⟨m, hm, hW | hD⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨m, hm, hW⟩)
    · exact Or.inr (Or.inr ⟨m, hm, hD⟩)

/-- Mutual one-ply characterization relating `Combinatorics.OpponentDraws` and
`Combinatorics.MoverDraws`. -/
lemma opponentDraws_iff_moverDraws {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X} :
    OpponentDraws B ℱ A C ↔
      B \ (A ∪ C) = ∅ ∨
      ((∀ m ∈ B \ (A ∪ C), insert m A ∉ ℱ) ∧
       (∀ m ∈ B \ (A ∪ C), MoverDraws B ℱ C (insert m A))) := by
  rw [opponentDraws_iff]
  constructor
  · rintro ⟨hSafe, hReply⟩
    by_cases hEmpty : B \ (A ∪ C) = ∅
    · exact Or.inl hEmpty
    · refine Or.inr ⟨hSafe, fun m hm ↦ ?_⟩
      rw [moverDraws_def]
      simpa only [sdiff_union_comm B C (insert m A), sdiff_insert_left_eq_right] using hReply m hm
  · rintro (hEmpty | ⟨hSafe, hMoves⟩)
    · exact ⟨fun m hm ↦ absurd (hEmpty ▸ hm) (Finset.notMem_empty m),
        fun m hm ↦ absurd (hEmpty ▸ hm) (Finset.notMem_empty m)⟩
    · refine ⟨hSafe, fun m hm ↦ ?_⟩
      have hMD := hMoves m hm
      rw [moverDraws_def] at hMD
      simpa only [sdiff_union_comm B C (insert m A), sdiff_insert_left_eq_right] using hMD

/-- A full board (no unclaimed cells remaining) is an immediate draw for the opponent. -/
lemma OpponentDraws.full {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X}
    (h : B \ (A ∪ C) = ∅) : OpponentDraws B ℱ A C :=
  OpponentDraws.of_step (fun m hm ↦ absurd (h ▸ hm) (Finset.notMem_empty m))
    (fun m hm ↦ absurd (h ▸ hm) (Finset.notMem_empty m))

/-- A full board (no unclaimed cells remaining) is an immediate draw for the current mover. -/
lemma MoverDraws.full {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X}
    (h : B \ (A ∪ C) = ∅) : MoverDraws B ℱ A C :=
  Or.inl h

/-- If the current mover can claim a winning set immediately, then the mover secures at least a
draw. -/
lemma MoverDraws.now {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X} (m : X)
    (hm : m ∈ B \ (A ∪ C)) (hWin : insert m A ∈ ℱ) : MoverDraws B ℱ A C :=
  Or.inr (Or.inl ⟨m, hm, hWin⟩)

/-- Step introduction rule for `Combinatorics.MoverDraws`: if the mover has a move `m` after which
no opponent reply wins immediately and every reply leaves the mover able to secure at least a
draw, then the mover secures at least a draw. -/
lemma MoverDraws.step {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X} (m : X)
    (hm : m ∈ B \ (A ∪ C)) (hSafe : ∀ r ∈ B \ (insert m A ∪ C), insert r C ∉ ℱ)
    (hNext : ∀ r ∈ B \ (insert m A ∪ C), MoverDraws B ℱ (insert m A) (insert r C)) :
    MoverDraws B ℱ A C :=
  Or.inr (Or.inr ⟨m, hm, opponentDraws_iff_moverDraws.mpr (Or.inr
    ⟨fun r hr ↦ hSafe r (by rwa [sdiff_union_comm] at hr),
     fun r hr ↦ hNext r (by rwa [sdiff_union_comm] at hr)⟩)⟩)

/-- On an empty board, the current mover cannot win. -/
@[simp] lemma not_moverWins_empty_board (ℱ : Set (Finset X)) (A C : Finset X) :
    ¬ MoverWins (∅ : Finset X) ℱ A C :=
  fun h ↦ by obtain ⟨m, hm⟩ := h.nonempty_sdiff; simp at hm

/-- On an empty board, the opponent cannot win. -/
@[simp] lemma not_opponentWins_empty_board (ℱ : Set (Finset X)) (A C : Finset X) :
    ¬ OpponentWins (∅ : Finset X) ℱ A C :=
  fun h ↦ by obtain ⟨m, hm⟩ := h.nonempty_sdiff; simp at hm

/-- On an empty board, the opponent secures at least a draw. -/
@[simp] lemma opponentDraws_empty_board (ℱ : Set (Finset X)) (A C : Finset X) :
    OpponentDraws (∅ : Finset X) ℱ A C :=
  OpponentDraws.full (Finset.empty_sdiff (A ∪ C))

/-- On an empty board, the current mover secures at least a draw. -/
@[simp] lemma moverDraws_empty_board (ℱ : Set (Finset X)) (A C : Finset X) :
    MoverDraws (∅ : Finset X) ℱ A C :=
  MoverDraws.full (Finset.empty_sdiff (A ∪ C))

/-! ### Extra-Stone Monotonicity and Hales–Jewett Strategy Stealing -/

private lemma moverWins_insert_left_of_mem_right {B : Finset X} {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {A C : Finset X} (h : MoverWins B ℱ A C) {x : X} (hx : x ∈ C) :
    MoverWins B ℱ (insert x A) C := by
  induction h with
  | @now A C m hm hWin =>
    have hEq : insert x A ∪ C = A ∪ C := by
      ext y; simp [hx]
    refine MoverWins.now m (by rwa [hEq]) ?_
    exact hℱ (Finset.insert_subset_insert m (Finset.subset_insert x A)) hWin
  | @step A C m hm hne hSafe _ ih =>
    have hEq : insert x A ∪ C = A ∪ C := by
      ext y; simp [hx]
    have hEq' : insert m (insert x A) ∪ C = insert m A ∪ C := by
      ext y; simp only [Finset.mem_union, Finset.mem_insert]; aesop
    refine MoverWins.step m (by rwa [hEq]) (by rwa [hEq']) (fun r hr ↦ hSafe r (hEq' ▸ hr)) ?_
    intro r hr
    rw [Finset.insert_comm]
    exact ih r (hEq' ▸ hr) (Finset.mem_insert_of_mem hx)

private lemma mem_sdiff_insert_left_of_ne {B A C : Finset X} {y x : X}
    (hy : y ∈ B \ (A ∪ C)) (hyx : y ≠ x) : y ∈ B \ (insert x A ∪ C) := by
  have hyS := Finset.mem_sdiff.mp hy
  refine Finset.mem_sdiff.mpr ⟨hyS.1, fun hU ↦ ?_⟩
  rcases Finset.mem_union.mp hU with hxA | hxC
  · rcases Finset.mem_insert.mp hxA with rfl | hyA
    · exact hyx rfl
    · exact hyS.2 (Finset.mem_union_left _ hyA)
  · exact hyS.2 (Finset.mem_union_right _ hxC)

private lemma moverWins_insert_left_of_notMem_right {B : Finset X} {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) : ∀ {A C : Finset X}, MoverWins B ℱ A C → ∀ {x : X}, x ∉ C →
      insert x A ∈ ℱ ∨ MoverWins B ℱ (insert x A) C := by
  intro A C h
  induction h with
  | @now A C m hm hWin =>
    intro x _
    by_cases hxm : x = m
    · exact Or.inl (hxm ▸ hWin)
    · exact Or.inr (MoverWins.now m (mem_sdiff_insert_left_of_ne hm (Ne.symm hxm))
        (hℱ (Finset.insert_subset_insert m (Finset.subset_insert x A)) hWin))
  | @step A C m hm hne hSafe hWins ih =>
    intro x hxC
    right
    by_cases hxm : x = m
    · subst hxm
      obtain ⟨m', hm'⟩ := hne
      by_cases hWin : insert m' (insert x A) ∈ ℱ
      · exact MoverWins.now m' hm' hWin
      · refine MoverWins.step m' hm'
          (by simpa only [← sdiff_insert_left_eq_right] using (hWins m' hm').nonempty_sdiff)
          (fun r hr ↦ hSafe r (sdiff_anti_left (Finset.subset_insert m' _) hr)) fun r hr ↦ ?_
        have hr' := sdiff_anti_left (Finset.subset_insert m' (insert x A)) hr
        have hm'r : m' ∉ insert r C := fun hMem ↦ (Finset.mem_insert.mp hMem).elim
          (fun hEq ↦ (Finset.mem_sdiff.mp hr).2
            (Finset.mem_union_left _ (hEq ▸ Finset.mem_insert_self _ _)))
          (fun hC ↦ (Finset.mem_sdiff.mp hm').2 (Finset.mem_union_right _ hC))
        exact (ih r hr' hm'r).resolve_left hWin
    · have hm' := mem_sdiff_insert_left_of_ne hm (Ne.symm hxm)
      by_cases hWin : insert m (insert x A) ∈ ℱ
      · exact MoverWins.now m hm' hWin
      · refine MoverWins.step m hm' ?_
          (fun r hr ↦ hSafe r (sdiff_anti_left
            (Finset.insert_subset_insert m (Finset.subset_insert x A)) hr)) fun r hr ↦ ?_
        · by_cases hxe : x ∈ B \ (insert m A ∪ C)
          · simpa only [← sdiff_insert_left_eq_right, Finset.insert_comm] using
              (hWins x hxe).nonempty_sdiff
          · obtain ⟨y, hy⟩ := hne
            refine ⟨y, ?_⟩
            have hy' := mem_sdiff_insert_left_of_ne hy (fun hyx : y = x ↦ hxe (hyx ▸ hy))
            rwa [Finset.insert_comm] at hy'
        · have hr' := sdiff_anti_left (Finset.insert_subset_insert m (Finset.subset_insert x A)) hr
          have hxr : x ∉ insert r C := fun hMem ↦ (Finset.mem_insert.mp hMem).elim
            (fun hEq ↦ (Finset.mem_sdiff.mp hr).2 (Finset.mem_union_left _
              (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))) hxC
          have hRes := ih r hr' hxr
          rw [Finset.insert_comm] at hRes
          exact hRes.resolve_left hWin

/-- Extra-stone monotonicity: for an upward-closed winning family $\mathcal{F}$, adding a stone `x`
to a winning mover's hand either immediately completes a winning set `insert x A ∈ ℱ` or preserves
the mover's winning strategy. -/
theorem MoverWins.insert_left_or {B : Finset X} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {A C : Finset X} {x : X} (h : MoverWins B ℱ A C) :
    insert x A ∈ ℱ ∨ MoverWins B ℱ (insert x A) C := by
  by_cases hxC : x ∈ C
  · exact Or.inr (moverWins_insert_left_of_mem_right hℱ h hxC)
  · exact moverWins_insert_left_of_notMem_right hℱ h hxC

/-- Extra-stone monotonicity: for an upward-closed winning family $\mathcal{F}$, adding a
non-winning stone `x` (`insert x A ∉ ℱ`) to a winning mover's hand preserves the mover's winning
strategy. -/
theorem MoverWins.insert_left {B : Finset X} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {A C : Finset X} {x : X} (hx : insert x A ∉ ℱ) (h : MoverWins B ℱ A C) :
    MoverWins B ℱ (insert x A) C :=
  (h.insert_left_or hℱ).resolve_left hx

/-- **Hales–Jewett Strategy Stealing**: for an upward-closed winning family $\mathcal{F}$, if the
second player has a winning strategy from the empty board, then so does the first player. -/
theorem MoverWins.of_opponentWins_empty {B : Finset X} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    (h : OpponentWins B ℱ ∅ ∅) : MoverWins B ℱ ∅ ∅ := by
  obtain ⟨hne, hSafe, hWins⟩ := opponentWins_iff.mp h
  obtain ⟨m₀, hm₀⟩ := hne
  refine MoverWins.step m₀ hm₀ ?_
    (fun r hr ↦ hSafe r (sdiff_anti_left (Finset.subset_insert m₀ ∅) hr)) ?_
  · have hNe' := (hWins m₀ hm₀).nonempty_sdiff
    rwa [sdiff_union_comm] at hNe'
  · intro r hr
    have hr' : r ∈ B \ (∅ ∪ ∅) := sdiff_anti_left (Finset.subset_insert m₀ ∅) hr
    exact (hWins r hr').insert_left hℱ (hSafe m₀ hm₀)

/-! ### Mutual Exclusion and Finite Determinacy -/

/-- A mover who can force a win denies the opponent even a draw. -/
theorem MoverWins.not_opponentDraws {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X}
    (h : MoverWins B ℱ A C) : ¬ OpponentDraws B ℱ A C := by
  induction h with
  | now m hm hWin =>
    intro hd
    exact (opponentDraws_iff.mp hd).1 m hm hWin
  | step m hm hne hSafe _ ih =>
    intro hd
    rcases (opponentDraws_iff.mp hd).2 m hm with hFull | ⟨r, hr, hWin⟩ | ⟨r, hr, hd'⟩
    · exact hne.ne_empty hFull
    · exact hSafe r hr hWin
    · exact ih r hr hd'

/-- Both players cannot simultaneously force a win from the same position. -/
theorem MoverWins.not_opponentWins {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X}
    (h : MoverWins B ℱ A C) : ¬ OpponentWins B ℱ A C := by
  induction h with
  | now m hm hWin =>
    intro hOpp
    exact (opponentWins_iff.mp hOpp).2.1 m hm hWin
  | step m hm _ hSafe _ ih =>
    intro hOpp
    obtain ⟨-, -, hWinsOpp⟩ := opponentWins_iff.mp hOpp
    cases hWinsOpp m hm with
    | now r hr hWin =>
      rw [sdiff_union_comm] at hr
      exact hSafe r hr hWin
    | step r hr hne' hSafe' hWins' =>
      rw [sdiff_union_comm] at hr hne'
      refine ih r hr (opponentWins_iff.mpr ⟨hne', fun m' hm' ↦ ?_, fun m' hm' ↦ ?_⟩)
      · rw [sdiff_union_comm] at hm'; exact hSafe' m' hm'
      · rw [sdiff_union_comm] at hm'; exact hWins' m' hm'

/-- An opponent who can force a win denies the current mover even a draw. -/
theorem OpponentWins.not_moverDraws {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X}
    (h : OpponentWins B ℱ A C) : ¬ MoverDraws B ℱ A C := by
  obtain ⟨hne, hSafe, hWins⟩ := opponentWins_iff.mp h
  rintro (hFull | ⟨m, hm, hWin⟩ | ⟨m, hm, hd⟩)
  · exact hne.ne_empty hFull
  · exact hSafe m hm hWin
  · exact (hWins m hm).not_opponentDraws hd

private lemma moverWins_or_opponentDraws_aux {B : Finset X} {ℱ : Set (Finset X)} :
    ∀ k : ℕ, ∀ A C : Finset X, (B \ (A ∪ C)).card = k →
      MoverWins B ℱ A C ∨ OpponentDraws B ℱ A C := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A C hk
    by_cases hWin : MoverWins B ℱ A C
    · exact Or.inl hWin
    · refine Or.inr (OpponentDraws.of_step (fun m hm hW ↦ hWin (MoverWins.now m hm hW))
        fun m hm ↦ ?_)
      by_cases hEmpty : B \ (insert m A ∪ C) = ∅
      · exact Or.inl hEmpty
      · have hne : (B \ (insert m A ∪ C)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
        by_cases hSafe : ∀ r ∈ B \ (insert m A ∪ C), insert r C ∉ ℱ
        · have hEx : ∃ r ∈ B \ (insert m A ∪ C), ¬ MoverWins B ℱ (insert m A) (insert r C) := by
            by_contra hCon
            exact hWin (MoverWins.step m hm hne hSafe fun r hr ↦
              Classical.byContradiction fun hnr ↦ hCon ⟨r, hr, hnr⟩)
          obtain ⟨r, hr, hnr⟩ := hEx
          have hCard : (B \ (insert m A ∪ insert r C)).card < k := by
            rw [← hk]
            exact (card_sdiff_insert_right_lt hr).trans (card_sdiff_insert_left_lt hm)
          rcases ih _ hCard (insert m A) (insert r C) rfl with hW | hD
          · exact absurd hW hnr
          · exact Or.inr (Or.inr ⟨r, hr, hD⟩)
        · push Not at hSafe
          exact Or.inr (Or.inl hSafe)

/-- **Finite Zermelo Determinacy** (mover win vs opponent draw): from every position `(A, C)`,
either the current mover can force a win or the opponent can force at least a draw. -/
theorem moverWins_or_opponentDraws (B : Finset X) (ℱ : Set (Finset X)) (A C : Finset X) :
    MoverWins B ℱ A C ∨ OpponentDraws B ℱ A C :=
  moverWins_or_opponentDraws_aux (B \ (A ∪ C)).card A C rfl

/-- Characterization of opponent draw-forcing: the opponent can force at least a draw iff the
current mover cannot force a win. -/
theorem opponentDraws_iff_not_moverWins {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X} :
    OpponentDraws B ℱ A C ↔ ¬ MoverWins B ℱ A C :=
  ⟨fun hd hw ↦ hw.not_opponentDraws hd, (moverWins_or_opponentDraws B ℱ A C).resolve_left⟩

/-- **Finite Zermelo Determinacy** (opponent win vs mover draw): from every position `(A, C)`,
either the opponent can force a win or the current mover can force at least a draw. -/
theorem opponentWins_or_moverDraws (B : Finset X) (ℱ : Set (Finset X)) (A C : Finset X) :
    OpponentWins B ℱ A C ∨ MoverDraws B ℱ A C := by
  by_cases hOpp : OpponentWins B ℱ A C
  · exact Or.inl hOpp
  · right
    by_cases hEmpty : B \ (A ∪ C) = ∅
    · exact MoverDraws.full hEmpty
    · have hne : (B \ (A ∪ C)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
      have hEx : ∃ m ∈ B \ (A ∪ C), ¬ (insert m A ∉ ℱ ∧ MoverWins B ℱ C (insert m A)) := by
        by_contra hCon
        exact hOpp (OpponentWins.step hne (fun m hm ↦ (Classical.byContradiction fun hnm ↦
          hCon ⟨m, hm, hnm⟩).1) (fun m hm ↦ (Classical.byContradiction fun hnm ↦
          hCon ⟨m, hm, hnm⟩).2))
      obtain ⟨m, hm, hNot⟩ := hEx
      by_cases hWin : insert m A ∈ ℱ
      · exact MoverDraws.now m hm hWin
      · have hNW : ¬ MoverWins B ℱ C (insert m A) := fun hw ↦ hNot ⟨hWin, hw⟩
        exact Or.inr (Or.inr ⟨m, hm, opponentDraws_iff_not_moverWins.mpr hNW⟩)

/-- Characterization of mover draw-forcing: the current mover can force at least a draw iff the
opponent cannot force a win. -/
theorem moverDraws_iff_not_opponentWins {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X} :
    MoverDraws B ℱ A C ↔ ¬ OpponentWins B ℱ A C :=
  ⟨fun hd ho ↦ ho.not_moverDraws hd, (opponentWins_or_moverDraws B ℱ A C).resolve_left⟩

/-- A winning current mover can force at least a draw. -/
theorem MoverWins.moverDraws {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X}
    (h : MoverWins B ℱ A C) : MoverDraws B ℱ A C :=
  moverDraws_iff_not_opponentWins.mpr h.not_opponentWins

/-- A winning opponent can force at least a draw. -/
theorem OpponentWins.opponentDraws {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X}
    (h : OpponentWins B ℱ A C) : OpponentDraws B ℱ A C :=
  opponentDraws_iff_not_moverWins.mpr fun hw ↦ hw.not_opponentWins h

/-- Strategy stealing rules out a second-player win from the empty board whenever $\mathcal{F}$ is
upward closed. -/
theorem not_opponentWins_empty {B : Finset X} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) :
    ¬ OpponentWins B ℱ ∅ ∅ :=
  fun h ↦ (MoverWins.of_opponentWins_empty hℱ h).not_opponentWins h

/-- For an upward-closed winning family $\mathcal{F}$, the first player can always force at least a
draw from the empty board. -/
theorem moverDraws_empty {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) (B : Finset X) :
    MoverDraws B ℱ ∅ ∅ :=
  moverDraws_iff_not_opponentWins.mpr (not_opponentWins_empty hℱ)

/-- **Optimal-Play Classification from the Empty Board**: for an upward-closed winning family
$\mathcal{F}$, either the first player forces a win or both players force at least a draw. -/
theorem moverWins_or_opponentDraws_empty {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) (B : Finset X) :
    MoverWins B ℱ ∅ ∅ ∨ (MoverDraws B ℱ ∅ ∅ ∧ OpponentDraws B ℱ ∅ ∅) :=
  (moverWins_or_opponentDraws B ℱ ∅ ∅).imp_right fun hd ↦ ⟨moverDraws_empty hℱ B, hd⟩

/-! ### Bijection and Symmetry Equivariance -/

section Equivariance
variable {Y : Type*} [DecidableEq Y]

private lemma insert_map_emb (f : X ↪ Y) (x : X) (S : Finset X) :
    insert (f x) (S.map f) = (insert x S).map f := by
  ext y; simp

private lemma map_sdiff_union (e : X ≃ Y) (B A C : Finset X) :
    B.map e.toEmbedding \ (A.map e.toEmbedding ∪ C.map e.toEmbedding) =
      (B \ (A ∪ C)).map e.toEmbedding := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨x, hxB, rfl⟩, hNot⟩
    exact ⟨x, ⟨hxB, fun hAC ↦ hNot (hAC.elim (fun hxA ↦ Or.inl ⟨x, hxA, rfl⟩)
      (fun hxC ↦ Or.inr ⟨x, hxC, rfl⟩))⟩, rfl⟩
  · rintro ⟨x, ⟨hxB, hxAC⟩, rfl⟩
    refine ⟨⟨x, hxB, rfl⟩, ?_⟩
    rintro (⟨x', hx', hEq⟩ | ⟨x', hx', hEq⟩)
    · exact hxAC (Or.inl (e.injective hEq ▸ hx'))
    · exact hxAC (Or.inr (e.injective hEq ▸ hx'))

/-- Transporting `Combinatorics.MoverWins` forward along a bijection `e : X ≃ Y` under a
board-restricted family correspondence on `B`. -/
lemma MoverWins.map (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)} {ℱ' : Set (Finset Y)}
    (hℱ : ∀ S ⊆ B, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ) :
    ∀ {A C : Finset X}, A ⊆ B → C ⊆ B → MoverWins B ℱ A C →
      MoverWins (B.map e.toEmbedding) ℱ' (A.map e.toEmbedding) (C.map e.toEmbedding) := by
  intro A C hA hC h
  induction h with
  | @now A C m hm hWin =>
    have hSub : insert m A ⊆ B := Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hm).1, hA⟩
    exact MoverWins.now (e.toEmbedding m)
      (by rw [map_sdiff_union]; exact Finset.mem_map_of_mem _ hm)
      (by rw [insert_map_emb]; exact (hℱ _ hSub).mpr hWin)
  | @step A C m hm hne hSafe _ ih =>
    have hmA : insert m A ⊆ B := Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hm).1, hA⟩
    refine MoverWins.step (e.toEmbedding m)
      (by rw [map_sdiff_union]; exact Finset.mem_map_of_mem _ hm)
      (by rw [insert_map_emb, map_sdiff_union]; exact hne.map) ?_ ?_
    · intro y hy
      rw [insert_map_emb, map_sdiff_union] at hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hy
      rw [insert_map_emb, hℱ _ (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hr).1, hC⟩)]
      exact hSafe r hr
    · intro y hy
      rw [insert_map_emb, map_sdiff_union] at hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hy
      rw [insert_map_emb, insert_map_emb]
      exact ih r hr hmA (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hr).1, hC⟩)

/-- Bijection invariance of `Combinatorics.MoverWins` for positions contained in the board `B`. -/
theorem moverWins_map_iff_of_subset (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S ⊆ B, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ)
    {A C : Finset X} (hA : A ⊆ B) (hC : C ⊆ B) :
    MoverWins (B.map e.toEmbedding) ℱ' (A.map e.toEmbedding) (C.map e.toEmbedding) ↔
      MoverWins B ℱ A C := by
  refine ⟨fun h ↦ ?_, MoverWins.map e hℱ hA hC⟩
  have hℱ' : ∀ T ⊆ B.map e.toEmbedding, T.map e.symm.toEmbedding ∈ ℱ ↔ T ∈ ℱ' := by
    intro T hT
    have hSub : T.map e.symm.toEmbedding ⊆ B := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨x', hx', hEq⟩ := Finset.mem_map.mp (hT hy)
      simpa [← hEq] using hx'
    have hMap : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by ext y; simp
    simpa [hMap] using (hℱ (T.map e.symm.toEmbedding) hSub).symm
  simpa [Finset.map_map] using
    h.map e.symm hℱ' (Finset.map_subset_map.mpr hA) (Finset.map_subset_map.mpr hC)

/-- Bijection invariance of `Combinatorics.OpponentDraws` for positions contained in `B`. -/
theorem opponentDraws_map_iff_of_subset (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S ⊆ B, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ)
    {A C : Finset X} (hA : A ⊆ B) (hC : C ⊆ B) :
    OpponentDraws (B.map e.toEmbedding) ℱ' (A.map e.toEmbedding) (C.map e.toEmbedding) ↔
      OpponentDraws B ℱ A C := by
  rw [opponentDraws_iff_not_moverWins, opponentDraws_iff_not_moverWins,
    moverWins_map_iff_of_subset e hℱ hA hC]

/-- Transporting `Combinatorics.OpponentDraws` forward along a bijection `e : X ≃ Y`. -/
lemma OpponentDraws.map (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)} {ℱ' : Set (Finset Y)}
    (hℱ : ∀ S ⊆ B, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ)
    {A C : Finset X} (hA : A ⊆ B) (hC : C ⊆ B) (h : OpponentDraws B ℱ A C) :
    OpponentDraws (B.map e.toEmbedding) ℱ' (A.map e.toEmbedding) (C.map e.toEmbedding) :=
  (opponentDraws_map_iff_of_subset e hℱ hA hC).mpr h

/-- Bijection invariance of `Combinatorics.OpponentWins` for positions contained in `B`. -/
theorem opponentWins_map_iff_of_subset (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S ⊆ B, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ)
    {A C : Finset X} (hA : A ⊆ B) (hC : C ⊆ B) :
    OpponentWins (B.map e.toEmbedding) ℱ' (A.map e.toEmbedding) (C.map e.toEmbedding) ↔
      OpponentWins B ℱ A C := by
  rw [opponentWins_iff, opponentWins_iff, map_sdiff_union]
  simp only [Finset.map_nonempty]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine ⟨fun h m hm ↦ ?_, fun h y hy ↦ ?_⟩
    · have hMem := h (e.toEmbedding m) (Finset.mem_map_of_mem _ hm)
      rwa [insert_map_emb, hℱ _ (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hm).1, hA⟩)]
        at hMem
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hy
      rw [insert_map_emb, hℱ _ (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hm).1, hA⟩)]
      exact h m hm
  · refine ⟨fun h m hm ↦ ?_, fun h y hy ↦ ?_⟩
    · have hM := h (e.toEmbedding m) (Finset.mem_map_of_mem _ hm)
      rw [insert_map_emb] at hM
      exact (moverWins_map_iff_of_subset e hℱ hC
        (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hm).1, hA⟩)).mp hM
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hy
      rw [insert_map_emb]
      exact (moverWins_map_iff_of_subset e hℱ hC
        (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hm).1, hA⟩)).mpr (h m hm)

/-- Transporting `Combinatorics.OpponentWins` forward along a bijection `e : X ≃ Y`. -/
lemma OpponentWins.map (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)} {ℱ' : Set (Finset Y)}
    (hℱ : ∀ S ⊆ B, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ)
    {A C : Finset X} (hA : A ⊆ B) (hC : C ⊆ B) (h : OpponentWins B ℱ A C) :
    OpponentWins (B.map e.toEmbedding) ℱ' (A.map e.toEmbedding) (C.map e.toEmbedding) :=
  (opponentWins_map_iff_of_subset e hℱ hA hC).mpr h

/-- Bijection invariance of `Combinatorics.MoverDraws` for positions contained in `B`. -/
theorem moverDraws_map_iff_of_subset (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S ⊆ B, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ)
    {A C : Finset X} (hA : A ⊆ B) (hC : C ⊆ B) :
    MoverDraws (B.map e.toEmbedding) ℱ' (A.map e.toEmbedding) (C.map e.toEmbedding) ↔
      MoverDraws B ℱ A C := by
  rw [moverDraws_iff_not_opponentWins, moverDraws_iff_not_opponentWins,
    opponentWins_map_iff_of_subset e hℱ hA hC]

/-- Transporting `Combinatorics.MoverDraws` forward along a bijection `e : X ≃ Y`. -/
lemma MoverDraws.map (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)} {ℱ' : Set (Finset Y)}
    (hℱ : ∀ S ⊆ B, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ)
    {A C : Finset X} (hA : A ⊆ B) (hC : C ⊆ B) (h : MoverDraws B ℱ A C) :
    MoverDraws (B.map e.toEmbedding) ℱ' (A.map e.toEmbedding) (C.map e.toEmbedding) :=
  (moverDraws_map_iff_of_subset e hℱ hA hC).mpr h

private lemma moverWins_map_unrestricted_aux (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ) :
    ∀ {A C : Finset X}, MoverWins B ℱ A C →
      MoverWins (B.map e.toEmbedding) ℱ' (A.map e.toEmbedding) (C.map e.toEmbedding) := by
  intro A C h
  induction h with
  | now m hm hWin =>
    exact MoverWins.now (e.toEmbedding m)
      (by rw [map_sdiff_union]; exact Finset.mem_map_of_mem _ hm)
      (by rw [insert_map_emb, hℱ]; exact hWin)
  | step m hm hne hSafe _ ih =>
    refine MoverWins.step (e.toEmbedding m)
      (by rw [map_sdiff_union]; exact Finset.mem_map_of_mem _ hm)
      (by rw [insert_map_emb, map_sdiff_union]; exact hne.map) ?_ ?_
    · intro y hy
      rw [insert_map_emb, map_sdiff_union] at hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hy
      rw [insert_map_emb, hℱ]; exact hSafe r hr
    · intro y hy
      rw [insert_map_emb, map_sdiff_union] at hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hy
      rw [insert_map_emb, insert_map_emb]; exact ih r hr

/-- Unrestricted bijection invariance of `Combinatorics.MoverWins`. -/
theorem moverWins_map_iff (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)} {ℱ' : Set (Finset Y)}
    (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ) (A C : Finset X) :
    MoverWins (B.map e.toEmbedding) ℱ' (A.map e.toEmbedding) (C.map e.toEmbedding) ↔
      MoverWins B ℱ A C := by
  refine ⟨fun h ↦ ?_, moverWins_map_unrestricted_aux e hℱ⟩
  have hℱ' : ∀ T : Finset Y, T.map e.symm.toEmbedding ∈ ℱ ↔ T ∈ ℱ' := fun T ↦ by
    have hMap : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by ext y; simp
    simpa [hMap] using (hℱ (T.map e.symm.toEmbedding)).symm
  simpa [Finset.map_map] using moverWins_map_unrestricted_aux e.symm hℱ' h

/-- Unrestricted bijection invariance of `Combinatorics.OpponentDraws`. -/
theorem opponentDraws_map_iff (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)} {ℱ' : Set (Finset Y)}
    (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ) (A C : Finset X) :
    OpponentDraws (B.map e.toEmbedding) ℱ' (A.map e.toEmbedding) (C.map e.toEmbedding) ↔
      OpponentDraws B ℱ A C := by
  rw [opponentDraws_iff_not_moverWins, opponentDraws_iff_not_moverWins,
    moverWins_map_iff e hℱ A C]

/-- Unrestricted bijection invariance of `Combinatorics.OpponentWins`. -/
theorem opponentWins_map_iff (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)} {ℱ' : Set (Finset Y)}
    (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ) (A C : Finset X) :
    OpponentWins (B.map e.toEmbedding) ℱ' (A.map e.toEmbedding) (C.map e.toEmbedding) ↔
      OpponentWins B ℱ A C := by
  rw [opponentWins_iff, opponentWins_iff, map_sdiff_union]
  simp only [Finset.map_nonempty]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine ⟨fun h m hm ↦ ?_, fun h y hy ↦ ?_⟩
    · have hMem := h (e.toEmbedding m) (Finset.mem_map_of_mem _ hm)
      rwa [insert_map_emb, hℱ] at hMem
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hy
      rw [insert_map_emb, hℱ]; exact h m hm
  · refine ⟨fun h m hm ↦ ?_, fun h y hy ↦ ?_⟩
    · have hM := h (e.toEmbedding m) (Finset.mem_map_of_mem _ hm)
      rw [insert_map_emb] at hM
      exact (moverWins_map_iff e hℱ C (insert m A)).mp hM
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hy
      rw [insert_map_emb]
      exact (moverWins_map_iff e hℱ C (insert m A)).mpr (h m hm)

/-- Unrestricted bijection invariance of `Combinatorics.MoverDraws`. -/
theorem moverDraws_map_iff (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)} {ℱ' : Set (Finset Y)}
    (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ) (A C : Finset X) :
    MoverDraws (B.map e.toEmbedding) ℱ' (A.map e.toEmbedding) (C.map e.toEmbedding) ↔
      MoverDraws B ℱ A C := by
  rw [moverDraws_iff_not_opponentWins, moverDraws_iff_not_opponentWins,
    opponentWins_map_iff e hℱ A C]

@[simp] lemma moverWins_map_preimage_iff (e : X ≃ Y) (B : Finset X) (ℱ : Set (Finset X))
    (A C : Finset X) :
    MoverWins (B.map e.toEmbedding) (Finset.map e.symm.toEmbedding ⁻¹' ℱ)
      (A.map e.toEmbedding) (C.map e.toEmbedding) ↔ MoverWins B ℱ A C := by
  refine moverWins_map_iff e (fun S ↦ ?_) A C
  have hMap : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by ext x; simp
  simp [Set.mem_preimage, hMap]

@[simp] lemma opponentWins_map_preimage_iff (e : X ≃ Y) (B : Finset X) (ℱ : Set (Finset X))
    (A C : Finset X) :
    OpponentWins (B.map e.toEmbedding) (Finset.map e.symm.toEmbedding ⁻¹' ℱ)
      (A.map e.toEmbedding) (C.map e.toEmbedding) ↔ OpponentWins B ℱ A C := by
  refine opponentWins_map_iff e (fun S ↦ ?_) A C
  have hMap : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by ext x; simp
  simp [Set.mem_preimage, hMap]

@[simp] lemma opponentDraws_map_preimage_iff (e : X ≃ Y) (B : Finset X) (ℱ : Set (Finset X))
    (A C : Finset X) :
    OpponentDraws (B.map e.toEmbedding) (Finset.map e.symm.toEmbedding ⁻¹' ℱ)
      (A.map e.toEmbedding) (C.map e.toEmbedding) ↔ OpponentDraws B ℱ A C := by
  refine opponentDraws_map_iff (B := B) e (fun S ↦ ?_) A C
  have hMap : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by ext x; simp
  simp [Set.mem_preimage, hMap]

@[simp] lemma moverDraws_map_preimage_iff (e : X ≃ Y) (B : Finset X) (ℱ : Set (Finset X))
    (A C : Finset X) :
    MoverDraws (B.map e.toEmbedding) (Finset.map e.symm.toEmbedding ⁻¹' ℱ)
      (A.map e.toEmbedding) (C.map e.toEmbedding) ↔ MoverDraws B ℱ A C := by
  refine moverDraws_map_iff (B := B) e (fun S ↦ ?_) A C
  have hMap : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by ext x; simp
  simp [Set.mem_preimage, hMap]

end Equivariance

section PermEquivariance

/-- Board-symmetry invariance of `Combinatorics.MoverWins` under a permutation `e` fixing `B` and
preserving `ℱ` on subsets of `B`. -/
theorem moverWins_map_perm_iff (e : Equiv.Perm X) {B : Finset X} {ℱ : Set (Finset X)}
    (hB : B.map e.toEmbedding = B) (hℱ : ∀ S ⊆ B, S.map e.toEmbedding ∈ ℱ ↔ S ∈ ℱ)
    {A C : Finset X} (hA : A ⊆ B) (hC : C ⊆ B) :
    MoverWins B ℱ (A.map e.toEmbedding) (C.map e.toEmbedding) ↔ MoverWins B ℱ A C := by
  have hIff := moverWins_map_iff_of_subset e hℱ hA hC
  rwa [hB] at hIff

/-- Board-symmetry invariance of `Combinatorics.OpponentWins` under a permutation `e` fixing `B`
and preserving `ℱ` on subsets of `B`. -/
theorem opponentWins_map_perm_iff (e : Equiv.Perm X) {B : Finset X} {ℱ : Set (Finset X)}
    (hB : B.map e.toEmbedding = B) (hℱ : ∀ S ⊆ B, S.map e.toEmbedding ∈ ℱ ↔ S ∈ ℱ)
    {A C : Finset X} (hA : A ⊆ B) (hC : C ⊆ B) :
    OpponentWins B ℱ (A.map e.toEmbedding) (C.map e.toEmbedding) ↔ OpponentWins B ℱ A C := by
  have hIff := opponentWins_map_iff_of_subset e hℱ hA hC
  rwa [hB] at hIff

/-- Board-symmetry invariance of `Combinatorics.OpponentDraws` under a permutation `e` fixing `B`
and preserving `ℱ` on subsets of `B`. -/
theorem opponentDraws_map_perm_iff (e : Equiv.Perm X) {B : Finset X} {ℱ : Set (Finset X)}
    (hB : B.map e.toEmbedding = B) (hℱ : ∀ S ⊆ B, S.map e.toEmbedding ∈ ℱ ↔ S ∈ ℱ)
    {A C : Finset X} (hA : A ⊆ B) (hC : C ⊆ B) :
    OpponentDraws B ℱ (A.map e.toEmbedding) (C.map e.toEmbedding) ↔ OpponentDraws B ℱ A C := by
  have hIff := opponentDraws_map_iff_of_subset e hℱ hA hC
  rwa [hB] at hIff

/-- Board-symmetry invariance of `Combinatorics.MoverDraws` under a permutation `e` fixing `B`
and preserving `ℱ` on subsets of `B`. -/
theorem moverDraws_map_perm_iff (e : Equiv.Perm X) {B : Finset X} {ℱ : Set (Finset X)}
    (hB : B.map e.toEmbedding = B) (hℱ : ∀ S ⊆ B, S.map e.toEmbedding ∈ ℱ ↔ S ∈ ℱ)
    {A C : Finset X} (hA : A ⊆ B) (hC : C ⊆ B) :
    MoverDraws B ℱ (A.map e.toEmbedding) (C.map e.toEmbedding) ↔ MoverDraws B ℱ A C := by
  have hIff := moverDraws_map_iff_of_subset e hℱ hA hC
  rwa [hB] at hIff

end PermEquivariance

/-! ### Hales–Jewett Pairing Draw Criterion -/

private lemma opponentDraws_of_pairing_aux {B : Finset X} {ℱ : Set (Finset X)} :
    ∀ k : ℕ, ∀ A C : Finset X, ∀ P : Finset (Finset X),
      (B \ (A ∪ C)).card = k → A ⊆ B \ C → (∀ p ∈ P, p ⊆ B \ (A ∪ C)) →
      (∀ p ∈ P, p.card = 2) → (P : Set (Finset X)).PairwiseDisjoint id →
      (∀ W ∈ ℱ, W ⊆ B \ C → ∃ p ∈ P, p ⊆ W) → OpponentDraws B ℱ A C := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro A C P hk hAC hPSub hPCard hPDisj hPCov
    refine OpponentDraws.of_step ?_ ?_
    · intro m hm hWin
      have hmS := Finset.mem_sdiff.mp hm
      have hSub : insert m A ⊆ B \ C := Finset.insert_subset_iff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hmS.1, fun hmC ↦ hmS.2 (Finset.mem_union_right _ hmC)⟩, hAC⟩
      obtain ⟨p, hpP, hpSub⟩ := hPCov (insert m A) hWin hSub
      have hSubSing : p ⊆ {m} := fun x hx ↦ by
        rcases Finset.mem_insert.mp (hpSub hx) with rfl | hxA
        · exact Finset.mem_singleton_self x
        · exact absurd (Finset.mem_union_left _ hxA) (Finset.mem_sdiff.mp (hPSub p hpP hx)).2
      have hCardLe := (Finset.card_le_card hSubSing).trans (Finset.card_singleton m).le
      have hCard2 := hPCard p hpP
      omega
    · intro m hm
      by_cases hEmpty : B \ (insert m A ∪ C) = ∅
      · exact Or.inl hEmpty
      · have hne : (B \ (insert m A ∪ C)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
        have hStep : ∀ r ∈ B \ (insert m A ∪ C),
            (∀ p ∈ P, r ∉ p → m ∉ p) → OpponentDraws B ℱ (insert m A) (insert r C) := by
          intro r hr hNoM
          have hmS := Finset.mem_sdiff.mp hm
          have hrS := Finset.mem_sdiff.mp hr
          have hAC' : insert m A ⊆ B \ insert r C := fun x hx ↦ Finset.mem_sdiff.mpr
            ⟨(Finset.mem_insert.mp hx).elim (fun hEq ↦ hEq ▸ hmS.1)
              (fun hxA ↦ (Finset.mem_sdiff.mp (hAC hxA)).1),
             fun hMem ↦ (Finset.mem_insert.mp hMem).elim
              (fun hEq ↦ hrS.2 (Finset.mem_union_left _ (hEq ▸ hx)))
              ((Finset.mem_insert.mp hx).elim
                (fun hEq hmC ↦ hmS.2 (Finset.mem_union_right _ (hEq ▸ hmC)))
                (fun hxA ↦ (Finset.mem_sdiff.mp (hAC hxA)).2))⟩
          let P' := P.filter (fun p ↦ r ∉ p)
          have hP'Sub : ∀ p ∈ P', p ⊆ B \ (insert m A ∪ insert r C) := fun p hp x hx ↦ by
            obtain ⟨hpP, hrp⟩ := Finset.mem_filter.mp hp
            have hxS := Finset.mem_sdiff.mp (hPSub p hpP hx)
            refine Finset.mem_sdiff.mpr ⟨hxS.1, fun hU ↦ ?_⟩
            rcases Finset.mem_union.mp hU with hxA | hxC
            · exact (Finset.mem_insert.mp hxA).elim (fun hEq ↦ hNoM p hpP hrp (hEq ▸ hx))
                (fun hxA' ↦ hxS.2 (Finset.mem_union_left _ hxA'))
            · exact (Finset.mem_insert.mp hxC).elim (fun hEq ↦ hrp (hEq ▸ hx))
                (fun hxC' ↦ hxS.2 (Finset.mem_union_right _ hxC'))
          have hP'Card : ∀ p ∈ P', p.card = 2 := fun p hp ↦ hPCard p (Finset.mem_filter.mp hp).1
          have hP'Disj : (P' : Set (Finset X)).PairwiseDisjoint id :=
            hPDisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
          have hP'Cov : ∀ W ∈ ℱ, W ⊆ B \ insert r C → ∃ p ∈ P', p ⊆ W := fun W hW hWSub ↦ by
            have hWSub' : W ⊆ B \ C := fun x hx ↦
              have hxS := Finset.mem_sdiff.mp (hWSub hx)
              Finset.mem_sdiff.mpr ⟨hxS.1, fun hxC ↦ hxS.2 (Finset.mem_insert_of_mem hxC)⟩
            obtain ⟨p, hpP, hpW⟩ := hPCov W hW hWSub'
            exact ⟨p, Finset.mem_filter.mpr ⟨hpP, fun hrp ↦
              (Finset.mem_sdiff.mp (hWSub (hpW hrp))).2 (Finset.mem_insert_self r C)⟩, hpW⟩
          have hCard : (B \ (insert m A ∪ insert r C)).card < k := by
            rw [← hk]
            exact (card_sdiff_insert_right_lt hr).trans (card_sdiff_insert_left_lt hm)
          exact ih _ hCard (insert m A) (insert r C) P' rfl hAC' hP'Sub hP'Card hP'Disj hP'Cov
        by_cases hHit : ∃ p₀ ∈ P, m ∈ p₀
        · obtain ⟨p₀, hp₀P, hmp₀⟩ := hHit
          have hCard2 := hPCard p₀ hp₀P
          have hErPos : 0 < (p₀.erase m).card := by
            rw [Finset.card_erase_of_mem hmp₀, hCard2]; omega
          obtain ⟨r, hrEr⟩ := Finset.card_pos.mp hErPos
          obtain ⟨hrm, hrp₀⟩ := Finset.mem_erase.mp hrEr
          have hrSdiff : r ∈ B \ (insert m A ∪ C) :=
            mem_sdiff_insert_left_of_ne (hPSub p₀ hp₀P hrp₀) hrm
          refine Or.inr (Or.inr ⟨r, hrSdiff, hStep r hrSdiff fun p hp hrp hmp ↦ ?_⟩)
          exact Finset.disjoint_left.mp (hPDisj hp hp₀P fun hEq ↦ hrp (hEq ▸ hrp₀)) hmp hmp₀
        · push Not at hHit
          obtain ⟨r, hr⟩ := hne
          exact Or.inr (Or.inr ⟨r, hr, hStep r hr fun p hp _ ↦ hHit p hp⟩)

/-- **Hales–Jewett Pairing Draw Criterion**: if `A ⊆ B \ C` and `P` is a pairwise-disjoint
collection of $2$-element subsets of `B \ (A ∪ C)` hitting every potential winning set
`W ∈ ℱ` contained in `B \ C`, then the opponent can force at least a draw from `(A, C)`. -/
theorem opponentDraws_of_pairing {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X}
    (hAC : A ⊆ B \ C) (P : Finset (Finset X)) (hSub : ∀ p ∈ P, p ⊆ B \ (A ∪ C))
    (hCard : ∀ p ∈ P, p.card = 2) (hDisj : (P : Set (Finset X)).PairwiseDisjoint id)
    (hCov : ∀ W ∈ ℱ, W ⊆ B \ C → ∃ p ∈ P, p ⊆ W) :
    OpponentDraws B ℱ A C :=
  opponentDraws_of_pairing_aux (B \ (A ∪ C)).card A C P rfl hAC hSub hCard hDisj hCov

/-- **Hales–Jewett Pairing Draw Criterion** from the empty board: if `P` is a pairwise-disjoint
collection of $2$-element subsets of `B` hitting every winning set `W ∈ ℱ` contained in `B`,
then the second player forces at least a draw from `(∅, ∅)`. -/
theorem opponentDraws_empty_of_pairing {B : Finset X} {ℱ : Set (Finset X)}
    (P : Finset (Finset X)) (hSub : ∀ p ∈ P, p ⊆ B) (hCard : ∀ p ∈ P, p.card = 2)
    (hDisj : (P : Set (Finset X)).PairwiseDisjoint id)
    (hCov : ∀ W ∈ ℱ, W ⊆ B → ∃ p ∈ P, p ⊆ W) :
    OpponentDraws B ℱ ∅ ∅ := by
  refine opponentDraws_of_pairing (Finset.empty_subset _) P ?_ hCard hDisj ?_
  · simpa only [Finset.empty_union, Finset.sdiff_empty] using hSub
  · simpa only [Finset.sdiff_empty] using hCov

end GamePredicates

/-! ### Non-Vacuity Witnesses on `Fin 2` -/

section Witnesses

/-- Positive non-vacuity witness for `Combinatorics.MoverWins` on `Fin 2`. -/
lemma exists_moverWins_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), IsUpperSet ℱ ∧ MoverWins Finset.univ ℱ ∅ ∅ := by
  refine ⟨{S : Finset (Fin 2) | (0 : Fin 2) ∈ S}, fun _ _ hSub hS ↦ hSub hS, ?_⟩
  exact MoverWins.now 0 (by simp) (Finset.mem_insert_self 0 ∅)

/-- Positive non-vacuity witness for `Combinatorics.OpponentDraws` on `Fin 2`. -/
lemma exists_opponentDraws_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), IsUpperSet ℱ ∧ OpponentDraws Finset.univ ℱ ∅ ∅ := by
  refine ⟨{S : Finset (Fin 2) | S = Finset.univ}, fun S T hSub hS ↦ ?_, ?_⟩
  · rw [Set.mem_ofPred_eq] at hS ⊢
    subst hS
    exact Finset.eq_univ_iff_forall.mpr fun x ↦ hSub (Finset.mem_univ x)
  · refine opponentDraws_empty_of_pairing {(Finset.univ : Finset (Fin 2))}
      (fun p hp ↦ by rw [Finset.mem_singleton.mp hp])
      (fun p hp ↦ by rw [Finset.mem_singleton.mp hp]; decide)
      (fun p hp q hq hpq ↦ absurd (by rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hq])
        hpq) ?_
    intro W hW _
    rw [Set.mem_ofPred_eq] at hW
    exact ⟨Finset.univ, Finset.mem_singleton_self _, hW.symm.subset⟩

/-- Negative separation witness for `Combinatorics.MoverWins` on `Fin 2`. -/
lemma exists_not_moverWins_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), IsUpperSet ℱ ∧ ¬ MoverWins Finset.univ ℱ ∅ ∅ := by
  obtain ⟨ℱ, hℱ, hD⟩ := exists_opponentDraws_fin_two
  exact ⟨ℱ, hℱ, opponentDraws_iff_not_moverWins.mp hD⟩

/-- Negative separation witness for `Combinatorics.OpponentDraws` on `Fin 2`. -/
lemma exists_not_opponentDraws_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), IsUpperSet ℱ ∧ ¬ OpponentDraws Finset.univ ℱ ∅ ∅ := by
  obtain ⟨ℱ, hℱ, hW⟩ := exists_moverWins_fin_two
  exact ⟨ℱ, hℱ, hW.not_opponentDraws⟩

end Witnesses

end Combinatorics
