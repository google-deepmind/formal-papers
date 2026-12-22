module

public import PaperLib.Combinatorics.PositionalGame.Achievement
public import PaperLib.Combinatorics.PositionalGame.MakerBreaker
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# `(p, q)`-Biased Achievement Positional Games and Graph Achievement Numbers

General theory of `(p, q)`-biased strong (Maker–Maker) and weak (Maker–Breaker) achievement
positional games on a finite board `B ⊆ X` with winning family `ℱ ⊆ 𝒫(X)`, together with their
specialization to graph achievement on complete graphs `K_N`.

In each round, the mover claims `min p |B \ (A ∪ C)|` unclaimed elements (`P`), and if the board
remains nonempty without an immediate win, the opponent claims `min q |B \ ((A ∪ P) ∪ C)|`
elements (`Q`). Specializing to `K_N` yields `biasedAchievementNum p q H`,
`biasedWeakAchievementNum p q H`, their `(1, 1)` cases `achievementNum H` and
`weakAchievementNum H`, Harary's tree achievement conjecture, and equal-achievement graphs.

## Main declarations

- **Biased games**: `Combinatorics.BiasedStrongWins`, `Combinatorics.BiasedWeakWins`,
  `Combinatorics.BiasedWeakWins.of_step`, `Combinatorics.biasedStrongWins_iff`,
  `Combinatorics.biasedWeakWins_iff`, `Combinatorics.BiasedStrongWins.to_biasedWeakWins`,
  `Combinatorics.BiasedWeakWins.mono_family`, `Combinatorics.BiasedStrongWins.mono_family`,
  `Combinatorics.biasedStrongWins_one_one_iff_moverWins`,
  `Combinatorics.biasedWeakWins_one_one_iff_exists_makerWins`,
  `Combinatorics.biasedStrongWins_map_iff`, `Combinatorics.biasedWeakWins_map_iff`,
  `Combinatorics.biasedStrongWins_of_invariant`, `Combinatorics.not_biasedWeakWins_of_invariant`.
- **Graph achievement**: `Combinatorics.graphAchievementFamily`,
  `Combinatorics.BiasedStrongGraphWins`, `Combinatorics.BiasedWeakGraphWins`,
  `Combinatorics.biasedAchievementNum`, `Combinatorics.biasedWeakAchievementNum`,
  `Combinatorics.achievementNum`, `Combinatorics.weakAchievementNum`,
  `Combinatorics.biasedWeakAchievementNum_le_biasedAchievementNum`,
  `Combinatorics.card_le_biasedWeakAchievementNum`,
  `Combinatorics.not_biasedWeakGraphWins_of_lt_card`.
- **Witnesses and Harary conjectures**: `Combinatorics.achievementNum_top_fin_two`,
  `Combinatorics.weakAchievementNum_top_fin_two`, `Combinatorics.achievementNum_pathGraph_three`,
  `Combinatorics.weakAchievementNum_pathGraph_three`, `Combinatorics.HararyTreeMinConjecture`,
  `Combinatorics.HararyTreeMaxConjecture`, `Combinatorics.HararyTreeConjecture`,
  `Combinatorics.IsHararyEqualAchievementGraph`.

## References

* Zhong Huang, Yusuke Kobayashi, Yaping Mao, Bo Ning, Xiumin Wang, *On the two problems in
  Ramsey achievement games*, arXiv:2408.01479 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### 1. General `(p, q)`-Biased Strong and Weak Achievement Games -/

section GamePredicates
variable {X : Type*} [DecidableEq X]

/-- Mover (`A`) forces a `(p, q)`-biased strong achievement win against opponent (`C`) on `B`.

Unlike `BiasedWeakWins`, there is no `done` constructor: the mover must play a nonempty batch `P`,
so even when `∅ ∈ ℱ` (e.g., an edgeless target graph on `K_1`), an empty board is not a strong
win. -/
inductive BiasedStrongWins (p q : ℕ) (B : Finset X) (ℱ : Set (Finset X)) :
    Finset X → Finset X → Prop where
  /-- Immediate win on move `P` of size `min p |B \ (A ∪ C)|`. -/
  | now {A C P : Finset X} (hSub : P ⊆ B \ (A ∪ C))
      (hCard : P.card = min p (B \ (A ∪ C)).card) (hne : P.Nonempty)
      (hWin : A ∪ P ∈ ℱ) : BiasedStrongWins p q B ℱ A C
  /-- Inductive step: board stays nonempty, no `q`-reply `Q` wins for opponent, and mover wins
  after every reply `Q`. -/
  | step {A C P : Finset X} (hSub : P ⊆ B \ (A ∪ C))
      (hCard : P.card = min p (B \ (A ∪ C)).card) (hne : P.Nonempty)
      (hneRem : (B \ ((A ∪ P) ∪ C)).Nonempty)
      (hSafe : ∀ Q : Finset X, Q ⊆ B \ ((A ∪ P) ∪ C) →
        Q.card = min q (B \ ((A ∪ P) ∪ C)).card → C ∪ Q ∉ ℱ)
      (hNext : ∀ Q : Finset X, Q ⊆ B \ ((A ∪ P) ∪ C) →
        Q.card = min q (B \ ((A ∪ P) ∪ C)).card → BiasedStrongWins p q B ℱ (A ∪ P) (C ∪ Q)) :
      BiasedStrongWins p q B ℱ A C

/-- Maker (`A`) forces a `(p, q)`-biased weak achievement win against Breaker (`C`) on `B`.

Includes the `done` constructor for positions with `A ∈ ℱ`, so an edgeless target graph (`∅ ∈ ℱ`)
is already a weak win from `(∅, ∅)` even on an empty board. -/
inductive BiasedWeakWins (p q : ℕ) (B : Finset X) (ℱ : Set (Finset X)) :
    Finset X → Finset X → Prop where
  /-- Maker already holds a winning set `A ∈ ℱ`. -/
  | done {A C : Finset X} (hWin : A ∈ ℱ) : BiasedWeakWins p q B ℱ A C
  /-- Maker wins immediately on move `P` of size `min p |B \ (A ∪ C)|`. -/
  | now {A C P : Finset X} (hSub : P ⊆ B \ (A ∪ C))
      (hCard : P.card = min p (B \ (A ∪ C)).card) (hne : P.Nonempty)
      (hWin : A ∪ P ∈ ℱ) : BiasedWeakWins p q B ℱ A C
  /-- Inductive step: Maker plays `P`, board stays nonempty, and Maker wins after every reply `Q`.
-/
  | step {A C P : Finset X} (hSub : P ⊆ B \ (A ∪ C))
      (hCard : P.card = min p (B \ (A ∪ C)).card) (hne : P.Nonempty)
      (hneRem : (B \ ((A ∪ P) ∪ C)).Nonempty)
      (hNext : ∀ Q : Finset X, Q ⊆ B \ ((A ∪ P) ∪ C) →
        Q.card = min q (B \ ((A ∪ P) ∪ C)).card → BiasedWeakWins p q B ℱ (A ∪ P) (C ∪ Q)) :
      BiasedWeakWins p q B ℱ A C

/-- Combined disjunctive step constructor for `Combinatorics.BiasedWeakWins`. -/
theorem BiasedWeakWins.of_step {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    {A C P : Finset X} (hSub : P ⊆ B \ (A ∪ C)) (hCard : P.card = min p (B \ (A ∪ C)).card)
    (hne : P.Nonempty) (hNext : A ∪ P ∈ ℱ ∨ ((B \ ((A ∪ P) ∪ C)).Nonempty ∧
      ∀ Q : Finset X, Q ⊆ B \ ((A ∪ P) ∪ C) →
        Q.card = min q (B \ ((A ∪ P) ∪ C)).card → BiasedWeakWins p q B ℱ (A ∪ P) (C ∪ Q))) :
    BiasedWeakWins p q B ℱ A C :=
  hNext.elim (BiasedWeakWins.now hSub hCard hne) fun ⟨hR, hQ⟩ ↦
    BiasedWeakWins.step hSub hCard hne hR hQ

/-- Unfolding characterization of `Combinatorics.BiasedStrongWins`. -/
theorem biasedStrongWins_iff {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X} :
    BiasedStrongWins p q B ℱ A C ↔
      ∃ P ⊆ B \ (A ∪ C), P.card = min p (B \ (A ∪ C)).card ∧ P.Nonempty ∧
        (A ∪ P ∈ ℱ ∨ ((B \ ((A ∪ P) ∪ C)).Nonempty ∧
          (∀ Q : Finset X, Q ⊆ B \ ((A ∪ P) ∪ C) →
            Q.card = min q (B \ ((A ∪ P) ∪ C)).card → C ∪ Q ∉ ℱ) ∧
          (∀ Q : Finset X, Q ⊆ B \ ((A ∪ P) ∪ C) →
            Q.card = min q (B \ ((A ∪ P) ∪ C)).card →
            BiasedStrongWins p q B ℱ (A ∪ P) (C ∪ Q)))) := by
  refine ⟨fun h ↦ by cases h with
    | now hS hC hn hW => exact ⟨_, hS, hC, hn, Or.inl hW⟩
    | step hS hC hn hR hSa hN => exact ⟨_, hS, hC, hn, Or.inr ⟨hR, hSa, hN⟩⟩,
    fun ⟨_, hS, hC, hn, h⟩ ↦ h.elim (BiasedStrongWins.now hS hC hn) fun ⟨hR, hSa, hN⟩ ↦
      BiasedStrongWins.step hS hC hn hR hSa hN⟩

/-- Unfolding characterization of `Combinatorics.BiasedWeakWins`. -/
theorem biasedWeakWins_iff {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)} {A C : Finset X} :
    BiasedWeakWins p q B ℱ A C ↔
      A ∈ ℱ ∨ ∃ P ⊆ B \ (A ∪ C), P.card = min p (B \ (A ∪ C)).card ∧ P.Nonempty ∧
        (A ∪ P ∈ ℱ ∨ ((B \ ((A ∪ P) ∪ C)).Nonempty ∧
          ∀ Q : Finset X, Q ⊆ B \ ((A ∪ P) ∪ C) →
            Q.card = min q (B \ ((A ∪ P) ∪ C)).card →
            BiasedWeakWins p q B ℱ (A ∪ P) (C ∪ Q))) := by
  refine ⟨fun h ↦ by cases h with
    | done hW => exact Or.inl hW
    | now hS hC hn hW => exact Or.inr ⟨_, hS, hC, hn, Or.inl hW⟩
    | step hS hC hn hR hN => exact Or.inr ⟨_, hS, hC, hn, Or.inr ⟨hR, hN⟩⟩,
    fun h ↦ h.elim BiasedWeakWins.done fun ⟨_, hS, hC, hn, hN⟩ ↦
      BiasedWeakWins.of_step hS hC hn hN⟩

/-- Any strong winning position has at least one unclaimed element on the board. -/
theorem BiasedStrongWins.nonempty_sdiff {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    {A C : Finset X} (h : BiasedStrongWins p q B ℱ A C) : (B \ (A ∪ C)).Nonempty := by
  cases h with | now hSub _ hne _ | step hSub _ hne _ _ _ => exact hne.mono hSub

/-- A strong `(p, q)`-achievement win implies a weak `(p, q)`-achievement win. -/
theorem BiasedStrongWins.to_biasedWeakWins {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    {A C : Finset X} (h : BiasedStrongWins p q B ℱ A C) : BiasedWeakWins p q B ℱ A C := by
  induction h with
  | now hSub hCard hne hWin => exact BiasedWeakWins.now hSub hCard hne hWin
  | step hSub hCard hne hneRem _ _ ih => exact BiasedWeakWins.step hSub hCard hne hneRem ih

/-- Contrapositive of `Combinatorics.BiasedStrongWins.to_biasedWeakWins`. -/
theorem not_biasedStrongWins_of_not_biasedWeakWins {p q : ℕ} {B : Finset X}
    {ℱ : Set (Finset X)} {A C : Finset X} (h : ¬ BiasedWeakWins p q B ℱ A C) :
    ¬ BiasedStrongWins p q B ℱ A C := fun hS ↦ h hS.to_biasedWeakWins

/-- Enlarging the winning family preserves weak achievement wins. -/
theorem BiasedWeakWins.mono_family {p q : ℕ} {B : Finset X} {ℱ₁ ℱ₂ : Set (Finset X)}
    (hSub : ℱ₁ ⊆ ℱ₂) {A C : Finset X} (h : BiasedWeakWins p q B ℱ₁ A C) :
    BiasedWeakWins p q B ℱ₂ A C := by
  induction h with
  | done hW => exact BiasedWeakWins.done (hSub hW)
  | now hP hC hn hW => exact BiasedWeakWins.now hP hC hn (hSub hW)
  | step hP hC hn hR _ ih => exact BiasedWeakWins.step hP hC hn hR ih

/-- Enlarging `ℱ₁ ⊆ ℱ₂` preserves strong wins when no new opponent wins become reachable. -/
theorem BiasedStrongWins.mono_family {p q : ℕ} {B : Finset X} {ℱ₁ ℱ₂ : Set (Finset X)}
    (hSub : ℱ₁ ⊆ ℱ₂) {A C : Finset X}
    (hOpp : ∀ T : Finset X, T ⊆ B \ (A ∪ C) → C ∪ T ∈ ℱ₂ → C ∪ T ∈ ℱ₁)
    (h : BiasedStrongWins p q B ℱ₁ A C) : BiasedStrongWins p q B ℱ₂ A C := by
  induction h with
  | @now A C P hPSub hCard hne hWin => exact BiasedStrongWins.now hPSub hCard hne (hSub hWin)
  | @step A C P hPSub hCard hne hneRem hSafe _ ih =>
    have hRest : ∀ {Q : Finset X}, Q ⊆ B \ ((A ∪ P) ∪ C) → Q ⊆ B \ (A ∪ C) := fun hQ x hx ↦ by
      have ⟨h1, h2⟩ := Finset.mem_sdiff.mp (hQ hx)
      rw [Finset.mem_sdiff]; simp only [Finset.mem_union, not_or] at h2 ⊢; exact ⟨h1, h2.1.1, h2.2⟩
    refine BiasedStrongWins.step hPSub hCard hne hneRem
      (fun Q hQSub hQCard hMem ↦ hSafe Q hQSub hQCard (hOpp Q (hRest hQSub) hMem))
      (fun Q hQSub hQCard ↦ ih Q hQSub hQCard fun T hT hMem ↦ ?_)
    have hQT : Q ∪ T ⊆ B \ (A ∪ C) := Finset.union_subset (hRest hQSub) fun x hx ↦ by
      have ⟨h1, h2⟩ := Finset.mem_sdiff.mp (hT hx)
      rw [Finset.mem_sdiff]; simp only [Finset.mem_union, not_or] at h2 ⊢
      exact ⟨h1, h2.1.1, h2.2.1⟩
    rw [Finset.union_assoc] at hMem ⊢; exact hOpp (Q ∪ T) hQT hMem

/-- On the empty board, the mover cannot force a strong win. -/
@[simp] theorem not_biasedStrongWins_empty_board (p q : ℕ) (ℱ : Set (Finset X)) (A C : Finset X) :
    ¬ BiasedStrongWins p q (∅ : Finset X) ℱ A C := fun h ↦ by
  obtain ⟨x, hx⟩ := h.nonempty_sdiff; simp at hx

/-- On the empty board, Maker forces a weak win iff `A ∈ ℱ`. -/
@[simp] theorem biasedWeakWins_empty_board_iff (p q : ℕ) (ℱ : Set (Finset X)) (A C : Finset X) :
    BiasedWeakWins p q (∅ : Finset X) ℱ A C ↔ A ∈ ℱ :=
  ⟨fun h ↦ by cases h with
    | done hW => exact hW
    | now hS _ hn _ | step hS _ hn _ _ => obtain ⟨x, hx⟩ := hn.mono hS; simp at hx,
    BiasedWeakWins.done⟩

/-- With batch size `p = 0`, the mover cannot force a strong win. -/
@[simp] theorem not_biasedStrongWins_zero_left (q : ℕ) (B : Finset X) (ℱ : Set (Finset X))
    (A C : Finset X) : ¬ BiasedStrongWins 0 q B ℱ A C := fun h ↦ by
  cases h with | now _ hC hne _ | step _ hC hne _ _ _ =>
    rw [Nat.zero_min, Finset.card_eq_zero] at hC; exact hne.ne_empty hC

/-- With batch size `p = 0`, Maker forces a weak win iff `A ∈ ℱ`. -/
@[simp] theorem biasedWeakWins_zero_left_iff (q : ℕ) (B : Finset X) (ℱ : Set (Finset X))
    (A C : Finset X) : BiasedWeakWins 0 q B ℱ A C ↔ A ∈ ℱ :=
  ⟨fun h ↦ by cases h with
    | done hW => exact hW
    | now _ hC hne _ | step _ hC hne _ _ =>
      rw [Nat.zero_min, Finset.card_eq_zero] at hC; exact absurd hC hne.ne_empty,
    BiasedWeakWins.done⟩

/-- If no finite set belongs to `ℱ`, Maker cannot force a weak win. -/
theorem not_biasedWeakWins_of_forall_notMem {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    (hEmpty : ∀ S : Finset X, S ∉ ℱ) (A C : Finset X) : ¬ BiasedWeakWins p q B ℱ A C := by
  intro h; induction h with
  | done hW | now _ _ _ hW => exact hEmpty _ hW
  | @step A C P _ _ _ _ _ ih =>
    obtain ⟨Q, hS, hC⟩ :=
      Finset.exists_subset_card_eq (Nat.min_le_right q (B \ ((A ∪ P) ∪ C)).card)
    exact ih Q hS hC

end GamePredicates

/-! ### 2. Bridges with Unbiased Achievement and Maker–Breaker Games -/

section UnbiasedBridges

private lemma card_min_one_iff {X : Type*} {P S : Finset X} (hSub : P ⊆ S) (hne : P.Nonempty) :
    P.card = min 1 S.card ↔ ∃ x ∈ S, P = {x} := by
  rw [min_eq_left (Finset.card_pos.mpr (hne.mono hSub)), Finset.card_eq_one]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hSub (hx ▸ Finset.mem_singleton_self x), hx⟩, fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩

private lemma singleton_card_min_one {X : Type*} {S : Finset X} {x : X} (hx : x ∈ S) :
    ({x} : Finset X).card = min 1 S.card := by
  rw [min_eq_left (Finset.card_pos.mpr ⟨x, hx⟩), Finset.card_singleton]

private lemma exists_eq_singleton_of_card_min_one {X : Type*} {Q S : Finset X} (hne : S.Nonempty)
    (hSub : Q ⊆ S) (hCard : Q.card = min 1 S.card) : ∃ r ∈ S, Q = {r} := by
  have hQne : Q.Nonempty := by
    rw [← Finset.card_pos, hCard]; exact lt_min Nat.zero_lt_one (Finset.card_pos.mpr hne)
  exact (card_min_one_iff hSub hQne).mp hCard

variable {X : Type*} [DecidableEq X]

/-- Equivalence between `(1, 1)`-biased strong achievement and `Combinatorics.MoverWins`. -/
theorem biasedStrongWins_one_one_iff_moverWins {B : Finset X} {ℱ : Set (Finset X)}
    {A C : Finset X} : BiasedStrongWins 1 1 B ℱ A C ↔ MoverWins B ℱ A C := by
  constructor
  · intro h; induction h with
    | @now A C P hSub hCard hne hWin =>
      obtain ⟨m, hm, rfl⟩ := (card_min_one_iff hSub hne).mp hCard
      rw [Finset.union_singleton] at hWin; exact MoverWins.now m hm hWin
    | @step A C P hSub hCard hne hneRem hSafe _ ih =>
      obtain ⟨m, hm, rfl⟩ := (card_min_one_iff hSub hne).mp hCard
      rw [Finset.union_singleton] at hneRem hSafe ih
      refine MoverWins.step m hm hneRem ?_ ?_
      · intro r hr
        have hS := hSafe {r} (Finset.singleton_subset_iff.mpr hr) (singleton_card_min_one hr)
        rwa [Finset.union_singleton] at hS
      · intro r hr
        have hN := ih {r} (Finset.singleton_subset_iff.mpr hr) (singleton_card_min_one hr)
        rwa [Finset.union_singleton] at hN
  · intro h; induction h with
    | @now A C m hm hWin =>
      exact BiasedStrongWins.now (Finset.singleton_subset_iff.mpr hm) (singleton_card_min_one hm)
        (Finset.singleton_nonempty m) (by rwa [Finset.union_singleton])
    | @step A C m hm hne hSafe _ ih =>
      refine BiasedStrongWins.step (Finset.singleton_subset_iff.mpr hm) (singleton_card_min_one hm)
        (Finset.singleton_nonempty m) (by rwa [Finset.union_singleton]) ?_ ?_
      · intro Q hQSub hQCard
        obtain ⟨r, hr, rfl⟩ := exists_eq_singleton_of_card_min_one
          (by rwa [Finset.union_singleton]) hQSub hQCard
        simp only [Finset.union_singleton] at hr ⊢; exact hSafe r hr
      · intro Q hQSub hQCard
        obtain ⟨r, hr, rfl⟩ := exists_eq_singleton_of_card_min_one
          (by rwa [Finset.union_singleton]) hQSub hQCard
        simp only [Finset.union_singleton] at hr ⊢; exact ih r hr

private lemma biasedWeakWins_one_one_of_makerWins {B : Finset X} {ℱ : Set (Finset X)} :
    ∀ k : ℕ, ∀ A C : Finset X, MakerWins B ℱ k A C → BiasedWeakWins 1 1 B ℱ A C
  | 0, _, _, h => BiasedWeakWins.done (makerWins_zero_iff.mp h)
  | k + 1, A, C, h => by
    rcases makerWins_succ_iff.mp h with hDone | ⟨m, hm, hAfter⟩
    · exact BiasedWeakWins.done hDone
    · refine BiasedWeakWins.of_step (Finset.singleton_subset_iff.mpr hm)
        (singleton_card_min_one hm) (Finset.singleton_nonempty m) ?_
      rw [Finset.union_singleton]
      rcases makerWinsAfterBreaker_iff.mp hAfter with hDone | ⟨hneRem, hNext⟩
      · exact Or.inl hDone
      · refine Or.inr ⟨hneRem, fun Q hQSub hQCard ↦ ?_⟩
        obtain ⟨r, hr, rfl⟩ := exists_eq_singleton_of_card_min_one hneRem hQSub hQCard
        rw [Finset.union_singleton]
        exact biasedWeakWins_one_one_of_makerWins k (insert m A) (insert r C) (hNext r hr)

/-- Equivalence between `(1, 1)`-biased weak achievement and unbounded
`∃ k, Combinatorics.MakerWins B ℱ k A C`. -/
theorem biasedWeakWins_one_one_iff_exists_makerWins {B : Finset X} {ℱ : Set (Finset X)}
    {A C : Finset X} : BiasedWeakWins 1 1 B ℱ A C ↔ ∃ k : ℕ, MakerWins B ℱ k A C := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ biasedWeakWins_one_one_of_makerWins k A C hk⟩
  induction h with
  | done hWin => exact ⟨0, MakerWins.done hWin⟩
  | @now A C P hSub hCard hne hWin =>
    obtain ⟨m, hm, rfl⟩ := (card_min_one_iff hSub hne).mp hCard
    rw [Finset.union_singleton] at hWin
    exact ⟨1, MakerWins.step m hm (MakerWinsAfterBreaker.done hWin)⟩
  | @step A C P hSub hCard hne hneRem _ ih =>
    obtain ⟨m, hm, rfl⟩ := (card_min_one_iff hSub hne).mp hCard
    rw [Finset.union_singleton] at hneRem ih
    refine ⟨(B.card + 1) / 2 + 1, MakerWins.step m hm (MakerWinsAfterBreaker.step hneRem ?_)⟩
    intro r hr
    obtain ⟨k, hk⟩ := ih ({r} : Finset X) (Finset.singleton_subset_iff.mpr hr)
      (singleton_card_min_one hr)
    rw [Finset.union_singleton] at hk
    exact hk.le_ceil_half_sdiff.mono_k
      (Nat.div_le_div_right (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) 1))

end UnbiasedBridges

/-! ### 3. Bijection Equivariance and Strategy Invariants -/

section EquivarianceAndInvariants

private lemma map_sdiff_union {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (B A C : Finset X) :
    B.map e.toEmbedding \ (A.map e.toEmbedding ∪ C.map e.toEmbedding) =
      (B \ (A ∪ C)).map e.toEmbedding := by
  ext y; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨x, hxB, rfl⟩, hNot⟩
    exact ⟨x, ⟨hxB, fun hAC ↦ hNot (hAC.elim (fun h ↦ Or.inl ⟨x, h, rfl⟩)
      (fun h ↦ Or.inr ⟨x, h, rfl⟩))⟩, rfl⟩
  · rintro ⟨x, ⟨hxB, hxAC⟩, rfl⟩
    refine ⟨⟨x, hxB, rfl⟩, ?_⟩
    rintro (⟨x', hx', hEq⟩ | ⟨x', hx', hEq⟩)
    · exact hxAC (Or.inl (e.injective hEq ▸ hx'))
    · exact hxAC (Or.inr (e.injective hEq ▸ hx'))

private lemma map_reply_preimage {X Y : Type*} (e : X ≃ Y) {q : ℕ} {S : Finset X}
    {Q' : Finset Y} (hSub : Q' ⊆ S.map e.toEmbedding)
    (hCard : Q'.card = min q (S.map e.toEmbedding).card) :
    let Q := Q'.map e.symm.toEmbedding
    Q.map e.toEmbedding = Q' ∧ Q ⊆ S ∧ Q.card = min q S.card := by
  refine ⟨by ext y; simp, fun x hx ↦ ?_, by simpa [Finset.card_map] using hCard⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨z, hz, hEq⟩ := Finset.mem_map.mp (hSub hy)
  simpa [← hEq] using hz

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

private lemma biasedStrongWins_map_aux (e : X ≃ Y) {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ) :
    ∀ {A C : Finset X}, BiasedStrongWins p q B ℱ A C →
      BiasedStrongWins p q (B.map e.toEmbedding) ℱ'
        (A.map e.toEmbedding) (C.map e.toEmbedding) := by
  intro A C h; induction h with
  | @now A C P hSub hCard hne hWin =>
    refine BiasedStrongWins.now (by rw [map_sdiff_union]; exact Finset.map_subset_map.mpr hSub)
      (by rw [map_sdiff_union, Finset.card_map, Finset.card_map]; exact hCard)
      (hne.map (f := e.toEmbedding)) (by rw [← Finset.map_union, hℱ]; exact hWin)
  | @step A C P hSub hCard hne hneRem hSafe _ ih =>
    refine BiasedStrongWins.step (by rw [map_sdiff_union]; exact Finset.map_subset_map.mpr hSub)
      (by rw [map_sdiff_union, Finset.card_map, Finset.card_map]; exact hCard)
      (hne.map (f := e.toEmbedding))
      (by rw [← Finset.map_union, map_sdiff_union]; exact hneRem.map (f := e.toEmbedding)) ?_ ?_
    · intro Q' hQ'Sub hQ'Card
      rw [← Finset.map_union, map_sdiff_union] at hQ'Sub hQ'Card
      obtain ⟨hQQ', hQSub, hQCard⟩ := map_reply_preimage e hQ'Sub hQ'Card
      rw [← hQQ', ← Finset.map_union, hℱ]; exact hSafe _ hQSub hQCard
    · intro Q' hQ'Sub hQ'Card
      rw [← Finset.map_union, map_sdiff_union] at hQ'Sub hQ'Card
      obtain ⟨hQQ', hQSub, hQCard⟩ := map_reply_preimage e hQ'Sub hQ'Card
      rw [← hQQ', ← Finset.map_union, ← Finset.map_union]; exact ih _ hQSub hQCard

/-- Bijection equivariance of `Combinatorics.BiasedStrongWins`. -/
theorem biasedStrongWins_map_iff (e : X ≃ Y) {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ)
    (A C : Finset X) :
    BiasedStrongWins p q (B.map e.toEmbedding) ℱ' (A.map e.toEmbedding) (C.map e.toEmbedding) ↔
      BiasedStrongWins p q B ℱ A C := by
  refine ⟨fun h ↦ ?_, biasedStrongWins_map_aux e hℱ⟩
  have hℱ' : ∀ T : Finset Y, T.map e.symm.toEmbedding ∈ ℱ ↔ T ∈ ℱ' := fun T ↦ by
    have hMap : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by ext y; simp
    simpa [hMap] using (hℱ (T.map e.symm.toEmbedding)).symm
  simpa [Finset.map_map] using biasedStrongWins_map_aux e.symm hℱ' h

private lemma biasedWeakWins_map_aux (e : X ≃ Y) {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ) :
    ∀ {A C : Finset X}, BiasedWeakWins p q B ℱ A C →
      BiasedWeakWins p q (B.map e.toEmbedding) ℱ'
        (A.map e.toEmbedding) (C.map e.toEmbedding) := by
  intro A C h; induction h with
  | done hWin => exact BiasedWeakWins.done ((hℱ _).mpr hWin)
  | @now A C P hSub hCard hne hWin =>
    refine BiasedWeakWins.now (by rw [map_sdiff_union]; exact Finset.map_subset_map.mpr hSub)
      (by rw [map_sdiff_union, Finset.card_map, Finset.card_map]; exact hCard)
      (hne.map (f := e.toEmbedding)) (by rw [← Finset.map_union, hℱ]; exact hWin)
  | @step A C P hSub hCard hne hneRem _ ih =>
    refine BiasedWeakWins.step (by rw [map_sdiff_union]; exact Finset.map_subset_map.mpr hSub)
      (by rw [map_sdiff_union, Finset.card_map, Finset.card_map]; exact hCard)
      (hne.map (f := e.toEmbedding))
      (by rw [← Finset.map_union, map_sdiff_union]; exact hneRem.map (f := e.toEmbedding)) ?_
    intro Q' hQ'Sub hQ'Card
    rw [← Finset.map_union, map_sdiff_union] at hQ'Sub hQ'Card
    obtain ⟨hQQ', hQSub, hQCard⟩ := map_reply_preimage e hQ'Sub hQ'Card
    rw [← hQQ', ← Finset.map_union, ← Finset.map_union]; exact ih _ hQSub hQCard

/-- Bijection equivariance of `Combinatorics.BiasedWeakWins`. -/
theorem biasedWeakWins_map_iff (e : X ≃ Y) {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ)
    (A C : Finset X) :
    BiasedWeakWins p q (B.map e.toEmbedding) ℱ' (A.map e.toEmbedding) (C.map e.toEmbedding) ↔
      BiasedWeakWins p q B ℱ A C := by
  refine ⟨fun h ↦ ?_, biasedWeakWins_map_aux e hℱ⟩
  have hℱ' : ∀ T : Finset Y, T.map e.symm.toEmbedding ∈ ℱ ↔ T ∈ ℱ' := fun T ↦ by
    have hMap : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by ext y; simp
    simpa [hMap] using (hℱ (T.map e.symm.toEmbedding)).symm
  simpa [Finset.map_map] using biasedWeakWins_map_aux e.symm hℱ' h

/-- Strategy invariant criterion for `Combinatorics.BiasedStrongWins` from `(∅, ∅)`. -/
theorem biasedStrongWins_of_invariant {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    (Inv : Finset X → Finset X → Prop) (hInit : Inv ∅ ∅)
    (hStep : ∀ A C : Finset X, A ⊆ B → C ⊆ B → Disjoint A C → Inv A C →
      ∃ P ⊆ B \ (A ∪ C), P.card = min p (B \ (A ∪ C)).card ∧ P.Nonempty ∧
        (A ∪ P ∈ ℱ ∨ ((B \ ((A ∪ P) ∪ C)).Nonempty ∧
          ∀ Q : Finset X, Q ⊆ B \ ((A ∪ P) ∪ C) →
            Q.card = min q (B \ ((A ∪ P) ∪ C)).card → C ∪ Q ∉ ℱ ∧ Inv (A ∪ P) (C ∪ Q)))) :
    BiasedStrongWins p q B ℱ ∅ ∅ := by
  have hAux : ∀ k : ℕ, ∀ A C : Finset X, (B \ (A ∪ C)).card = k → A ⊆ B → C ⊆ B →
      Disjoint A C → Inv A C → BiasedStrongWins p q B ℱ A C := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro A C hk hAB hCB hDisj hInv
      obtain ⟨P, hPSub, hPCard, hPne, hWin | ⟨hneRem, hReply⟩⟩ := hStep A C hAB hCB hDisj hInv
      · exact BiasedStrongWins.now hPSub hPCard hPne hWin
      · refine BiasedStrongWins.step hPSub hPCard hPne hneRem
          (fun Q hQSub hQCard ↦ (hReply Q hQSub hQCard).1) fun Q hQSub hQCard ↦ ?_
        have hDisjPQ : Disjoint (A ∪ P) (C ∪ Q) := Finset.disjoint_left.mpr fun x hxAP hxCQ ↦ by
          rcases Finset.mem_union.mp hxCQ with hxC | hxQ
          · rcases Finset.mem_union.mp hxAP with hxA | hxP
            · exact Finset.disjoint_left.mp hDisj hxA hxC
            · exact (Finset.mem_sdiff.mp (hPSub hxP)).2 (Finset.mem_union_right _ hxC)
          · exact (Finset.mem_sdiff.mp (hQSub hxQ)).2 (Finset.mem_union_left _ hxAP)
        have hLt : (B \ ((A ∪ P) ∪ (C ∪ Q))).card < k := by
          rw [← hk]; refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hSub' ↦ ?_⟩
          · have ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
            rw [Finset.mem_sdiff]; simp only [Finset.mem_union, not_or] at h2 ⊢
            exact ⟨h1, h2.1.1, h2.2.1⟩
          · obtain ⟨x, hxP⟩ := hPne
            exact (Finset.mem_sdiff.mp (hSub' (hPSub hxP))).2
              (Finset.mem_union_left _ (Finset.mem_union_right _ hxP))
        exact ih _ hLt (A ∪ P) (C ∪ Q) rfl
          (Finset.union_subset hAB (hPSub.trans Finset.sdiff_subset))
          (Finset.union_subset hCB (hQSub.trans Finset.sdiff_subset))
          hDisjPQ (hReply Q hQSub hQCard).2
  exact hAux _ ∅ ∅ rfl (Finset.empty_subset _) (Finset.empty_subset _)
    (Finset.disjoint_empty_left _) hInit

/-- Breaker invariant criterion ruling out `Combinatorics.BiasedWeakWins` from `(∅, ∅)`. -/
theorem not_biasedWeakWins_of_invariant {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    (Inv : Finset X → Finset X → Prop) (hInit : Inv ∅ ∅)
    (hNotWin : ∀ A C : Finset X, Inv A C → A ∉ ℱ)
    (hStep : ∀ A C : Finset X, Inv A C →
      ∀ P ⊆ B \ (A ∪ C), P.card = min p (B \ (A ∪ C)).card → P.Nonempty →
        A ∪ P ∉ ℱ ∧ ((B \ ((A ∪ P) ∪ C)).Nonempty →
          ∃ Q ⊆ B \ ((A ∪ P) ∪ C),
            Q.card = min q (B \ ((A ∪ P) ∪ C)).card ∧ Inv (A ∪ P) (C ∪ Q))) :
    ¬ BiasedWeakWins p q B ℱ ∅ ∅ := by
  have hAux : ∀ {A C : Finset X}, BiasedWeakWins p q B ℱ A C → Inv A C → False := by
    intro A C h; induction h with
    | done hWin => exact fun hInv ↦ hNotWin _ _ hInv hWin
    | @now A C P hSub hCard hne hWin => exact fun hInv ↦ (hStep A C hInv P hSub hCard hne).1 hWin
    | @step A C P hSub hCard hne hneRem _ ih =>
      intro hInv
      obtain ⟨Q, hQSub, hQCard, hInv'⟩ := (hStep A C hInv P hSub hCard hne).2 hneRem
      exact ih Q hQSub hQCard hInv'
  exact fun h ↦ hAux h hInit

end EquivarianceAndInvariants

/-! ### 4. Graph Achievement Specialization on Complete Graphs -/

section GraphAchievement

private lemma sInf_image_natCast_eq_coe_iff {P : ℕ → Prop} {n : ℕ} :
    sInf ((Nat.cast : ℕ → ℕ∞) '' {N : ℕ | P N}) = (n : ℕ∞) ↔ P n ∧ ∀ m < n, ¬ P m := by
  refine ⟨fun heq ↦ ?_, fun ⟨hn, hmin⟩ ↦ le_antisymm (sInf_le ⟨n, hn, rfl⟩)
    (le_sInf fun _ ⟨m, hm, hEq⟩ ↦ hEq ▸ ENat.natCast_le_natCast.mpr
      (not_lt.mp fun hlt ↦ hmin m hlt hm))⟩
  have hne : ((Nat.cast : ℕ → ℕ∞) '' {N : ℕ | P N}).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro hEmp; rw [hEmp, sInf_empty] at heq; exact ENat.top_ne_natCast n heq
  obtain ⟨k, hk, hkeq⟩ := csInf_mem hne
  rw [heq] at hkeq; have hkn : k = n := ENat.natCast_inj.mp hkeq; subst k
  exact ⟨hk, fun m hm hmP ↦ hm.not_ge (ENat.natCast_le_natCast.mp (heq ▸ sInf_le ⟨m, hmP, rfl⟩))⟩

private lemma sInf_image_natCast_eq_top_iff {P : ℕ → Prop} :
    sInf ((Nat.cast : ℕ → ℕ∞) '' {N : ℕ | P N}) = ⊤ ↔ ∀ N : ℕ, ¬ P N := by
  rw [sInf_eq_top]
  exact ⟨fun h N hN ↦ ENat.natCast_ne_top N (h N ⟨N, hN, rfl⟩),
    fun h _ hMem ↦ by rcases hMem with ⟨N, hN, rfl⟩; exact absurd hN (h N)⟩

/-- Edge-set winning family on `K_N` (`Fin N`) for subgraphs containing a copy of `H`. -/
def graphAchievementFamily (N : ℕ) {W : Type*} (H : SimpleGraph W) :
    Set (Finset (Sym2 (Fin N))) :=
  {S : Finset (Sym2 (Fin N)) | Nonempty (H.Copy (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N)))))}

/-- Definitional expansion of `Combinatorics.graphAchievementFamily`. -/
lemma graphAchievementFamily_def (N : ℕ) {W : Type*} (H : SimpleGraph W) :
    graphAchievementFamily N H = {S : Finset (Sym2 (Fin N)) |
      Nonempty (H.Copy (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N)))))} := by rfl

/-- Membership characterization for `Combinatorics.graphAchievementFamily`. -/
@[simp] theorem mem_graphAchievementFamily_iff {N : ℕ} {W : Type*} {H : SimpleGraph W}
    {S : Finset (Sym2 (Fin N))} : S ∈ graphAchievementFamily N H ↔
      Nonempty (H.Copy (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin N))))) := by rfl

/-- `Combinatorics.graphAchievementFamily N H` is upward closed under edge-set inclusion. -/
theorem isUpperSet_graphAchievementFamily (N : ℕ) {W : Type*} (H : SimpleGraph W) :
    IsUpperSet (graphAchievementFamily N H) := fun _ _ hST hS ↦
  SimpleGraph.IsContained.mono_right hS (SimpleGraph.fromEdgeSet_mono hST)

/-- Isomorphic target graphs determine the same achievement winning family on `Fin N`. -/
theorem graphAchievementFamily_congr (N : ℕ) {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    graphAchievementFamily N H₁ = graphAchievementFamily N H₂ := by
  ext S; exact SimpleGraph.isContained_congr_left e

/-- First player forces a copy of `H` in the `(p, q)`-biased strong graph game on `K_N`. -/
def BiasedStrongGraphWins (p q N : ℕ) {W : Type*} (H : SimpleGraph W) : Prop :=
  BiasedStrongWins p q (⊤ : SimpleGraph (Fin N)).edgeFinset (graphAchievementFamily N H) ∅ ∅

/-- Maker forces a copy of `H` in the `(p, q)`-biased weak graph game on `K_N`. -/
def BiasedWeakGraphWins (p q N : ℕ) {W : Type*} (H : SimpleGraph W) : Prop :=
  BiasedWeakWins p q (⊤ : SimpleGraph (Fin N)).edgeFinset (graphAchievementFamily N H) ∅ ∅

/-- Definitional expansion of `Combinatorics.BiasedStrongGraphWins`. -/
lemma biasedStrongGraphWins_def (p q N : ℕ) {W : Type*} (H : SimpleGraph W) :
    BiasedStrongGraphWins p q N H = BiasedStrongWins p q (⊤ : SimpleGraph (Fin N)).edgeFinset
      (graphAchievementFamily N H) ∅ ∅ := by rfl

/-- Definitional expansion of `Combinatorics.BiasedWeakGraphWins`. -/
lemma biasedWeakGraphWins_def (p q N : ℕ) {W : Type*} (H : SimpleGraph W) :
    BiasedWeakGraphWins p q N H = BiasedWeakWins p q (⊤ : SimpleGraph (Fin N)).edgeFinset
      (graphAchievementFamily N H) ∅ ∅ := by rfl

/-- Winning the `(p, q)`-biased strong graph game on `K_N` implies winning the weak game. -/
theorem BiasedStrongGraphWins.to_biasedWeakGraphWins {p q N : ℕ} {W : Type*} {H : SimpleGraph W}
    (h : BiasedStrongGraphWins p q N H) : BiasedWeakGraphWins p q N H :=
  BiasedStrongWins.to_biasedWeakWins h

/-- The `(p, q)`-biased **achievement number** of `H` (`⊤` if no winning order `N` exists). -/
noncomputable def biasedAchievementNum (p q : ℕ) {W : Type*} (H : SimpleGraph W) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {N : ℕ | 0 < N ∧ BiasedStrongGraphWins p q N H})

/-- The `(p, q)`-biased **weak achievement number** of `H`. -/
noncomputable def biasedWeakAchievementNum (p q : ℕ) {W : Type*} (H : SimpleGraph W) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {N : ℕ | 0 < N ∧ BiasedWeakGraphWins p q N H})

/-- The unbiased **(strong) achievement number** `a(H)` of `H`. -/
noncomputable def achievementNum {W : Type*} (H : SimpleGraph W) : ℕ∞ := biasedAchievementNum 1 1 H

/-- The unbiased **weak achievement number** `a*(H)` of `H`. -/
noncomputable def weakAchievementNum {W : Type*} (H : SimpleGraph W) : ℕ∞ :=
  biasedWeakAchievementNum 1 1 H

/-- Definitional expansion of `Combinatorics.biasedAchievementNum`. -/
lemma biasedAchievementNum_def (p q : ℕ) {W : Type*} (H : SimpleGraph W) :
    biasedAchievementNum p q H =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {N : ℕ | 0 < N ∧ BiasedStrongGraphWins p q N H}) := by rfl

/-- Definitional expansion of `Combinatorics.biasedWeakAchievementNum`. -/
lemma biasedWeakAchievementNum_def (p q : ℕ) {W : Type*} (H : SimpleGraph W) :
    biasedWeakAchievementNum p q H =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {N : ℕ | 0 < N ∧ BiasedWeakGraphWins p q N H}) := by rfl

/-- Definitional expansion of `Combinatorics.achievementNum`. -/
lemma achievementNum_def {W : Type*} (H : SimpleGraph W) :
    achievementNum H = biasedAchievementNum 1 1 H := by rfl

/-- Definitional expansion of `Combinatorics.weakAchievementNum`. -/
lemma weakAchievementNum_def {W : Type*} (H : SimpleGraph W) :
    weakAchievementNum H = biasedWeakAchievementNum 1 1 H := by rfl

/-- Lower-bound characterization for `Combinatorics.biasedAchievementNum`. -/
theorem le_biasedAchievementNum_iff {p q : ℕ} {W : Type*} {H : SimpleGraph W} {a : ℕ∞} :
    a ≤ biasedAchievementNum p q H ↔ ∀ N : ℕ, 0 < N → BiasedStrongGraphWins p q N H → a ≤ N := by
  rw [biasedAchievementNum_def, le_sInf_iff]
  simp only [Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  exact ⟨fun h N hN hW ↦ h (N : ℕ∞) N hN hW rfl, fun h _ N hN hW hEq ↦ hEq ▸ h N hN hW⟩

/-- Lower-bound characterization for `Combinatorics.biasedWeakAchievementNum`. -/
theorem le_biasedWeakAchievementNum_iff {p q : ℕ} {W : Type*} {H : SimpleGraph W} {a : ℕ∞} :
    a ≤ biasedWeakAchievementNum p q H ↔
      ∀ N : ℕ, 0 < N → BiasedWeakGraphWins p q N H → a ≤ N := by
  rw [biasedWeakAchievementNum_def, le_sInf_iff]
  simp only [Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  exact ⟨fun h N hN hW ↦ h (N : ℕ∞) N hN hW rfl, fun h _ N hN hW hEq ↦ hEq ▸ h N hN hW⟩

/-- A strong win on `K_N` (`0 < N`) bounds `biasedAchievementNum p q H ≤ N`. -/
theorem biasedAchievementNum_le_of_wins {p q N : ℕ} {W : Type*} {H : SimpleGraph W}
    (hN : 0 < N) (h : BiasedStrongGraphWins p q N H) : biasedAchievementNum p q H ≤ N :=
  sInf_le ⟨N, ⟨hN, h⟩, rfl⟩

/-- A weak win on `K_N` (`0 < N`) bounds `biasedWeakAchievementNum p q H ≤ N`. -/
theorem biasedWeakAchievementNum_le_of_wins {p q N : ℕ} {W : Type*} {H : SimpleGraph W}
    (hN : 0 < N) (h : BiasedWeakGraphWins p q N H) : biasedWeakAchievementNum p q H ≤ N :=
  sInf_le ⟨N, ⟨hN, h⟩, rfl⟩

/-- Exact characterization of `biasedAchievementNum p q H = n` for `n : ℕ`. -/
theorem biasedAchievementNum_eq_coe_iff {p q n : ℕ} {W : Type*} {H : SimpleGraph W} :
    biasedAchievementNum p q H = n ↔
      0 < n ∧ BiasedStrongGraphWins p q n H ∧
        ∀ m < n, 0 < m → ¬ BiasedStrongGraphWins p q m H := by
  rw [biasedAchievementNum_def, sInf_image_natCast_eq_coe_iff]; tauto

/-- Exact characterization of `biasedWeakAchievementNum p q H = n` for `n : ℕ`. -/
theorem biasedWeakAchievementNum_eq_coe_iff {p q n : ℕ} {W : Type*} {H : SimpleGraph W} :
    biasedWeakAchievementNum p q H = n ↔
      0 < n ∧ BiasedWeakGraphWins p q n H ∧
        ∀ m < n, 0 < m → ¬ BiasedWeakGraphWins p q m H := by
  rw [biasedWeakAchievementNum_def, sInf_image_natCast_eq_coe_iff]; tauto

/-- Exact characterization of `biasedAchievementNum p q H = ⊤`. -/
theorem biasedAchievementNum_eq_top_iff {p q : ℕ} {W : Type*} {H : SimpleGraph W} :
    biasedAchievementNum p q H = ⊤ ↔ ∀ N : ℕ, 0 < N → ¬ BiasedStrongGraphWins p q N H := by
  rw [biasedAchievementNum_def, sInf_image_natCast_eq_top_iff]; simp only [not_and]

/-- Exact characterization of `biasedWeakAchievementNum p q H = ⊤`. -/
theorem biasedWeakAchievementNum_eq_top_iff {p q : ℕ} {W : Type*} {H : SimpleGraph W} :
    biasedWeakAchievementNum p q H = ⊤ ↔ ∀ N : ℕ, 0 < N → ¬ BiasedWeakGraphWins p q N H := by
  rw [biasedWeakAchievementNum_def, sInf_image_natCast_eq_top_iff]; simp only [not_and]

/-- The `(p, q)`-biased weak achievement number is at most the strong achievement number. -/
theorem biasedWeakAchievementNum_le_biasedAchievementNum (p q : ℕ) {W : Type*}
    (H : SimpleGraph W) : biasedWeakAchievementNum p q H ≤ biasedAchievementNum p q H :=
  le_biasedAchievementNum_iff.mpr fun _ hN hW ↦
    biasedWeakAchievementNum_le_of_wins hN hW.to_biasedWeakGraphWins

/-- The unbiased weak achievement number is at most the strong achievement number. -/
theorem weakAchievementNum_le_achievementNum {W : Type*} (H : SimpleGraph W) :
    weakAchievementNum H ≤ achievementNum H :=
  biasedWeakAchievementNum_le_biasedAchievementNum 1 1 H

/-- Isomorphic target graphs yield equivalent strong graph achievement games on `K_N`. -/
theorem biasedStrongGraphWins_congr {p q N : ℕ} {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    BiasedStrongGraphWins p q N H₁ ↔ BiasedStrongGraphWins p q N H₂ := by
  rw [biasedStrongGraphWins_def, biasedStrongGraphWins_def, graphAchievementFamily_congr N e]

/-- Isomorphic target graphs yield equivalent weak graph achievement games on `K_N`. -/
theorem biasedWeakGraphWins_congr {p q N : ℕ} {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    BiasedWeakGraphWins p q N H₁ ↔ BiasedWeakGraphWins p q N H₂ := by
  rw [biasedWeakGraphWins_def, biasedWeakGraphWins_def, graphAchievementFamily_congr N e]

/-- Isomorphic target graphs have equal `(p, q)`-biased achievement numbers. -/
theorem biasedAchievementNum_congr (p q : ℕ) {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    biasedAchievementNum p q H₁ = biasedAchievementNum p q H₂ := by
  simp only [biasedAchievementNum_def, biasedStrongGraphWins_congr e]

/-- Isomorphic target graphs have equal `(p, q)`-biased weak achievement numbers. -/
theorem biasedWeakAchievementNum_congr (p q : ℕ) {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    biasedWeakAchievementNum p q H₁ = biasedWeakAchievementNum p q H₂ := by
  simp only [biasedWeakAchievementNum_def, biasedWeakGraphWins_congr e]

/-- Isomorphic target graphs have equal achievement numbers. -/
theorem achievementNum_congr {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : achievementNum H₁ = achievementNum H₂ := biasedAchievementNum_congr 1 1 e

/-- Isomorphic target graphs have equal weak achievement numbers. -/
theorem weakAchievementNum_congr {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : weakAchievementNum H₁ = weakAchievementNum H₂ :=
  biasedWeakAchievementNum_congr 1 1 e

/-- Maker cannot win the weak graph game for `H` on `K_N` when `N < Fintype.card W`. -/
theorem not_biasedWeakGraphWins_of_lt_card {p q N : ℕ} {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hN : N < Fintype.card W) : ¬ BiasedWeakGraphWins p q N H := by
  rw [biasedWeakGraphWins_def]
  refine not_biasedWeakWins_of_forall_notMem
    (B := (⊤ : SimpleGraph (Fin N)).edgeFinset) (fun S hS ↦ ?_) ∅ ∅
  obtain ⟨c⟩ := mem_graphAchievementFamily_iff.mp hS
  have hLe := Fintype.card_le_of_injective c c.injective; simp only [Fintype.card_fin] at hLe; omega

/-- Every graph with at least one edge cannot be weakly achieved on `K_1`. -/
theorem not_biasedWeakGraphWins_one_of_ne_bot {p q : ℕ} {W : Type*} {H : SimpleGraph W}
    (hH : H ≠ ⊥) : ¬ BiasedWeakGraphWins p q 1 H := by
  rw [biasedWeakGraphWins_def]
  refine not_biasedWeakWins_of_forall_notMem
    (B := (⊤ : SimpleGraph (Fin 1)).edgeFinset) (fun S hS ↦ ?_) ∅ ∅
  rw [mem_graphAchievementFamily_iff, show SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 1))) = ⊥
    from Subsingleton.elim _ _] at hS
  exact SimpleGraph.free_bot hH hS

/-- The vertex count of a finite graph `H` bounds `biasedWeakAchievementNum p q H` from below. -/
theorem card_le_biasedWeakAchievementNum (p q : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W) :
    (Fintype.card W : ℕ∞) ≤ biasedWeakAchievementNum p q H :=
  le_biasedWeakAchievementNum_iff.mpr fun _ _ hW ↦
    ENat.natCast_le_natCast.mpr (not_lt.mp fun hlt ↦ not_biasedWeakGraphWins_of_lt_card H hlt hW)

/-- The vertex count of a finite graph `H` bounds `biasedAchievementNum p q H` from below. -/
theorem card_le_biasedAchievementNum (p q : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W) :
    (Fintype.card W : ℕ∞) ≤ biasedAchievementNum p q H :=
  (card_le_biasedWeakAchievementNum p q H).trans
    (biasedWeakAchievementNum_le_biasedAchievementNum p q H)

/-- Any graph with at least one edge satisfies `2 ≤ biasedWeakAchievementNum p q H`. -/
theorem two_le_biasedWeakAchievementNum_of_ne_bot (p q : ℕ) {W : Type*} {H : SimpleGraph W}
    (hH : H ≠ ⊥) : (2 : ℕ∞) ≤ biasedWeakAchievementNum p q H := by
  refine le_biasedWeakAchievementNum_iff.mpr fun N hN hW ↦ ?_
  rcases Nat.lt_or_ge N 2 with hLt | hGe
  · obtain rfl : N = 1 := by omega
    exact absurd hW (not_biasedWeakGraphWins_one_of_ne_bot hH)
  · exact Nat.cast_le.mpr hGe

/-- Any graph with at least one edge satisfies `2 ≤ biasedAchievementNum p q H`. -/
theorem two_le_biasedAchievementNum_of_ne_bot (p q : ℕ) {W : Type*} {H : SimpleGraph W}
    (hH : H ≠ ⊥) : (2 : ℕ∞) ≤ biasedAchievementNum p q H :=
  (two_le_biasedWeakAchievementNum_of_ne_bot p q hH).trans
    (biasedWeakAchievementNum_le_biasedAchievementNum p q H)

/-- Any nonempty graph without isolated vertices satisfies `2 ≤ biasedWeakAchievementNum p q H`. -/
theorem two_le_biasedWeakAchievementNum_of_hasNoIsolatedVertices (p q : ℕ) {W : Type*}
    [Nonempty W] {H : SimpleGraph W} (hH : H.HasNoIsolatedVertices) :
    (2 : ℕ∞) ≤ biasedWeakAchievementNum p q H := by
  obtain ⟨v⟩ := ‹Nonempty W›; obtain ⟨w, hvw⟩ := hH v
  exact two_le_biasedWeakAchievementNum_of_ne_bot p q
    (SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨v, w, hvw⟩)

/-- Any nonempty graph without isolated vertices satisfies `2 ≤ biasedAchievementNum p q H`. -/
theorem two_le_biasedAchievementNum_of_hasNoIsolatedVertices (p q : ℕ) {W : Type*}
    [Nonempty W] {H : SimpleGraph W} (hH : H.HasNoIsolatedVertices) :
    (2 : ℕ∞) ≤ biasedAchievementNum p q H :=
  (two_le_biasedWeakAchievementNum_of_hasNoIsolatedVertices p q hH).trans
    (biasedWeakAchievementNum_le_biasedAchievementNum p q H)

end GraphAchievement

/-! ### 5. Non-Vacuity, Sharpness, and Small-Graph Witnesses -/

section Witnesses

/-- On `K_2`, the first player wins the unbiased strong achievement game for `K_2` in one move. -/
theorem biasedStrongGraphWins_two_top_fin_two :
    BiasedStrongGraphWins 1 1 2 (⊤ : SimpleGraph (Fin 2)) := by
  let e₀ : Sym2 (Fin 2) := s((0 : Fin 2), 1)
  have he₀ : e₀ ∈ (⊤ : SimpleGraph (Fin 2)).edgeFinset \ (∅ ∪ ∅) := by simp [e₀]
  refine BiasedStrongWins.now (Finset.singleton_subset_iff.mpr he₀)
    (by rw [Finset.card_singleton, min_eq_left (Finset.card_pos.mpr ⟨e₀, he₀⟩)])
    (Finset.singleton_nonempty e₀) ?_
  rw [Finset.empty_union, mem_graphAchievementFamily_iff]
  refine ⟨⟨⟨id, fun {u v} huv ↦ ?_⟩, Function.injective_id⟩⟩
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨by fin_cases u <;> fin_cases v <;> simp [e₀, Sym2.eq_swap] at huv ⊢, huv⟩

/-- The strong achievement number of `K_2` is `2`. -/
theorem achievementNum_top_fin_two : achievementNum (⊤ : SimpleGraph (Fin 2)) = 2 := by
  refine le_antisymm
    (biasedAchievementNum_le_of_wins (by decide) biasedStrongGraphWins_two_top_fin_two) ?_
  have h := card_le_biasedAchievementNum 1 1 (⊤ : SimpleGraph (Fin 2))
  rw [Fintype.card_fin] at h; exact h

/-- The weak achievement number of `K_2` is `2`. -/
theorem weakAchievementNum_top_fin_two : weakAchievementNum (⊤ : SimpleGraph (Fin 2)) = 2 := by
  refine le_antisymm ((weakAchievementNum_le_achievementNum _).trans achievementNum_top_fin_two.le)
    ?_
  have h := card_le_biasedWeakAchievementNum 1 1 (⊤ : SimpleGraph (Fin 2))
  rw [Fintype.card_fin] at h; exact h

private lemma pathGraph_three_not_mem_singleton (r : Sym2 (Fin 3)) :
    {r} ∉ graphAchievementFamily 3 (SimpleGraph.pathGraph 3) := by
  rw [mem_graphAchievementFamily_iff]; rintro ⟨c⟩
  have h01 : (SimpleGraph.fromEdgeSet (({r} : Finset (Sym2 (Fin 3))) :
      Set (Sym2 (Fin 3)))).Adj (c 0) (c 1) := c.toHom.map_rel (by simp [SimpleGraph.pathGraph_adj])
  have h12 : (SimpleGraph.fromEdgeSet (({r} : Finset (Sym2 (Fin 3))) :
      Set (Sym2 (Fin 3)))).Adj (c 1) (c 2) := c.toHom.map_rel (by simp [SimpleGraph.pathGraph_adj])
  rw [SimpleGraph.fromEdgeSet_adj] at h01 h12
  rcases Sym2.eq_iff.mp ((Finset.mem_singleton.mp h01.1).trans
    (Finset.mem_singleton.mp h12.1).symm) with ⟨h, _⟩ | ⟨h, _⟩ <;>
    exact absurd (c.injective h) (by decide)

/-- On `K_3`, the first player forces a strong achievement win for `P_3`. -/
theorem biasedStrongGraphWins_three_pathGraph_three :
    BiasedStrongGraphWins 1 1 3 (SimpleGraph.pathGraph 3) := by
  let B : Finset (Sym2 (Fin 3)) := (⊤ : SimpleGraph (Fin 3)).edgeFinset
  let e01 : Sym2 (Fin 3) := s((0 : Fin 3), 1)
  let e02 : Sym2 (Fin 3) := s((0 : Fin 3), 2)
  let e12 : Sym2 (Fin 3) := s((1 : Fin 3), 2)
  have he01 : e01 ∈ B \ (∅ ∪ ∅) := by simp [B, e01]
  have he02 : e02 ∈ B \ (({e01} : Finset _) ∪ ∅) := by simp [B, e01, e02]
  refine BiasedStrongWins.step (Finset.singleton_subset_iff.mpr he01)
    (by rw [Finset.card_singleton, min_eq_left (Finset.card_pos.mpr ⟨e01, he01⟩)])
    (Finset.singleton_nonempty e01) ⟨e02, he02⟩ ?_ ?_
  · intro Q hQSub hQCard
    obtain ⟨r, _, rfl⟩ := exists_eq_singleton_of_card_min_one ⟨e02, he02⟩ hQSub hQCard
    rw [Finset.empty_union]; exact pathGraph_three_not_mem_singleton r
  · intro Q hQSub hQCard
    obtain ⟨r, hrMem, rfl⟩ := exists_eq_singleton_of_card_min_one ⟨e02, he02⟩ hQSub hQCard
    simp only [Finset.empty_union, Finset.union_empty] at hrMem ⊢
    have hrCases : r = e02 ∨ r = e12 := by
      have hrB := (Finset.mem_sdiff.mp hrMem).1
      have hrNe : r ≠ e01 := by simpa using (Finset.mem_sdiff.mp hrMem).2
      rw [SimpleGraph.mem_edgeFinset] at hrB
      induction r using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hrB
      fin_cases a <;> fin_cases b <;> simp [e01, e02, e12, Sym2.eq_swap] at hrB hrNe ⊢
    rcases hrCases with rfl | rfl
    · have he12' : e12 ∈ B \ ({e01} ∪ {e02}) := by simp [B, e01, e02, e12]
      refine BiasedStrongWins.now (Finset.singleton_subset_iff.mpr he12')
        (by rw [Finset.card_singleton, min_eq_left (Finset.card_pos.mpr ⟨e12, he12'⟩)])
        (Finset.singleton_nonempty e12) ?_
      rw [mem_graphAchievementFamily_iff]
      refine ⟨⟨⟨id, fun {u v} h ↦ ?_⟩, Function.injective_id⟩⟩
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨by fin_cases u <;> fin_cases v <;>
        simp [SimpleGraph.pathGraph_adj, e01, e12, Sym2.eq_swap] at h ⊢, h.ne⟩
    · have he02' : e02 ∈ B \ ({e01} ∪ {e12}) := by simp [B, e01, e02, e12]
      refine BiasedStrongWins.now (Finset.singleton_subset_iff.mpr he02')
        (by rw [Finset.card_singleton, min_eq_left (Finset.card_pos.mpr ⟨e02, he02'⟩)])
        (Finset.singleton_nonempty e02) ?_
      rw [mem_graphAchievementFamily_iff]
      refine ⟨⟨⟨Equiv.swap (0 : Fin 3) 1, fun {u v} h ↦ ?_⟩, (Equiv.swap (0 : Fin 3) 1).injective⟩⟩
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨by fin_cases u <;> fin_cases v <;>
          first | (simp [SimpleGraph.pathGraph_adj] at h; done) | (dsimp [e01, e02]; decide),
        (Equiv.swap (0 : Fin 3) 1).injective.ne h.ne⟩

/-- The strong achievement number of `P_3` is `3`. -/
theorem achievementNum_pathGraph_three : achievementNum (SimpleGraph.pathGraph 3) = 3 := by
  refine le_antisymm
    (biasedAchievementNum_le_of_wins (by decide) biasedStrongGraphWins_three_pathGraph_three) ?_
  have h := card_le_biasedAchievementNum 1 1 (SimpleGraph.pathGraph 3)
  rw [Fintype.card_fin] at h; exact h

/-- The weak achievement number of `P_3` is `3`. -/
theorem weakAchievementNum_pathGraph_three : weakAchievementNum (SimpleGraph.pathGraph 3) = 3 := by
  refine le_antisymm
    ((weakAchievementNum_le_achievementNum _).trans achievementNum_pathGraph_three.le) ?_
  have h := card_le_biasedWeakAchievementNum 1 1 (SimpleGraph.pathGraph 3)
  rw [Fintype.card_fin] at h; exact h

/-- Negative biased separation witness: Maker loses the `(1, 2)`-weak game for `P_3` on `K_3`. -/
theorem not_biasedWeakGraphWins_one_two_three_pathGraph_three :
    ¬ BiasedWeakGraphWins 1 2 3 (SimpleGraph.pathGraph 3) := by
  let B : Finset (Sym2 (Fin 3)) := (⊤ : SimpleGraph (Fin 3)).edgeFinset
  have hBCard : B.card = 3 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  have hNotWin : ∀ A : Finset (Sym2 (Fin 3)),
      A.card ≤ 1 → A ∉ graphAchievementFamily 3 (SimpleGraph.pathGraph 3) := fun A hA hMem ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, mem_graphAchievementFamily_iff, Finset.coe_empty,
        SimpleGraph.fromEdgeSet_empty] at hMem
      exact SimpleGraph.free_bot
        (SimpleGraph.ne_bot_iff_exists_adj.mpr ⟨0, 1, by simp [SimpleGraph.pathGraph_adj]⟩) hMem
    · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp h1; exact pathGraph_three_not_mem_singleton r hMem
  rw [biasedWeakGraphWins_def]
  refine not_biasedWeakWins_of_invariant
    (fun A C ↦ A.card ≤ 1 ∧ (A = ∅ ∧ C = ∅ ∨ B \ (A ∪ C) = ∅))
    ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩ (fun A _ ⟨hA, _⟩ ↦ hNotWin A hA) ?_
  intro A C ⟨_, hState⟩ P hPSub hPCard hPne
  rcases hState with ⟨rfl, rfl⟩ | hEmp
  · have hP1 : P.card = 1 := by rw [hPCard, Finset.empty_union, Finset.sdiff_empty, hBCard]; rfl
    have hAPCard : (∅ ∪ P).card ≤ 1 := by simp [hP1]
    refine ⟨hNotWin _ hAPCard, fun _ ↦ ⟨B \ ((∅ ∪ P) ∪ ∅), Finset.Subset.rfl, ?_, hAPCard,
      Or.inr (by ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.empty_union,
        Finset.union_empty, Finset.notMem_empty, iff_false, not_and, not_or]; tauto)⟩⟩
    have hSub : (B \ P).card = 2 := by
      rw [Finset.card_sdiff_of_subset (by simpa [B] using hPSub), hBCard, hP1]
    rw [min_eq_right (show (B \ ((∅ ∪ P) ∪ ∅)).card ≤ 2 by simpa using hSub.le)]
  · exfalso; rw [hEmp] at hPSub; obtain ⟨x, hx⟩ := hPne.mono hPSub; simp at hx

/-- Sharpness witness for `Combinatorics.BiasedStrongWins.mono_family`: enlarging `ℱ₁ ⊆ ℱ₂` can
destroy a `(1, 2)`-biased strong win from `(∅, ∅)` without opponent safety. -/
theorem exists_biasedStrongWins_not_mono_family :
    ∃ (ℱ₁ ℱ₂ : Set (Finset (Fin 4))), IsUpperSet ℱ₁ ∧ IsUpperSet ℱ₂ ∧ ℱ₁ ⊆ ℱ₂ ∧
      BiasedStrongWins 1 2 (Finset.univ : Finset (Fin 4)) ℱ₁ ∅ ∅ ∧
      ¬ BiasedStrongWins 1 2 (Finset.univ : Finset (Fin 4)) ℱ₂ ∅ ∅ := by
  let ℱ₁ : Set (Finset (Fin 4)) := {S | (0 : Fin 4) ∈ S ∧ 2 ≤ S.card}
  let ℱ₂ : Set (Finset (Fin 4)) := {S | 2 ≤ S.card}
  refine ⟨ℱ₁, ℱ₂, fun _ _ hS ⟨h0, hc⟩ ↦ ⟨hS h0, hc.trans (Finset.card_le_card hS)⟩,
    fun _ _ hS hc ↦ hc.trans (Finset.card_le_card hS), fun _ h ↦ h.2, ?_, ?_⟩
  · refine BiasedStrongWins.step (P := {0}) (by simp) (by decide) (by simp) ⟨1, by decide⟩
      (fun Q hQSub _ hMem ↦ (Finset.mem_sdiff.mp (hQSub (by simpa [ℱ₁] using hMem.1))).2
        (by simp)) ?_
    intro Q hQSub hQCard
    have hRem3 : (Finset.univ \ ((∅ ∪ ({0} : Finset (Fin 4))) ∪ ∅)).card = 3 := by decide
    have hQ2 : Q.card = 2 := by rw [hQCard, hRem3]; rfl
    have hDisj : Disjoint ({0} : Finset (Fin 4)) Q := Finset.disjoint_left.mpr fun x hx0 hxQ ↦
      (Finset.mem_sdiff.mp (hQSub (Finset.mem_singleton.mp hx0 ▸ hxQ))).2 (by simp)
    have hCard1 : (Finset.univ \ ((∅ ∪ ({0} : Finset (Fin 4))) ∪ (∅ ∪ Q))).card = 1 := by
      rw [Finset.empty_union, Finset.empty_union,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hDisj, Finset.card_singleton, hQ2]
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hCard1
    have hrMem : r ∈ Finset.univ \ ((∅ ∪ ({0} : Finset (Fin 4))) ∪ (∅ ∪ Q)) :=
      hr ▸ Finset.mem_singleton_self r
    have hr0 : r ≠ 0 := fun hEq ↦ (Finset.mem_sdiff.mp hrMem).2 (by simp [hEq])
    refine BiasedStrongWins.now (P := {r}) (Finset.singleton_subset_iff.mpr hrMem)
      (by rw [Finset.empty_union, Finset.card_singleton,
        show (Finset.univ \ ({0} ∪ (∅ ∪ Q))).card = 1 from by simpa using hCard1]; rfl)
      (Finset.singleton_nonempty r) ⟨by simp, ?_⟩
    rw [Finset.empty_union, Finset.union_comm, ← Finset.insert_eq,
      Finset.card_insert_of_notMem (by simp [hr0])]; decide
  · intro hW
    have h4 : (Finset.univ \ (∅ ∪ ∅) : Finset (Fin 4)).card = 4 := by decide
    rcases biasedStrongWins_iff.mp hW with ⟨P, _, hPCard, _, hWin | ⟨_, hSafe, _⟩⟩
    · have hP1 : P.card = 1 := by rw [hPCard, h4]; rfl
      rw [Finset.empty_union] at hWin; have h2 : 2 ≤ P.card := hWin; omega
    · have hP1 : P.card = 1 := by rw [hPCard, h4]; rfl
      have hRem3 : (Finset.univ \ ((∅ ∪ P) ∪ ∅) : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Finset.empty_union, Finset.union_empty, hP1]
      obtain ⟨Q, hQSub, hQCard⟩ :=
        Finset.exists_subset_card_eq (Nat.min_le_right 2 (Finset.univ \ ((∅ ∪ P) ∪ ∅)).card)
      exact hSafe Q hQSub hQCard
        (by change 2 ≤ (∅ ∪ Q).card; rw [Finset.empty_union, hQCard, hRem3]; decide)

end Witnesses

/-! ### 6. Harary's Tree Achievement Conjecture and Equal-Achievement Graphs -/

section HararyConjectures

private def starGraphIsoOfEquiv {V W : Type*} (e : V ≃ W) (r : V) :
    SimpleGraph.starGraph r ≃g SimpleGraph.starGraph (e r) where
  toEquiv := e
  map_rel_iff' := by simp [SimpleGraph.starGraph_adj]

private def starGraphFinIsoZero {n : ℕ} (hn : 0 < n) (r : Fin n) :
    SimpleGraph.starGraph r ≃g SimpleGraph.starGraph (⟨0, hn⟩ : Fin n) :=
  Equiv.swap_apply_left r ⟨0, hn⟩ ▸ starGraphIsoOfEquiv (Equiv.swap r ⟨0, hn⟩) r

/-- **Harary's Tree Achievement Conjecture (lower bound)**: `P_n` minimizes `a(T)` over `n`-trees.
-/
def HararyTreeMinConjecture : Prop := ∀ (n : ℕ), 2 ≤ n → ∀ (T : SimpleGraph (Fin n)), T.IsTree →
  achievementNum (SimpleGraph.pathGraph n) ≤ achievementNum T

/-- **Harary's Tree Achievement Conjecture (upper bound)**: `K_{1, n-1}` maximizes `a(T)` over
`n`-trees. -/
def HararyTreeMaxConjecture : Prop := ∀ (n : ℕ) (hn : 2 ≤ n) (T : SimpleGraph (Fin n)), T.IsTree →
  achievementNum T ≤
    achievementNum (SimpleGraph.starGraph (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ : Fin n))

/-- **Harary's Tree Achievement Conjecture**: `a(P_n) ≤ a(T) ≤ a(K_{1, n-1})` for `n ≥ 2`. -/
def HararyTreeConjecture : Prop := HararyTreeMinConjecture ∧ HararyTreeMaxConjecture

/-- Definitional expansion of `Combinatorics.HararyTreeMinConjecture`. -/
lemma hararyTreeMinConjecture_def : HararyTreeMinConjecture =
    (∀ (n : ℕ), 2 ≤ n → ∀ (T : SimpleGraph (Fin n)), T.IsTree →
      achievementNum (SimpleGraph.pathGraph n) ≤ achievementNum T) := by rfl

/-- Logical equivalence characterizing `Combinatorics.HararyTreeMinConjecture`. -/
theorem hararyTreeMinConjecture_iff : HararyTreeMinConjecture ↔
    ∀ (n : ℕ), 2 ≤ n → ∀ (T : SimpleGraph (Fin n)), T.IsTree →
      achievementNum (SimpleGraph.pathGraph n) ≤ achievementNum T := by
  rw [hararyTreeMinConjecture_def]

/-- Definitional expansion of `Combinatorics.HararyTreeMaxConjecture`. -/
lemma hararyTreeMaxConjecture_def : HararyTreeMaxConjecture =
    (∀ (n : ℕ) (hn : 2 ≤ n) (T : SimpleGraph (Fin n)), T.IsTree → achievementNum T ≤
      achievementNum (SimpleGraph.starGraph (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ : Fin n)))
    := by rfl

/-- Logical equivalence characterizing `Combinatorics.HararyTreeMaxConjecture`. -/
theorem hararyTreeMaxConjecture_iff : HararyTreeMaxConjecture ↔
    ∀ (n : ℕ) (hn : 2 ≤ n) (T : SimpleGraph (Fin n)), T.IsTree → achievementNum T ≤
      achievementNum (SimpleGraph.starGraph (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ : Fin n)) :=
  by rw [hararyTreeMaxConjecture_def]

/-- Definitional expansion of `Combinatorics.HararyTreeConjecture`. -/
lemma hararyTreeConjecture_def :
    HararyTreeConjecture = (HararyTreeMinConjecture ∧ HararyTreeMaxConjecture) := by rfl

/-- Logical equivalence characterizing `Combinatorics.HararyTreeConjecture`. -/
theorem hararyTreeConjecture_iff :
    HararyTreeConjecture ↔ HararyTreeMinConjecture ∧ HararyTreeMaxConjecture := by
  rw [hararyTreeConjecture_def]

/-- Universe-polymorphic equivalence for `Combinatorics.HararyTreeMinConjecture`. -/
theorem hararyTreeMinConjecture_iff_forall_type.{u} : HararyTreeMinConjecture ↔
    ∀ {V : Type u} [Fintype V], 2 ≤ Fintype.card V → ∀ (T : SimpleGraph V), T.IsTree →
      achievementNum (SimpleGraph.pathGraph (Fintype.card V)) ≤ achievementNum T := by
  constructor
  · intro h V _ hCard T hT
    have hIso := T.overFinIso (rfl : Fintype.card V = Fintype.card V)
    rw [achievementNum_congr hIso]
    exact h (Fintype.card V) hCard (T.overFin rfl) (hIso.isTree_iff.mp hT)
  · intro h n hn T hT
    let T' : SimpleGraph (ULift.{u} (Fin n)) := T.comap Equiv.ulift
    have hIso : T' ≃g T := SimpleGraph.Iso.comap Equiv.ulift T
    have hCard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    have hRes := @h (ULift.{u} (Fin n)) _ (by simpa [hCard] using hn) T' (hIso.isTree_iff.mpr hT)
    rw [hCard, achievementNum_congr hIso] at hRes; exact hRes

/-- `Combinatorics.HararyTreeMaxConjecture` is independent of the choice of star center vertex. -/
theorem hararyTreeMaxConjecture_iff_forall_center : HararyTreeMaxConjecture ↔
    ∀ (n : ℕ), 2 ≤ n → ∀ (T : SimpleGraph (Fin n)) (r : Fin n), T.IsTree →
      achievementNum T ≤ achievementNum (SimpleGraph.starGraph r) := by
  refine ⟨fun h n hn T r hT ↦ ?_, fun h n hn T hT ↦ h n hn T ⟨0, by omega⟩ hT⟩
  rw [achievementNum_congr (starGraphFinIsoZero (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) r)]
  exact h n hn T hT

/-- Universe-polymorphic equivalence for `Combinatorics.HararyTreeMaxConjecture`. -/
theorem hararyTreeMaxConjecture_iff_forall_type.{u} : HararyTreeMaxConjecture ↔
    ∀ {V : Type u} [Fintype V], 2 ≤ Fintype.card V → ∀ (T : SimpleGraph V) (r : V),
      T.IsTree → achievementNum T ≤ achievementNum (SimpleGraph.starGraph r) := by
  rw [hararyTreeMaxConjecture_iff_forall_center]; constructor
  · intro h V _ hCard T r hT
    let e := Fintype.equivFinOfCardEq (rfl : Fintype.card V = Fintype.card V)
    have hIsoT := T.overFinIso (rfl : Fintype.card V = Fintype.card V)
    rw [achievementNum_congr hIsoT, achievementNum_congr (starGraphIsoOfEquiv e r)]
    exact h (Fintype.card V) hCard (T.overFin rfl) (e r) (hIsoT.isTree_iff.mp hT)
  · intro h n hn T r hT
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let T' : SimpleGraph (ULift.{u} (Fin n)) := T.comap e
    have hIsoT : T' ≃g T := SimpleGraph.Iso.comap e T
    have hCard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    have hRes := @h (ULift.{u} (Fin n)) _ (by simpa [hCard] using hn) T' (ULift.up r)
      (hIsoT.isTree_iff.mpr hT)
    rw [achievementNum_congr hIsoT, achievementNum_congr (starGraphIsoOfEquiv e (ULift.up r))]
      at hRes
    exact hRes

private lemma tree_fin_two_eq_top (T : SimpleGraph (Fin 2)) (hT : T.IsTree) : T = ⊤ := by
  classical
  have h1 : T.edgeFinset.card = 1 := by simpa using hT.card_edgeFinset
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
  have heMem : e ∈ T.edgeFinset := he ▸ Finset.mem_singleton_self e
  rw [SimpleGraph.mem_edgeFinset] at heMem
  have hAdj01 : T.Adj 0 1 := by
    induction e using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at heMem
    fin_cases a <;> fin_cases b
    · exact absurd heMem (T.loopless.irrefl 0)
    · exact heMem
    · exact heMem.symm
    · exact absurd heMem (T.loopless.irrefl 1)
  ext u v; fin_cases u <;> fin_cases v <;> simp [hAdj01, hAdj01.symm]

/-- Base case `n = 2` of `Combinatorics.HararyTreeMinConjecture`. -/
theorem hararyTreeMinConjecture_at_two (T : SimpleGraph (Fin 2)) (hT : T.IsTree) :
    achievementNum (SimpleGraph.pathGraph 2) ≤ achievementNum T := by
  rw [SimpleGraph.pathGraph_two_eq_top, tree_fin_two_eq_top T hT]

/-- Base case `n = 2` of `Combinatorics.HararyTreeMaxConjecture`. -/
theorem hararyTreeMaxConjecture_at_two (T : SimpleGraph (Fin 2)) (hT : T.IsTree) :
    achievementNum T ≤ achievementNum (SimpleGraph.starGraph (0 : Fin 2)) := by
  rw [tree_fin_two_eq_top T hT, show SimpleGraph.starGraph (0 : Fin 2) = ⊤ by
    ext u v; fin_cases u <;> fin_cases v <;> simp]

private lemma tree_fin_three_iso_pathGraph_three (T : SimpleGraph (Fin 3)) (hT : T.IsTree) :
    Nonempty (T ≃g SimpleGraph.pathGraph 3) := by
  classical
  have h2 : T.edgeFinset.card = 2 := by simpa using hT.card_edgeFinset
  have hSum : ∑ v : Fin 3, T.degree v = 4 := by
    simpa [h2] using T.sum_degrees_eq_twice_card_edges
  have hEx2 : ∃ c : Fin 3, T.degree c = 2 := by
    by_contra hNo; push Not at hNo
    have hLe : ∀ v : Fin 3, T.degree v ≤ 1 := fun v ↦ by
      have h := T.degree_lt_card_verts v; simp only [Fintype.card_fin] at h
      exact Nat.lt_succ_iff.mp (lt_of_le_of_ne (by omega) (hNo v))
    have hS : ∑ v : Fin 3, T.degree v ≤ 3 :=
      (Finset.sum_le_sum fun v _ ↦ hLe v).trans_eq (by simp)
    omega
  obtain ⟨c, hc⟩ := hEx2
  have hUniv : T.IsUniversal c := fun v hvc ↦ by
    have hSub : T.neighborFinset c ⊆ ({c}ᶜ : Finset (Fin 3)) := fun w hw ↦
      Finset.mem_compl.mpr fun hEq ↦
        T.loopless.irrefl c ((Finset.mem_singleton.mp hEq) ▸ (T.mem_neighborFinset c w).mp hw)
    have hEqFin := Finset.eq_of_subset_of_card_le hSub (by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton,
        T.card_neighborFinset_eq_degree, hc])
    exact (T.mem_neighborFinset c v).mp
      (hEqFin ▸ Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hvc.symm))
  have hEqStar : T = SimpleGraph.starGraph c :=
    SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three hUniv hT.isAcyclic.cliqueFree_three
  have hPathStar : SimpleGraph.pathGraph 3 = SimpleGraph.starGraph (1 : Fin 3) := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj, SimpleGraph.starGraph_adj]
  subst hEqStar; rw [hPathStar]
  exact ⟨Equiv.swap_apply_left c 1 ▸ starGraphIsoOfEquiv (Equiv.swap c 1) c⟩

/-- Base case `n = 3` of `Combinatorics.HararyTreeMinConjecture`. -/
theorem hararyTreeMinConjecture_at_three (T : SimpleGraph (Fin 3)) (hT : T.IsTree) :
    achievementNum (SimpleGraph.pathGraph 3) ≤ achievementNum T := by
  obtain ⟨e⟩ := tree_fin_three_iso_pathGraph_three T hT; rw [achievementNum_congr e]

/-- Base case `n = 3` of `Combinatorics.HararyTreeMaxConjecture`. -/
theorem hararyTreeMaxConjecture_at_three (T : SimpleGraph (Fin 3)) (hT : T.IsTree) :
    achievementNum T ≤ achievementNum (SimpleGraph.starGraph (0 : Fin 3)) := by
  obtain ⟨e⟩ := tree_fin_three_iso_pathGraph_three T hT
  have hPathStar : SimpleGraph.pathGraph 3 = SimpleGraph.starGraph (1 : Fin 3) := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj, SimpleGraph.starGraph_adj]
  rw [achievementNum_congr (e.trans (hPathStar ▸ Equiv.swap_apply_left (1 : Fin 3) 0 ▸
    starGraphIsoOfEquiv (Equiv.swap (1 : Fin 3) 0) 1))]

/-- Harary's equal-achievement property: `weakAchievementNum H = achievementNum H`. -/
def IsHararyEqualAchievementGraph {W : Type*} (H : SimpleGraph W) : Prop :=
  weakAchievementNum H = achievementNum H

/-- Definitional expansion of `Combinatorics.IsHararyEqualAchievementGraph`. -/
lemma isHararyEqualAchievementGraph_def {W : Type*} (H : SimpleGraph W) :
    IsHararyEqualAchievementGraph H = (weakAchievementNum H = achievementNum H) := by rfl

/-- Logical characterization of `Combinatorics.IsHararyEqualAchievementGraph`. -/
@[simp] theorem isHararyEqualAchievementGraph_iff {W : Type*} (H : SimpleGraph W) :
    IsHararyEqualAchievementGraph H ↔ achievementNum H ≤ weakAchievementNum H := by
  rw [isHararyEqualAchievementGraph_def]
  exact ⟨fun h ↦ h.symm.le, fun h ↦ le_antisymm (weakAchievementNum_le_achievementNum H) h⟩

/-- Invariance of `Combinatorics.IsHararyEqualAchievementGraph` under graph isomorphism. -/
theorem IsHararyEqualAchievementGraph.congr {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    IsHararyEqualAchievementGraph H₁ ↔ IsHararyEqualAchievementGraph H₂ := by
  simp only [isHararyEqualAchievementGraph_def, weakAchievementNum_congr e,
    achievementNum_congr e]

/-- `K_2` is a Harary equal-achievement graph (`a*(K_2) = a(K_2) = 2`). -/
theorem isHararyEqualAchievementGraph_top_fin_two :
    IsHararyEqualAchievementGraph (⊤ : SimpleGraph (Fin 2)) := by
  rw [isHararyEqualAchievementGraph_def, weakAchievementNum_top_fin_two, achievementNum_top_fin_two]

/-- `P_3` is a Harary equal-achievement graph (`a*(P_3) = a(P_3) = 3`). -/
theorem isHararyEqualAchievementGraph_pathGraph_three :
    IsHararyEqualAchievementGraph (SimpleGraph.pathGraph 3) := by
  rw [isHararyEqualAchievementGraph_def, weakAchievementNum_pathGraph_three,
    achievementNum_pathGraph_three]

end HararyConjectures

end Combinatorics
