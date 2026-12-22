module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.UpperLower.Basic

/-!
# Maker–Breaker Positional Games

General theory of unbiased Maker–Breaker positional games played on a finite board `B ⊆ X` with
winning family $\mathcal{F} \subseteq \mathcal{P}(X)$. Two players (Maker and Breaker) alternate
claiming single unclaimed elements of `B \ (D ∪ S)`, where `D` is Maker's claimed set and `S` is
Breaker's claimed set. Maker wins in at most `k` moves as soon as `D ∈ ℱ`; otherwise Breaker wins
if the board is exhausted without Maker reaching $\mathcal{F}$.

## Main declarations

- **Game predicates & fast-winning invariants**:
  `Combinatorics.MakerWins`, `Combinatorics.MakerWinsAfterBreaker`,
  `Combinatorics.makerWins_zero_iff`, `Combinatorics.makerWins_succ_iff`,
  `Combinatorics.makerWins_iff`, `Combinatorics.makerWinsAfterBreaker_iff`,
  `Combinatorics.makerWinsAfterBreaker_zero_iff`, `Combinatorics.MakerWins.mono_k`,
  `Combinatorics.MakerWinsAfterBreaker.mono_k`, `Combinatorics.MakerWins.mono_family`,
  `Combinatorics.MakerWinsAfterBreaker.mono_family`, `Combinatorics.makerWinMoves`,
  `Combinatorics.makerSecondWinMoves`, `Combinatorics.makerWinMoves_le_iff`,
  `Combinatorics.makerSecondWinMoves_le_iff`, `Combinatorics.makerWinMoves_eq_coe_iff`,
  `Combinatorics.makerSecondWinMoves_eq_coe_iff`, `Combinatorics.makerWinMoves_eq_top_iff`,
  `Combinatorics.makerSecondWinMoves_eq_top_iff`, `Combinatorics.makerWinMoves_lt_top_iff`,
  `Combinatorics.makerSecondWinMoves_lt_top_iff`, `Combinatorics.coe_le_makerWinMoves_iff`,
  `Combinatorics.coe_le_makerSecondWinMoves_iff`, `Combinatorics.decidableMakerWins`,
  `Combinatorics.decidableMakerWinsAfterBreaker`.
- **Board-size upper bounds**:
  `Combinatorics.MakerWins.le_ceil_half_sdiff`,
  `Combinatorics.MakerWinsAfterBreaker.le_half_sdiff`,
  `Combinatorics.makerWinMoves_le_ceil_half_of_lt_top`,
  `Combinatorics.makerSecondWinMoves_le_half_of_lt_top`.
- **Continuation principle & No-Skip Lemma**:
  `Combinatorics.MakerWins.mono_state`, `Combinatorics.MakerWinsAfterBreaker.mono_state`,
  `Combinatorics.MakerWinsAfterBreaker.to_makerWins`,
  `Combinatorics.makerWinMoves_le_makerSecondWinMoves`.
- **Pairing strategies & Breaker lower-bound criteria**:
  `Combinatorics.makerWinsAfterBreaker_of_pairing`, `Combinatorics.makerWins_of_pairing`,
  `Combinatorics.makerWinsAfterBreaker_of_pairing_pairs`,
  `Combinatorics.makerWins_of_pairing_pairs`, `Combinatorics.MakerWins.exists_subset_sdiff`,
  `Combinatorics.MakerWinsAfterBreaker.exists_subset_sdiff`,
  `Combinatorics.not_makerWins_of_forall_card_gt`,
  `Combinatorics.not_makerWinsAfterBreaker_of_forall_card_gt`,
  `Combinatorics.not_makerWins_of_blocker_pair`,
  `Combinatorics.not_makerWinsAfterBreaker_of_blocker_pair`.
- **Bijection equivariance, board composition & witnesses**:
  `Combinatorics.makerWins_map_iff`, `Combinatorics.makerWinsAfterBreaker_map_iff`,
  `Combinatorics.makerWinMoves_map_eq`, `Combinatorics.makerSecondWinMoves_map_eq`,
  `Combinatorics.MakerWinsAfterBreaker.disjoint_union`,
  `Combinatorics.makerSecondWinMoves_union_le`,
  `Combinatorics.exists_makerWinMoves_fin_two`,
  `Combinatorics.exists_makerWinMoves_top_fin_two`.

## References

* Athira Divakaran, Tijo James, Sandi Klavžar, Latha S Nair, *Maker-Breaker total domination
  number*, arXiv:2507.17341 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

/-! ### 1. Game Positions and Fast-Winning Predicates -/

section GamePredicates

variable {X : Type*} [DecidableEq X]

mutual
/-- Maker (holding `D` against Breaker's `S` on board `B`) can force a winning set in `ℱ` in at
most `k` additional Maker moves when it is **Maker's turn**. -/
inductive MakerWins (B : Finset X) (ℱ : Set (Finset X)) : ℕ → Finset X → Finset X → Prop where
  | done {k : ℕ} {D S : Finset X} (h : D ∈ ℱ) : MakerWins B ℱ k D S
  | step {k : ℕ} {D S : Finset X} (v : X) (hv : v ∈ B \ (D ∪ S))
      (hNext : MakerWinsAfterBreaker B ℱ k (insert v D) S) :
      MakerWins B ℱ (k + 1) D S

/-- Maker (holding `D` against Breaker's `S` on board `B`) can force a winning set in `ℱ` in at
most `k` additional Maker moves when it is **Breaker's turn**. -/
inductive MakerWinsAfterBreaker (B : Finset X) (ℱ : Set (Finset X)) :
    ℕ → Finset X → Finset X → Prop where
  | done {k : ℕ} {D S : Finset X} (h : D ∈ ℱ) : MakerWinsAfterBreaker B ℱ k D S
  | step {k : ℕ} {D S : Finset X} (hne : (B \ (D ∪ S)).Nonempty)
      (hNext : ∀ s ∈ B \ (D ∪ S), MakerWins B ℱ k D (insert s S)) :
      MakerWinsAfterBreaker B ℱ k D S
end

@[simp]
lemma makerWins_zero_iff {B : Finset X} {ℱ : Set (Finset X)} {D S : Finset X} :
    MakerWins B ℱ 0 D S ↔ D ∈ ℱ := by
  constructor
  · intro h; cases h with
    | done hd => exact hd
  · exact MakerWins.done

lemma makerWins_succ_iff {B : Finset X} {ℱ : Set (Finset X)} {k : ℕ} {D S : Finset X} :
    MakerWins B ℱ (k + 1) D S ↔
      D ∈ ℱ ∨ ∃ v ∈ B \ (D ∪ S), MakerWinsAfterBreaker B ℱ k (insert v D) S := by
  constructor
  · intro h; cases h with
    | done hd => exact Or.inl hd
    | step v hv hNext => exact Or.inr ⟨v, hv, hNext⟩
  · rintro (hd | ⟨v, hv, hNext⟩)
    · exact MakerWins.done hd
    · exact MakerWins.step v hv hNext

lemma makerWins_iff {B : Finset X} {ℱ : Set (Finset X)} {k : ℕ} {D S : Finset X} :
    MakerWins B ℱ k D S ↔
      D ∈ ℱ ∨ ∃ m, k = m + 1 ∧ ∃ v ∈ B \ (D ∪ S), MakerWinsAfterBreaker B ℱ m (insert v D) S := by
  cases k with
  | zero => simp
  | succ m =>
    rw [makerWins_succ_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨m, rfl, h⟩
    · rintro (h | ⟨m', hm', h⟩)
      · exact Or.inl h
      · obtain rfl := Nat.succ.inj hm'; exact Or.inr h

lemma makerWinsAfterBreaker_iff {B : Finset X} {ℱ : Set (Finset X)} {k : ℕ} {D S : Finset X} :
    MakerWinsAfterBreaker B ℱ k D S ↔
      D ∈ ℱ ∨ ((B \ (D ∪ S)).Nonempty ∧ ∀ s ∈ B \ (D ∪ S), MakerWins B ℱ k D (insert s S)) := by
  constructor
  · intro h; cases h with
    | done hd => exact Or.inl hd
    | step hne hNext => exact Or.inr ⟨hne, hNext⟩
  · rintro (hd | ⟨hne, hNext⟩)
    · exact MakerWinsAfterBreaker.done hd
    · exact MakerWinsAfterBreaker.step hne hNext

@[simp]
lemma makerWinsAfterBreaker_zero_iff {B : Finset X} {ℱ : Set (Finset X)} {D S : Finset X} :
    MakerWinsAfterBreaker B ℱ 0 D S ↔ D ∈ ℱ := by
  rw [makerWinsAfterBreaker_iff]
  refine ⟨fun h ↦ h.elim id fun ⟨⟨_, _⟩, hNext⟩ ↦ ?_, Or.inl⟩
  simpa using hNext _ ‹_›

lemma makerWins_of_mem {B : Finset X} {ℱ : Set (Finset X)} {k : ℕ} {D S : Finset X}
    (h : D ∈ ℱ) : MakerWins B ℱ k D S :=
  MakerWins.done h

lemma makerWinsAfterBreaker_of_mem {B : Finset X} {ℱ : Set (Finset X)} {k : ℕ} {D S : Finset X}
    (h : D ∈ ℱ) : MakerWinsAfterBreaker B ℱ k D S :=
  MakerWinsAfterBreaker.done h

private lemma makerWins_mono_succ_aux {B : Finset X} {ℱ : Set (Finset X)} :
    ∀ k : ℕ,
      (∀ {D S : Finset X}, MakerWins B ℱ k D S → MakerWins B ℱ (k + 1) D S) ∧
      (∀ {D S : Finset X},
        MakerWinsAfterBreaker B ℱ k D S → MakerWinsAfterBreaker B ℱ (k + 1) D S) := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun h ↦ MakerWins.done (makerWins_zero_iff.mp h),
      fun h ↦ MakerWinsAfterBreaker.done (makerWinsAfterBreaker_zero_iff.mp h)⟩
  | succ k ih =>
    have hM : ∀ {D S : Finset X},
        MakerWins B ℱ (k + 1) D S → MakerWins B ℱ (k + 2) D S := by
      intro D S hW
      rcases makerWins_succ_iff.mp hW with hD | ⟨v, hv, hNext⟩
      · exact MakerWins.done hD
      · exact MakerWins.step v hv (ih.2 hNext)
    have hB : ∀ {D S : Finset X},
        MakerWinsAfterBreaker B ℱ (k + 1) D S → MakerWinsAfterBreaker B ℱ (k + 2) D S := by
      intro D S hW
      rcases makerWinsAfterBreaker_iff.mp hW with hD | ⟨hne, hNext⟩
      · exact MakerWinsAfterBreaker.done hD
      · exact MakerWinsAfterBreaker.step hne fun s hs ↦ hM (hNext s hs)
    exact ⟨hM, hB⟩

lemma MakerWins.mono_k {B : Finset X} {ℱ : Set (Finset X)} {k m : ℕ} {D S : Finset X}
    (hkm : k ≤ m) (h : MakerWins B ℱ k D S) : MakerWins B ℱ m D S := by
  induction hkm with
  | refl => exact h
  | @step m _ ih => exact (makerWins_mono_succ_aux m).1 ih

lemma MakerWinsAfterBreaker.mono_k {B : Finset X} {ℱ : Set (Finset X)} {k m : ℕ} {D S : Finset X}
    (hkm : k ≤ m) (h : MakerWinsAfterBreaker B ℱ k D S) : MakerWinsAfterBreaker B ℱ m D S := by
  induction hkm with
  | refl => exact h
  | @step m _ ih => exact (makerWins_mono_succ_aux m).2 ih

private lemma makerWins_mono_family_aux {B : Finset X} {ℱ₁ ℱ₂ : Set (Finset X)} (hSub : ℱ₁ ⊆ ℱ₂) :
    ∀ k : ℕ,
      (∀ {D S : Finset X}, MakerWins B ℱ₁ k D S → MakerWins B ℱ₂ k D S) ∧
      (∀ {D S : Finset X},
        MakerWinsAfterBreaker B ℱ₁ k D S → MakerWinsAfterBreaker B ℱ₂ k D S) := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun h ↦ MakerWins.done (hSub (makerWins_zero_iff.mp h)),
      fun h ↦ MakerWinsAfterBreaker.done (hSub (makerWinsAfterBreaker_zero_iff.mp h))⟩
  | succ k ih =>
    have hM : ∀ {D S : Finset X}, MakerWins B ℱ₁ (k + 1) D S → MakerWins B ℱ₂ (k + 1) D S := by
      intro D S h
      rcases makerWins_succ_iff.mp h with hD | ⟨v, hv, hNext⟩
      · exact MakerWins.done (hSub hD)
      · exact MakerWins.step v hv (ih.2 hNext)
    have hB : ∀ {D S : Finset X},
        MakerWinsAfterBreaker B ℱ₁ (k + 1) D S → MakerWinsAfterBreaker B ℱ₂ (k + 1) D S := by
      intro D S h
      rcases makerWinsAfterBreaker_iff.mp h with hD | ⟨hne, hNext⟩
      · exact MakerWinsAfterBreaker.done (hSub hD)
      · exact MakerWinsAfterBreaker.step hne fun s hs ↦ hM (hNext s hs)
    exact ⟨hM, hB⟩

lemma MakerWins.mono_family {B : Finset X} {ℱ₁ ℱ₂ : Set (Finset X)} (hSub : ℱ₁ ⊆ ℱ₂)
    {k : ℕ} {D S : Finset X} (h : MakerWins B ℱ₁ k D S) : MakerWins B ℱ₂ k D S :=
  (makerWins_mono_family_aux hSub k).1 h

lemma MakerWinsAfterBreaker.mono_family {B : Finset X} {ℱ₁ ℱ₂ : Set (Finset X)} (hSub : ℱ₁ ⊆ ℱ₂)
    {k : ℕ} {D S : Finset X} (h : MakerWinsAfterBreaker B ℱ₁ k D S) :
    MakerWinsAfterBreaker B ℱ₂ k D S :=
  (makerWins_mono_family_aux hSub k).2 h

/-- On an empty board, Maker wins iff `D ∈ ℱ`. -/
@[simp]
lemma makerWins_empty_board_iff (ℱ : Set (Finset X)) (k : ℕ) (D S : Finset X) :
    MakerWins (∅ : Finset X) ℱ k D S ↔ D ∈ ℱ := by
  constructor
  · intro h
    cases h with
    | done hd => exact hd
    | step v hv _ => simp at hv
  · exact MakerWins.done

/-- On an empty board, Maker wins after Breaker's turn iff `D ∈ ℱ`. -/
@[simp]
lemma makerWinsAfterBreaker_empty_board_iff (ℱ : Set (Finset X)) (k : ℕ) (D S : Finset X) :
    MakerWinsAfterBreaker (∅ : Finset X) ℱ k D S ↔ D ∈ ℱ := by
  constructor
  · intro h
    cases h with
    | done hd => exact hd
    | step hne _ => simp at hne
  · exact MakerWinsAfterBreaker.done

end GamePredicates

/-! ### 2. Maker-First and Breaker-First Winning Move Numbers -/

section GameNumbers

variable {X : Type*}

private lemma sInf_image_natCast_le_iff {P : ℕ → Prop} (hP : ∀ ⦃a b⦄, a ≤ b → P a → P b) (n : ℕ) :
    sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | P k}) ≤ n ↔ P n := by
  refine ⟨fun hle ↦ ?_, fun hn ↦ sInf_le ⟨n, hn, rfl⟩⟩
  have hne : ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | P k}).Nonempty :=
    Set.ne_empty_iff_nonempty.mp fun h ↦ (ENat.natCast_lt_top n).not_ge (by simp [h] at hle)
  obtain ⟨k, hk, hkeq⟩ := csInf_mem hne
  exact hP (ENat.natCast_le_natCast.mp (hkeq ▸ hle)) hk

private lemma sInf_image_natCast_eq_natCast_iff {P : ℕ → Prop}
    (hP : ∀ ⦃a b⦄, a ≤ b → P a → P b) (n : ℕ) :
    sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | P k}) = n ↔ P n ∧ ∀ m < n, ¬ P m := by
  have hle := sInf_image_natCast_le_iff hP
  constructor
  · intro heq
    exact ⟨(hle n).mp heq.le, fun m hm hmP ↦
      hm.not_ge (ENat.natCast_le_natCast.mp (heq ▸ (hle m).mpr hmP))⟩
  · rintro ⟨hn, hmin⟩
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
      (((hle n).mpr hn).trans_lt (ENat.natCast_lt_top n)).ne
    rw [← hm]
    exact congrArg Nat.cast (le_antisymm (ENat.natCast_le_natCast.mp (hm ▸ (hle n).mpr hn))
      (not_lt.mp fun hlt ↦ hmin m hlt ((hle m).mp hm.symm.le)))

private lemma sInf_image_natCast_eq_top_iff {P : ℕ → Prop} :
    sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | P k}) = ⊤ ↔ ∀ k : ℕ, ¬ P k := by
  rw [sInf_eq_top]
  constructor
  · intro h k hkP
    exact (ENat.natCast_ne_top k) (h k ⟨k, hkP, rfl⟩)
  · rintro h _ ⟨k, hkP, rfl⟩
    exact absurd hkP (h k)

private lemma natCast_le_sInf_image_natCast_iff {P : ℕ → Prop}
    (hP : ∀ ⦃a b⦄, a ≤ b → P a → P b) (n : ℕ) :
    (n : ℕ∞) ≤ sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | P k}) ↔ ∀ m < n, ¬ P m := by
  have hle := sInf_image_natCast_le_iff hP
  constructor
  · intro h m hm hmP
    have hmle : (m : ℕ∞) < n := ENat.natCast_lt_natCast.mpr hm
    exact hmle.not_ge (h.trans ((hle m).mpr hmP))
  · intro hmin
    by_cases htop : sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | P k}) = ⊤
    · simp [htop]
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hm, ENat.natCast_le_natCast]
      exact not_lt.mp fun hlt ↦ hmin m hlt ((hle m).mp hm.symm.le)

/-- The **Maker-start winning move number** on board `B` with winning family `ℱ`: the minimum
number of moves Maker needs to reach `ℱ` when Maker moves first (and `⊤` if Breaker has a winning
strategy). -/
noncomputable def makerWinMoves [DecidableEq X] (B : Finset X) (ℱ : Set (Finset X)) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | MakerWins B ℱ k ∅ ∅})

/-- The **Breaker-start winning move number** on board `B` with winning family `ℱ`: the minimum
number of moves Maker needs to reach `ℱ` when Breaker moves first (and `⊤` if Breaker has a
winning strategy). -/
noncomputable def makerSecondWinMoves [DecidableEq X] (B : Finset X) (ℱ : Set (Finset X)) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | MakerWinsAfterBreaker B ℱ k ∅ ∅})

lemma makerWinMoves_def [DecidableEq X] (B : Finset X) (ℱ : Set (Finset X)) :
    makerWinMoves B ℱ = sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | MakerWins B ℱ k ∅ ∅}) := rfl

lemma makerSecondWinMoves_def [DecidableEq X] (B : Finset X) (ℱ : Set (Finset X)) :
    makerSecondWinMoves B ℱ =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | MakerWinsAfterBreaker B ℱ k ∅ ∅}) := rfl

lemma makerWinMoves_le_iff [DecidableEq X] {B : Finset X} {ℱ : Set (Finset X)} {n : ℕ} :
    makerWinMoves B ℱ ≤ n ↔ MakerWins B ℱ n ∅ ∅ :=
  sInf_image_natCast_le_iff (fun _ _ h ↦ MakerWins.mono_k h) n

lemma makerSecondWinMoves_le_iff [DecidableEq X] {B : Finset X} {ℱ : Set (Finset X)} {n : ℕ} :
    makerSecondWinMoves B ℱ ≤ n ↔ MakerWinsAfterBreaker B ℱ n ∅ ∅ :=
  sInf_image_natCast_le_iff (fun _ _ h ↦ MakerWinsAfterBreaker.mono_k h) n

lemma makerWinMoves_eq_coe_iff [DecidableEq X] {B : Finset X} {ℱ : Set (Finset X)} {n : ℕ} :
    makerWinMoves B ℱ = n ↔ MakerWins B ℱ n ∅ ∅ ∧ ∀ m < n, ¬ MakerWins B ℱ m ∅ ∅ :=
  sInf_image_natCast_eq_natCast_iff (fun _ _ h ↦ MakerWins.mono_k h) n

lemma makerSecondWinMoves_eq_coe_iff [DecidableEq X] {B : Finset X} {ℱ : Set (Finset X)} {n : ℕ} :
    makerSecondWinMoves B ℱ = n ↔
      MakerWinsAfterBreaker B ℱ n ∅ ∅ ∧ ∀ m < n, ¬ MakerWinsAfterBreaker B ℱ m ∅ ∅ :=
  sInf_image_natCast_eq_natCast_iff (fun _ _ h ↦ MakerWinsAfterBreaker.mono_k h) n

lemma makerWinMoves_eq_top_iff [DecidableEq X] {B : Finset X} {ℱ : Set (Finset X)} :
    makerWinMoves B ℱ = ⊤ ↔ ∀ k : ℕ, ¬ MakerWins B ℱ k ∅ ∅ :=
  sInf_image_natCast_eq_top_iff

lemma makerSecondWinMoves_eq_top_iff [DecidableEq X] {B : Finset X} {ℱ : Set (Finset X)} :
    makerSecondWinMoves B ℱ = ⊤ ↔ ∀ k : ℕ, ¬ MakerWinsAfterBreaker B ℱ k ∅ ∅ :=
  sInf_image_natCast_eq_top_iff

lemma makerWinMoves_lt_top_iff [DecidableEq X] {B : Finset X} {ℱ : Set (Finset X)} :
    makerWinMoves B ℱ < ⊤ ↔ ∃ k : ℕ, MakerWins B ℱ k ∅ ∅ := by
  rw [lt_top_iff_ne_top, ne_eq, makerWinMoves_eq_top_iff]; push Not; rfl

lemma makerSecondWinMoves_lt_top_iff [DecidableEq X] {B : Finset X} {ℱ : Set (Finset X)} :
    makerSecondWinMoves B ℱ < ⊤ ↔ ∃ k : ℕ, MakerWinsAfterBreaker B ℱ k ∅ ∅ := by
  rw [lt_top_iff_ne_top, ne_eq, makerSecondWinMoves_eq_top_iff]; push Not; rfl

lemma coe_le_makerWinMoves_iff [DecidableEq X] {B : Finset X} {ℱ : Set (Finset X)} {n : ℕ} :
    (n : ℕ∞) ≤ makerWinMoves B ℱ ↔ ∀ m < n, ¬ MakerWins B ℱ m ∅ ∅ :=
  natCast_le_sInf_image_natCast_iff (fun _ _ h ↦ MakerWins.mono_k h) n

lemma coe_le_makerSecondWinMoves_iff [DecidableEq X] {B : Finset X} {ℱ : Set (Finset X)}
    {n : ℕ} :
    (n : ℕ∞) ≤ makerSecondWinMoves B ℱ ↔ ∀ m < n, ¬ MakerWinsAfterBreaker B ℱ m ∅ ∅ :=
  natCast_le_sInf_image_natCast_iff (fun _ _ h ↦ MakerWinsAfterBreaker.mono_k h) n

lemma makerWinMoves_anti_family [DecidableEq X] {B : Finset X} {ℱ₁ ℱ₂ : Set (Finset X)}
    (hSub : ℱ₁ ⊆ ℱ₂) : makerWinMoves B ℱ₂ ≤ makerWinMoves B ℱ₁ := by
  by_cases htop : makerWinMoves B ℱ₁ = ⊤
  · simp [htop]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hk1 : MakerWins B ℱ₁ k ∅ ∅ := makerWinMoves_le_iff.mp hk.symm.le
    rw [← hk]
    exact makerWinMoves_le_iff.mpr (hk1.mono_family hSub)

lemma makerSecondWinMoves_anti_family [DecidableEq X] {B : Finset X} {ℱ₁ ℱ₂ : Set (Finset X)}
    (hSub : ℱ₁ ⊆ ℱ₂) : makerSecondWinMoves B ℱ₂ ≤ makerSecondWinMoves B ℱ₁ := by
  by_cases htop : makerSecondWinMoves B ℱ₁ = ⊤
  · simp [htop]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hk1 : MakerWinsAfterBreaker B ℱ₁ k ∅ ∅ := makerSecondWinMoves_le_iff.mp hk.symm.le
    rw [← hk]
    exact makerSecondWinMoves_le_iff.mpr (hk1.mono_family hSub)

@[simp]
lemma makerWinMoves_empty_board_of_mem [DecidableEq X] {ℱ : Set (Finset X)} (h : ∅ ∈ ℱ) :
    makerWinMoves (∅ : Finset X) ℱ = 0 := by
  rw [← Nat.cast_zero, makerWinMoves_eq_coe_iff]
  exact ⟨by simp [h], fun m hm ↦ by omega⟩

@[simp]
lemma makerWinMoves_empty_board_of_not_mem [DecidableEq X] {ℱ : Set (Finset X)} (h : ∅ ∉ ℱ) :
    makerWinMoves (∅ : Finset X) ℱ = ⊤ := by
  simp [makerWinMoves_eq_top_iff, h]

@[simp]
lemma makerSecondWinMoves_empty_board_of_mem [DecidableEq X] {ℱ : Set (Finset X)} (h : ∅ ∈ ℱ) :
    makerSecondWinMoves (∅ : Finset X) ℱ = 0 := by
  rw [← Nat.cast_zero, makerSecondWinMoves_eq_coe_iff]
  exact ⟨by simp [h], fun m hm ↦ by omega⟩

@[simp]
lemma makerSecondWinMoves_empty_board_of_not_mem [DecidableEq X] {ℱ : Set (Finset X)}
    (h : ∅ ∉ ℱ) : makerSecondWinMoves (∅ : Finset X) ℱ = ⊤ := by
  simp [makerSecondWinMoves_eq_top_iff, h]

end GameNumbers

/-! ### 3. Decidability on Decidable Families -/

section Decidable

variable {X : Type*} [DecidableEq X]

mutual
/-- Decidability of `Combinatorics.MakerWins` for a decidable winning family. -/
def decidableMakerWins (B : Finset X) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)]
    (k : ℕ) (D S : Finset X) : Decidable (MakerWins B ℱ k D S) :=
  match k with
  | 0 => decidable_of_iff (D ∈ ℱ) makerWins_zero_iff.symm
  | k + 1 =>
    let _ : ∀ v : X, Decidable (MakerWinsAfterBreaker B ℱ k (insert v D) S) := fun v ↦
      decidableMakerWinsAfterBreaker B ℱ k (insert v D) S
    decidable_of_iff
      (D ∈ ℱ ∨ ∃ v ∈ B \ (D ∪ S), MakerWinsAfterBreaker B ℱ k (insert v D) S)
      makerWins_succ_iff.symm
termination_by 2 * k

/-- Decidability of `Combinatorics.MakerWinsAfterBreaker` for a decidable winning family. -/
def decidableMakerWinsAfterBreaker (B : Finset X) (ℱ : Set (Finset X))
    [DecidablePred (· ∈ ℱ)] (k : ℕ) (D S : Finset X) :
    Decidable (MakerWinsAfterBreaker B ℱ k D S) :=
  let _ : ∀ s : X, Decidable (MakerWins B ℱ k D (insert s S)) := fun s ↦
    decidableMakerWins B ℱ k D (insert s S)
  decidable_of_iff
    (D ∈ ℱ ∨ ((B \ (D ∪ S)).Nonempty ∧ ∀ s ∈ B \ (D ∪ S), MakerWins B ℱ k D (insert s S)))
    makerWinsAfterBreaker_iff.symm
termination_by 2 * k + 1
end

attribute [instance] decidableMakerWins decidableMakerWinsAfterBreaker

end Decidable

/-! ### 4. Board-Size Upper Bounds -/

section BoardBounds

variable {X : Type*} [DecidableEq X]

private lemma card_sdiff_insert_left_lt {B D S : Finset X} {v : X} (hv : v ∈ B \ (D ∪ S)) :
    (B \ (insert v D ∪ S)).card < (B \ (D ∪ S)).card := by
  refine Finset.card_lt_card ⟨?_, fun hsub ↦ ?_⟩
  · intro x hx
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hx ⊢
    exact ⟨hx.1, fun hxD ↦ hx.2.1 (Finset.mem_insert_of_mem hxD), hx.2.2⟩
  · have hmem := hsub hv
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hmem
    exact hmem.2 (Or.inl (Or.inl rfl))

private lemma card_sdiff_insert_right_lt {B D S : Finset X} {s : X} (hs : s ∈ B \ (D ∪ S)) :
    (B \ (D ∪ insert s S)).card < (B \ (D ∪ S)).card := by
  rw [Finset.union_comm D (insert s S), Finset.union_comm D S]
  rw [Finset.union_comm] at hs
  exact card_sdiff_insert_left_lt hs

private lemma makerWins_le_half_sdiff_aux {B : Finset X} {ℱ : Set (Finset X)} :
    ∀ n : ℕ, ∀ D S : Finset X, (B \ (D ∪ S)).card = n →
      ((∃ k : ℕ, MakerWins B ℱ k D S) → MakerWins B ℱ ((n + 1) / 2) D S) ∧
      ((∃ k : ℕ, MakerWinsAfterBreaker B ℱ k D S) → MakerWinsAfterBreaker B ℱ (n / 2) D S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D S hn
    have hM : (∃ k : ℕ, MakerWins B ℱ k D S) → MakerWins B ℱ ((n + 1) / 2) D S := by
      rintro ⟨k, hk⟩
      cases hk with
      | done hD => exact MakerWins.done hD
      | @step k' _ _ v hv hNext =>
        have hlt : (B \ (insert v D ∪ S)).card < n := hn ▸ card_sdiff_insert_left_lt hv
        have hW' := (ih _ hlt (insert v D) S rfl).2 ⟨k', hNext⟩
        have hle : (B \ (insert v D ∪ S)).card / 2 + 1 ≤ (n + 1) / 2 := by omega
        exact (MakerWins.step v hv hW').mono_k hle
    have hB : (∃ k : ℕ, MakerWinsAfterBreaker B ℱ k D S) →
        MakerWinsAfterBreaker B ℱ (n / 2) D S := by
      rintro ⟨k, hk⟩
      cases hk with
      | done hD => exact MakerWinsAfterBreaker.done hD
      | step hne hNext =>
        refine MakerWinsAfterBreaker.step hne fun s hs ↦ ?_
        have hlt : (B \ (D ∪ insert s S)).card < n := hn ▸ card_sdiff_insert_right_lt hs
        have hW' := (ih _ hlt D (insert s S) rfl).1 ⟨k, hNext s hs⟩
        have hle : ((B \ (D ∪ insert s S)).card + 1) / 2 ≤ n / 2 := by omega
        exact hW'.mono_k hle
    exact ⟨hM, hB⟩

/-- If Maker can force a win from `(D, S)` on Maker's turn, Maker can win in at most
`⌈|B \ (D ∪ S)| / 2⌉` additional moves. -/
theorem MakerWins.le_ceil_half_sdiff {B : Finset X} {ℱ : Set (Finset X)} {k : ℕ}
    {D S : Finset X} (h : MakerWins B ℱ k D S) :
    MakerWins B ℱ (((B \ (D ∪ S)).card + 1) / 2) D S :=
  (makerWins_le_half_sdiff_aux (B \ (D ∪ S)).card D S rfl).1 ⟨k, h⟩

/-- If Maker can force a win from `(D, S)` on Breaker's turn, Maker can win in at most
`⌊|B \ (D ∪ S)| / 2⌋` additional moves. -/
theorem MakerWinsAfterBreaker.le_half_sdiff {B : Finset X} {ℱ : Set (Finset X)} {k : ℕ}
    {D S : Finset X} (h : MakerWinsAfterBreaker B ℱ k D S) :
    MakerWinsAfterBreaker B ℱ ((B \ (D ∪ S)).card / 2) D S :=
  (makerWins_le_half_sdiff_aux (B \ (D ∪ S)).card D S rfl).2 ⟨k, h⟩

/-- Whenever Maker has a winning strategy in the Maker-start game on `B`, the Maker-start move
number satisfies `makerWinMoves B ℱ ≤ ⌈|B| / 2⌉`. -/
theorem makerWinMoves_le_ceil_half_of_lt_top {B : Finset X} {ℱ : Set (Finset X)}
    (h : makerWinMoves B ℱ < ⊤) :
    makerWinMoves B ℱ ≤ ((B.card + 1) / 2 : ℕ) := by
  obtain ⟨k, hk⟩ := makerWinMoves_lt_top_iff.mp h
  simpa using makerWinMoves_le_iff.mpr hk.le_ceil_half_sdiff

/-- Whenever Maker has a winning strategy in the Breaker-start game on `B`, the Breaker-start move
number satisfies `makerSecondWinMoves B ℱ ≤ ⌊|B| / 2⌋`. -/
theorem makerSecondWinMoves_le_half_of_lt_top {B : Finset X} {ℱ : Set (Finset X)}
    (h : makerSecondWinMoves B ℱ < ⊤) :
    makerSecondWinMoves B ℱ ≤ (B.card / 2 : ℕ) := by
  obtain ⟨k, hk⟩ := makerSecondWinMoves_lt_top_iff.mp h
  simpa using makerSecondWinMoves_le_iff.mpr hk.le_half_sdiff

end BoardBounds

/-! ### 5. Midgame Winning-Set Witnesses and Breaker Lower Bounds -/

section MidgameWitnesses

variable {X : Type*} [DecidableEq X]

private lemma exists_subset_sdiff_aux {B : Finset X} {ℱ : Set (Finset X)} :
    ∀ k : ℕ,
      (∀ {D S : Finset X}, D ⊆ B \ S → MakerWins B ℱ k D S →
        ∃ W ⊆ B \ S, W ∈ ℱ ∧ (W \ D).card ≤ k) ∧
      (∀ {D S : Finset X}, D ⊆ B \ S → MakerWinsAfterBreaker B ℱ k D S →
        ∃ W ⊆ B \ S, W ∈ ℱ ∧ (W \ D).card ≤ k) := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro D S hDS hW
      exact ⟨D, hDS, makerWins_zero_iff.mp hW, by simp⟩
    · intro D S hDS hW
      exact ⟨D, hDS, makerWinsAfterBreaker_zero_iff.mp hW, by simp⟩
  | succ k ih =>
    have hM : ∀ {D S : Finset X}, D ⊆ B \ S → MakerWins B ℱ (k + 1) D S →
        ∃ W ⊆ B \ S, W ∈ ℱ ∧ (W \ D).card ≤ k + 1 := by
      intro D S hDS hW
      rcases makerWins_succ_iff.mp hW with hD | ⟨v, hv, hNext⟩
      · exact ⟨D, hDS, hD, by simp⟩
      · have hvB : v ∈ B \ S := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp hv).1,
            fun hvS ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ hvS)⟩
        have hSub : insert v D ⊆ B \ S := Finset.insert_subset_iff.mpr ⟨hvB, hDS⟩
        obtain ⟨W, hWS, hWℱ, hcard⟩ := ih.2 hSub hNext
        have hSdiff : W \ D ⊆ insert v (W \ insert v D) := by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          by_cases hxv : x = v
          · exact hxv ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
              ⟨hx.1, fun hMem ↦ (Finset.mem_insert.mp hMem).elim hxv hx.2⟩)
        exact ⟨W, hWS, hWℱ, (Finset.card_le_card hSdiff).trans
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard 1))⟩
    have hB : ∀ {D S : Finset X}, D ⊆ B \ S → MakerWinsAfterBreaker B ℱ (k + 1) D S →
        ∃ W ⊆ B \ S, W ∈ ℱ ∧ (W \ D).card ≤ k + 1 := by
      intro D S hDS hW
      rcases makerWinsAfterBreaker_iff.mp hW with hD | ⟨⟨s, hs⟩, hNext⟩
      · exact ⟨D, hDS, hD, by simp⟩
      · have hsD : s ∉ D := fun hsD' ↦ (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_left _ hsD')
        have hDS' : D ⊆ B \ insert s S := fun x hx ↦
          let hxBS := Finset.mem_sdiff.mp (hDS hx)
          Finset.mem_sdiff.mpr ⟨hxBS.1, fun hxS ↦
            (Finset.mem_insert.mp hxS).elim (fun hxs ↦ hsD (hxs ▸ hx)) hxBS.2⟩
        obtain ⟨W, hWS', hWℱ, hcard⟩ := hM hDS' (hNext s hs)
        exact ⟨W, hWS'.trans (Finset.sdiff_subset_sdiff subset_rfl (Finset.subset_insert s S)),
          hWℱ, hcard⟩
    exact ⟨hM, hB⟩

/-- Any winning strategy for Maker from `(D, S)` in at most `k` moves witnesses a winning subset
`W ⊆ B \ S` needing at most `k` additional elements outside `D`. -/
theorem MakerWins.exists_subset_sdiff {B : Finset X} {ℱ : Set (Finset X)} {k : ℕ}
    {D S : Finset X} (hDS : D ⊆ B \ S) (h : MakerWins B ℱ k D S) :
    ∃ W ⊆ B \ S, W ∈ ℱ ∧ (W \ D).card ≤ k :=
  (exists_subset_sdiff_aux k).1 hDS h

/-- Any winning strategy for Maker from `(D, S)` on Breaker's turn in at most `k` moves witnesses a
winning subset `W ⊆ B \ S` needing at most `k` additional elements outside `D`. -/
theorem MakerWinsAfterBreaker.exists_subset_sdiff {B : Finset X} {ℱ : Set (Finset X)} {k : ℕ}
    {D S : Finset X} (hDS : D ⊆ B \ S) (h : MakerWinsAfterBreaker B ℱ k D S) :
    ∃ W ⊆ B \ S, W ∈ ℱ ∧ (W \ D).card ≤ k :=
  (exists_subset_sdiff_aux k).2 hDS h

/-- If every winning subset avoiding `S` requires strictly more than `k` new elements outside `D`,
Maker cannot win from `(D, S)` in at most `k` moves. -/
theorem not_makerWins_of_forall_card_gt {B : Finset X} {ℱ : Set (Finset X)} {k : ℕ}
    {D S : Finset X} (hDS : D ⊆ B \ S)
    (hGt : ∀ W ⊆ B \ S, W ∈ ℱ → k < (W \ D).card) : ¬ MakerWins B ℱ k D S :=
  fun h ↦ let ⟨W, hWS, hWℱ, hle⟩ := h.exists_subset_sdiff hDS; (hGt W hWS hWℱ).not_ge hle

/-- If every winning subset avoiding `S` requires strictly more than `k` new elements outside `D`,
Maker cannot win from `(D, S)` on Breaker's turn in at most `k` moves. -/
theorem not_makerWinsAfterBreaker_of_forall_card_gt {B : Finset X} {ℱ : Set (Finset X)} {k : ℕ}
    {D S : Finset X} (hDS : D ⊆ B \ S)
    (hGt : ∀ W ⊆ B \ S, W ∈ ℱ → k < (W \ D).card) : ¬ MakerWinsAfterBreaker B ℱ k D S :=
  fun h ↦ let ⟨W, hWS, hWℱ, hle⟩ := h.exists_subset_sdiff hDS; (hGt W hWS hWℱ).not_ge hle

/-- **Symmetric blocker-pair criterion** on Maker's turn: if `D ⊆ B \ S`, `D ∉ ℱ`, and two
distinct unclaimed elements `a ≠ b` in `B \ (D ∪ S)` each individually block all remaining winning
sets (`∀ W ⊆ B \ insert a S, W ∉ ℱ` and `∀ W ⊆ B \ insert b S, W ∉ ℱ`), then Maker cannot win in
any number of moves. -/
theorem not_makerWins_of_blocker_pair {B : Finset X} {ℱ : Set (Finset X)} {D S : Finset X}
    (hDS : D ⊆ B \ S) (hD : D ∉ ℱ) {a b : X} (hab : a ≠ b)
    (ha : a ∈ B \ (D ∪ S)) (hb : b ∈ B \ (D ∪ S))
    (hBlockA : ∀ W ⊆ B \ insert a S, W ∉ ℱ)
    (hBlockB : ∀ W ⊆ B \ insert b S, W ∉ ℱ) (k : ℕ) : ¬ MakerWins B ℱ k D S := by
  cases k with
  | zero => simpa using hD
  | succ k =>
    intro hW
    rcases makerWins_succ_iff.mp hW with hD' | ⟨v, hv, hNext⟩
    · exact hD hD'
    · by_cases hva : v = a
      · have hDS' : insert v D ⊆ B \ insert b S := by
          intro x hx
          have hxb : x ≠ b := fun hxb ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hxD
            · exact hab (hva.symm.trans hxb)
            · exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left _ (hxb ▸ hxD))
          rcases Finset.mem_insert.mp hx with rfl | hxD
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1,
              fun hxS ↦ (Finset.mem_insert.mp hxS).elim hxb
                (fun hS ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ hS))⟩
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hDS hxD)).1,
              fun hxS ↦ (Finset.mem_insert.mp hxS).elim hxb (Finset.mem_sdiff.mp (hDS hxD)).2⟩
        have hb' : b ∈ B \ (insert v D ∪ S) := by
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb).1, fun hU ↦ ?_⟩
          rcases Finset.mem_union.mp hU with hD' | hS'
          · rcases Finset.mem_insert.mp hD' with hbv | hbD
            · exact hab (hva ▸ hbv.symm)
            · exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left _ hbD)
          · exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _ hS')
        rcases makerWinsAfterBreaker_iff.mp hNext with hDone | ⟨_, hNext'⟩
        · exact hBlockB (insert v D) hDS' hDone
        · obtain ⟨W, hWS, hWℱ, _⟩ := (hNext' b hb').exists_subset_sdiff hDS'
          exact hBlockB W hWS hWℱ
      · have hDS' : insert v D ⊆ B \ insert a S := by
          intro x hx
          have hxa : x ≠ a := fun hxa ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hxD
            · exact hva hxa
            · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ (hxa ▸ hxD))
          rcases Finset.mem_insert.mp hx with rfl | hxD
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1,
              fun hxS ↦ (Finset.mem_insert.mp hxS).elim hxa
                (fun hS ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ hS))⟩
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hDS hxD)).1,
              fun hxS ↦ (Finset.mem_insert.mp hxS).elim hxa (Finset.mem_sdiff.mp (hDS hxD)).2⟩
        have ha' : a ∈ B \ (insert v D ∪ S) := by
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha).1, fun hU ↦ ?_⟩
          rcases Finset.mem_union.mp hU with hD' | hS'
          · rcases Finset.mem_insert.mp hD' with hav | haD
            · exact hva hav.symm
            · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ haD)
          · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ hS')
        rcases makerWinsAfterBreaker_iff.mp hNext with hDone | ⟨_, hNext'⟩
        · exact hBlockA (insert v D) hDS' hDone
        · obtain ⟨W, hWS, hWℱ, _⟩ := (hNext' a ha').exists_subset_sdiff hDS'
          exact hBlockA W hWS hWℱ

/-- Symmetric blocker-pair criterion on Breaker's turn: if `D ⊆ B \ S`, `D ∉ ℱ`, and
`s₀ ∈ B \ (D ∪ S)` leads to a blocker pair `a ≠ b` on Maker's next turn, Maker cannot win in any
number of moves. -/
theorem not_makerWinsAfterBreaker_of_blocker_pair {B : Finset X} {ℱ : Set (Finset X)}
    {D S : Finset X} (hDS : D ⊆ B \ S) (hD : D ∉ ℱ) {s₀ : X} (hs₀ : s₀ ∈ B \ (D ∪ S))
    {a b : X} (hab : a ≠ b) (ha : a ∈ B \ (D ∪ insert s₀ S)) (hb : b ∈ B \ (D ∪ insert s₀ S))
    (hBlockA : ∀ W ⊆ B \ insert a (insert s₀ S), W ∉ ℱ)
    (hBlockB : ∀ W ⊆ B \ insert b (insert s₀ S), W ∉ ℱ) (k : ℕ) :
    ¬ MakerWinsAfterBreaker B ℱ k D S := by
  intro hW
  rcases makerWinsAfterBreaker_iff.mp hW with hDone | ⟨_, hNext⟩
  · exact hD hDone
  · have hDS' : D ⊆ B \ insert s₀ S := fun x hx ↦
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hDS hx)).1,
        fun hxS ↦ (Finset.mem_insert.mp hxS).elim
          (fun hxs ↦ (Finset.mem_sdiff.mp hs₀).2 (Finset.mem_union_left _ (hxs ▸ hx)))
          (Finset.mem_sdiff.mp (hDS hx)).2⟩
    exact not_makerWins_of_blocker_pair hDS' hD hab ha hb hBlockA hBlockB k (hNext s₀ hs₀)

end MidgameWitnesses

/-! ### 6. Continuation Principle and No-Skip Lemma -/

section ContinuationAndNoSkip

variable {X : Type*} [DecidableEq X]

private lemma continuation_noSkip_aux {B : Finset X} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) :
    ∀ k : ℕ,
      (∀ {D₁ S₁ D₂ S₂ : Finset X}, D₁ ⊆ D₂ → S₂ ⊆ S₁ → D₁ ⊆ B \ S₁ → D₂ ⊆ B \ S₂ →
        MakerWins B ℱ k D₁ S₁ → MakerWins B ℱ k D₂ S₂) ∧
      (∀ {D S : Finset X}, D ⊆ B \ S →
        MakerWinsAfterBreaker B ℱ k D S → MakerWins B ℱ k D S) ∧
      (∀ {D₁ S₁ D₂ S₂ : Finset X}, D₁ ⊆ D₂ → S₂ ⊆ S₁ → D₁ ⊆ B \ S₁ → D₂ ⊆ B \ S₂ →
        MakerWinsAfterBreaker B ℱ k D₁ S₁ → MakerWinsAfterBreaker B ℱ k D₂ S₂) := by
  intro k
  induction k with
  | zero =>
    have hM0 : ∀ {D₁ S₁ D₂ S₂ : Finset X}, D₁ ⊆ D₂ → S₂ ⊆ S₁ → D₁ ⊆ B \ S₁ → D₂ ⊆ B \ S₂ →
        MakerWins B ℱ 0 D₁ S₁ → MakerWins B ℱ 0 D₂ S₂ := by
      intro D₁ S₁ D₂ S₂ hD _ _ _ hW
      exact MakerWins.done (hℱ hD (makerWins_zero_iff.mp hW))
    have hNS0 : ∀ {D S : Finset X}, D ⊆ B \ S →
        MakerWinsAfterBreaker B ℱ 0 D S → MakerWins B ℱ 0 D S := by
      intro D S _ hW
      exact MakerWins.done (makerWinsAfterBreaker_zero_iff.mp hW)
    have hB0 : ∀ {D₁ S₁ D₂ S₂ : Finset X}, D₁ ⊆ D₂ → S₂ ⊆ S₁ → D₁ ⊆ B \ S₁ → D₂ ⊆ B \ S₂ →
        MakerWinsAfterBreaker B ℱ 0 D₁ S₁ → MakerWinsAfterBreaker B ℱ 0 D₂ S₂ := by
      intro D₁ S₁ D₂ S₂ hD _ _ _ hW
      exact MakerWinsAfterBreaker.done (hℱ hD (makerWinsAfterBreaker_zero_iff.mp hW))
    exact ⟨hM0, hNS0, hB0⟩
  | succ k ih =>
    have hM : ∀ {D₁ S₁ D₂ S₂ : Finset X}, D₁ ⊆ D₂ → S₂ ⊆ S₁ → D₁ ⊆ B \ S₁ → D₂ ⊆ B \ S₂ →
        MakerWins B ℱ (k + 1) D₁ S₁ → MakerWins B ℱ (k + 1) D₂ S₂ := by
      intro D₁ S₁ D₂ S₂ hD hS hDS₁ hDS₂ hW
      rcases makerWins_succ_iff.mp hW with hDone | ⟨v, hv, hNext⟩
      · exact MakerWins.done (hℱ hD hDone)
      · have hvB : v ∈ B \ S₁ := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp hv).1,
            fun hvS ↦ (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ hvS)⟩
        have hSub₁ : insert v D₁ ⊆ B \ S₁ := Finset.insert_subset_iff.mpr ⟨hvB, hDS₁⟩
        by_cases hvD₂ : v ∈ D₂
        · have hSubD : insert v D₁ ⊆ D₂ := Finset.insert_subset_iff.mpr ⟨hvD₂, hD⟩
          have hB' := ih.2.2 hSubD hS hSub₁ hDS₂ hNext
          exact (ih.2.1 hDS₂ hB').mono_k (Nat.le_succ k)
        · have hvS₂ : v ∉ S₂ := fun hMem ↦
            (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ (hS hMem))
          have hv₂ : v ∈ B \ (D₂ ∪ S₂) := Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hv).1, fun hU ↦ (Finset.mem_union.mp hU).elim hvD₂ hvS₂⟩
          have hSub₂ : insert v D₂ ⊆ B \ S₂ := Finset.insert_subset_iff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, hvS₂⟩, hDS₂⟩
          exact MakerWins.step v hv₂
            (ih.2.2 (Finset.insert_subset_insert v hD) hS hSub₁ hSub₂ hNext)
    have hNS : ∀ {D S : Finset X}, D ⊆ B \ S →
        MakerWinsAfterBreaker B ℱ (k + 1) D S → MakerWins B ℱ (k + 1) D S := by
      intro D S hDS hW
      rcases makerWinsAfterBreaker_iff.mp hW with hDone | ⟨⟨s₀, hs₀⟩, hNext⟩
      · exact MakerWins.done hDone
      · have hDS' : D ⊆ B \ insert s₀ S := fun x hx ↦
          Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hDS hx)).1,
            fun hxS ↦ (Finset.mem_insert.mp hxS).elim
              (fun hxs ↦ (Finset.mem_sdiff.mp hs₀).2 (Finset.mem_union_left _ (hxs ▸ hx)))
              (Finset.mem_sdiff.mp (hDS hx)).2⟩
        exact hM subset_rfl (Finset.subset_insert s₀ S) hDS' hDS (hNext s₀ hs₀)
    have hB_aux : ∀ n : ℕ, ∀ D₁ S₁ D₂ S₂ : Finset X, (B \ (D₂ ∪ S₂)).card = n →
        D₁ ⊆ D₂ → S₂ ⊆ S₁ → D₁ ⊆ B \ S₁ → D₂ ⊆ B \ S₂ →
        MakerWinsAfterBreaker B ℱ (k + 1) D₁ S₁ → MakerWinsAfterBreaker B ℱ (k + 1) D₂ S₂ := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        intro D₁ S₁ D₂ S₂ hn hD hS hDS₁ hDS₂ hW
        rcases makerWinsAfterBreaker_iff.mp hW with hDone | ⟨_, hNext₁⟩
        · exact MakerWinsAfterBreaker.done (hℱ hD hDone)
        · by_cases hD₂ : D₂ ∈ ℱ
          · exact MakerWinsAfterBreaker.done hD₂
          · obtain ⟨W, hWS₁, hWℱ, _⟩ := hW.exists_subset_sdiff hDS₁
            have hne₂ : (B \ (D₂ ∪ S₂)).Nonempty := by
              by_contra hEmp
              rw [Finset.not_nonempty_iff_eq_empty] at hEmp
              have hSub : W ⊆ D₂ := fun x hx ↦ by
                have hxB := (Finset.mem_sdiff.mp (hWS₁ hx)).1
                have hxS₁ := (Finset.mem_sdiff.mp (hWS₁ hx)).2
                by_contra hxD₂
                have hxMem : x ∈ B \ (D₂ ∪ S₂) := Finset.mem_sdiff.mpr
                  ⟨hxB, fun hU ↦ (Finset.mem_union.mp hU).elim hxD₂ fun hxS₂ ↦ hxS₁ (hS hxS₂)⟩
                exact Finset.notMem_empty x (hEmp ▸ hxMem)
              exact hD₂ (hℱ hSub hWℱ)
            refine MakerWinsAfterBreaker.step hne₂ fun s hs ↦ ?_
            have hsD₂ : s ∉ D₂ := fun hMem ↦
              (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_left _ hMem)
            have hDS₂' : D₂ ⊆ B \ insert s S₂ := fun x hx ↦
              Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hDS₂ hx)).1,
                fun hxS ↦ (Finset.mem_insert.mp hxS).elim
                  (fun hxs ↦ hsD₂ (hxs ▸ hx)) (Finset.mem_sdiff.mp (hDS₂ hx)).2⟩
            by_cases hsS₁ : s ∈ S₁
            · have hS' : insert s S₂ ⊆ S₁ := Finset.insert_subset_iff.mpr ⟨hsS₁, hS⟩
              have hlt : (B \ (D₂ ∪ insert s S₂)).card < n := hn ▸ card_sdiff_insert_right_lt hs
              exact hNS hDS₂' (ihn _ hlt D₁ S₁ D₂ (insert s S₂) rfl hD hS' hDS₁ hDS₂' hW)
            · have hs₁ : s ∈ B \ (D₁ ∪ S₁) := Finset.mem_sdiff.mpr
                ⟨(Finset.mem_sdiff.mp hs).1,
                  fun hU ↦ (Finset.mem_union.mp hU).elim (fun hMem ↦ hsD₂ (hD hMem)) hsS₁⟩
              have hDS₁' : D₁ ⊆ B \ insert s S₁ := fun x hx ↦
                Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hDS₁ hx)).1,
                  fun hxS ↦ (Finset.mem_insert.mp hxS).elim
                    (fun hxs ↦ hsD₂ (hD (hxs ▸ hx))) (Finset.mem_sdiff.mp (hDS₁ hx)).2⟩
              exact hM hD (Finset.insert_subset_insert s hS) hDS₁' hDS₂' (hNext₁ s hs₁)
    exact ⟨hM, hNS, fun hD hS hDS₁ hDS₂ hW ↦ hB_aux _ _ _ _ _ rfl hD hS hDS₁ hDS₂ hW⟩

/-- **Continuation Principle** on Maker's turn: for an upward-closed winning family `ℱ`, adding
elements to Maker's hand (`D₁ ⊆ D₂`) and removing elements from Breaker's hand (`S₂ ⊆ S₁`)
preserves Maker's `k`-move winning guarantee. -/
theorem MakerWins.mono_state {B : Finset X} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {k : ℕ} {D₁ S₁ D₂ S₂ : Finset X} (hD : D₁ ⊆ D₂) (hS : S₂ ⊆ S₁)
    (hDS₁ : D₁ ⊆ B \ S₁) (hDS₂ : D₂ ⊆ B \ S₂) (h : MakerWins B ℱ k D₁ S₁) :
    MakerWins B ℱ k D₂ S₂ :=
  (continuation_noSkip_aux hℱ k).1 hD hS hDS₁ hDS₂ h

/-- **Continuation Principle** on Breaker's turn: for an upward-closed winning family `ℱ`, adding
elements to Maker's hand (`D₁ ⊆ D₂`) and removing elements from Breaker's hand (`S₂ ⊆ S₁`)
preserves Maker's `k`-move winning guarantee. -/
theorem MakerWinsAfterBreaker.mono_state {B : Finset X} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {k : ℕ} {D₁ S₁ D₂ S₂ : Finset X} (hD : D₁ ⊆ D₂) (hS : S₂ ⊆ S₁)
    (hDS₁ : D₁ ⊆ B \ S₁) (hDS₂ : D₂ ⊆ B \ S₂) (h : MakerWinsAfterBreaker B ℱ k D₁ S₁) :
    MakerWinsAfterBreaker B ℱ k D₂ S₂ :=
  (continuation_noSkip_aux hℱ k).2.2 hD hS hDS₁ hDS₂ h

/-- **No-Skip Lemma**: for an upward-closed winning family `ℱ`, being first to move is at least
as favorable for Maker as moving second. -/
theorem MakerWinsAfterBreaker.to_makerWins {B : Finset X} {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {k : ℕ} {D S : Finset X} (hDS : D ⊆ B \ S)
    (h : MakerWinsAfterBreaker B ℱ k D S) : MakerWins B ℱ k D S :=
  (continuation_noSkip_aux hℱ k).2.1 hDS h

/-- For an upward-closed winning family `ℱ`, `makerWinMoves B ℱ ≤ makerSecondWinMoves B ℱ`. -/
theorem makerWinMoves_le_makerSecondWinMoves {B : Finset X} {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) : makerWinMoves B ℱ ≤ makerSecondWinMoves B ℱ := by
  by_cases htop : makerSecondWinMoves B ℱ = ⊤
  · simp [htop]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hk' : MakerWinsAfterBreaker B ℱ k ∅ ∅ := makerSecondWinMoves_le_iff.mp hk.symm.le
    rw [← hk]
    exact makerWinMoves_le_iff.mpr (hk'.to_makerWins hℱ (Finset.empty_subset _))

end ContinuationAndNoSkip

/-! ### 7. Pairing Winning Criteria for Maker -/

section PairingStrategy

variable {X : Type*} [DecidableEq X]

private lemma makerWinsAfterBreaker_of_pairing_aux {B : Finset X} {ℱ : Set (Finset X)} :
    ∀ m : ℕ, ∀ D S : Finset X, ∀ P : Finset (Finset X), P.card = m →
      (∀ p ∈ P, p ⊆ B \ (D ∪ S)) →
      (∀ p ∈ P, p.card = 2) →
      (P : Set (Finset X)).PairwiseDisjoint id →
      (∀ T : Finset X, T ⊆ P.biUnion id → (∀ p ∈ P, (T ∩ p).card = 1) → D ∪ T ∈ ℱ) →
      MakerWinsAfterBreaker B ℱ m D S := by
  intro m
  induction m with
  | zero =>
    intro D S P hm _ _ _ hWin
    have hP : P = ∅ := Finset.card_eq_zero.mp hm
    subst hP
    exact MakerWinsAfterBreaker.done (by simpa using hWin ∅ (Finset.empty_subset _) (by simp))
  | succ m ih =>
    intro D S P hm hSub hCard hDisj hWin
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by rw [hm]; exact Nat.succ_pos m)
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [hCard p₀ hp₀]; decide)
    have hne : (B \ (D ∪ S)).Nonempty := ⟨v₀, hSub p₀ hp₀ hv₀⟩
    refine MakerWinsAfterBreaker.step hne fun s hs ↦ ?_
    have hFinish : ∀ (p₁ : Finset X) (v : X), p₁ ∈ P → v ∈ p₁ → v ≠ s →
        (∀ p ∈ P.erase p₁, s ∉ p) → MakerWins B ℱ (m + 1) D (insert s S) := by
      intro p₁ v hp₁ hvp₁ hvs hNoS
      have hvMem : v ∈ B \ (D ∪ insert s S) := by
        have hMem := Finset.mem_sdiff.mp (hSub p₁ hp₁ hvp₁)
        refine Finset.mem_sdiff.mpr ⟨hMem.1, fun hU ↦ ?_⟩
        rcases Finset.mem_union.mp hU with hvD | hvS
        · exact hMem.2 (Finset.mem_union_left _ hvD)
        · rcases Finset.mem_insert.mp hvS with hEq | hvS'
          · exact hvs hEq
          · exact hMem.2 (Finset.mem_union_right _ hvS')
      refine MakerWins.step v hvMem ?_
      let P' := P.erase p₁
      have hP'card : P'.card = m := by rw [Finset.card_erase_of_mem hp₁, hm]; simp
      have hP'Sub : ∀ p ∈ P', p ⊆ B \ (insert v D ∪ insert s S) := by
        intro p hp x hx
        obtain ⟨hpp₁, hpP⟩ := Finset.mem_erase.mp hp
        have hxMem := Finset.mem_sdiff.mp (hSub p hpP hx)
        have hDisj' := Finset.disjoint_left.mp (hDisj hpP hp₁ hpp₁)
        refine Finset.mem_sdiff.mpr ⟨hxMem.1, fun hU ↦ ?_⟩
        rcases Finset.mem_union.mp hU with hxD | hxS
        · rcases Finset.mem_insert.mp hxD with rfl | hxD'
          · exact hDisj' hx hvp₁
          · exact hxMem.2 (Finset.mem_union_left _ hxD')
        · rcases Finset.mem_insert.mp hxS with rfl | hxS'
          · exact hNoS p hp hx
          · exact hxMem.2 (Finset.mem_union_right _ hxS')
      have hP'Card : ∀ p ∈ P', p.card = 2 := fun p hp ↦ hCard p (Finset.mem_erase.mp hp).2
      have hP'Disj : (P' : Set (Finset X)).PairwiseDisjoint id :=
        hDisj.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _))
      have hP'Win : ∀ T' : Finset X, T' ⊆ P'.biUnion id → (∀ p ∈ P', (T' ∩ p).card = 1) →
          insert v D ∪ T' ∈ ℱ := by
        intro T' hT'Sub hT'Hit
        have hEq : insert v D ∪ T' = D ∪ insert v T' := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        rw [hEq]
        refine hWin (insert v T') ?_ ?_
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxT'
          · exact Finset.mem_biUnion.mpr ⟨p₁, hp₁, hvp₁⟩
          · obtain ⟨p, hpP', hxp⟩ := Finset.mem_biUnion.mp (hT'Sub hxT')
            exact Finset.mem_biUnion.mpr ⟨p, (Finset.mem_erase.mp hpP').2, hxp⟩
        · intro p hpP
          by_cases hpp₁ : p = p₁
          · subst hpp₁
            have hInter : insert v T' ∩ p = {v} := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              refine ⟨?_, fun hxv ↦ ⟨Or.inl hxv, hxv ▸ hvp₁⟩⟩
              rintro ⟨rfl | hxT', hxp⟩
              · rfl
              · obtain ⟨q, hqP', hxq⟩ := Finset.mem_biUnion.mp (hT'Sub hxT')
                have hqp : q ≠ p := (Finset.mem_erase.mp hqP').1
                exact absurd hxq
                  (Finset.disjoint_left.mp (hDisj hpP (Finset.mem_erase.mp hqP').2 hqp.symm) hxp)
            rw [hInter, Finset.card_singleton]
          · have hpP' : p ∈ P' := Finset.mem_erase.mpr ⟨hpp₁, hpP⟩
            have hvnp : v ∉ p := fun hvp ↦
              Finset.disjoint_left.mp (hDisj hpP hp₁ hpp₁) hvp hvp₁
            have hInter : insert v T' ∩ p = T' ∩ p := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_insert]
              exact ⟨fun ⟨hx, hxp⟩ ↦ ⟨hx.elim (fun hxv ↦ absurd (hxv ▸ hxp) hvnp) id, hxp⟩,
                fun ⟨hx, hxp⟩ ↦ ⟨Or.inr hx, hxp⟩⟩
            rw [hInter]
            exact hT'Hit p hpP'
      exact ih (insert v D) (insert s S) P' hP'card hP'Sub hP'Card hP'Disj hP'Win
    by_cases hHit : ∃ p₁ ∈ P, s ∈ p₁
    · obtain ⟨p₁, hp₁, hsp₁⟩ := hHit
      have herCard : (p₁.erase s).card = 1 := by
        rw [Finset.card_erase_of_mem hsp₁, hCard p₁ hp₁]
      obtain ⟨v, hvEr⟩ := Finset.card_eq_one.mp herCard
      have hvMemEr : v ∈ p₁.erase s := by rw [hvEr]; exact Finset.mem_singleton_self v
      obtain ⟨hvs, hvp₁⟩ := Finset.mem_erase.mp hvMemEr
      refine hFinish p₁ v hp₁ hvp₁ hvs fun p hp hsp ↦ ?_
      obtain ⟨hpp₁, hpP⟩ := Finset.mem_erase.mp hp
      exact Finset.disjoint_left.mp (hDisj hpP hp₁ hpp₁) hsp hsp₁
    · push Not at hHit
      obtain ⟨v, hvp₀⟩ := Finset.card_pos.mp (by rw [hCard p₀ hp₀]; decide)
      exact hFinish p₀ v hp₀ hvp₀ (fun hEq ↦ hHit p₀ hp₀ (hEq ▸ hvp₀))
        fun p hp ↦ hHit p (Finset.mem_erase.mp hp).2

/-- **Pairing Strategy Criterion (Breaker's turn)**: if `P` is a pairwise-disjoint collection of
2-element subsets of `B \ (D ∪ S)` such that `D ∪ T ∈ ℱ` for every transversal `T` selecting one
element from each pair in `P`, then Maker wins in at most `P.card` moves from Breaker's turn. -/
theorem makerWinsAfterBreaker_of_pairing {B : Finset X} {ℱ : Set (Finset X)} {D S : Finset X}
    (P : Finset (Finset X)) (hSub : ∀ p ∈ P, p ⊆ B \ (D ∪ S)) (hCard : ∀ p ∈ P, p.card = 2)
    (hDisj : (P : Set (Finset X)).PairwiseDisjoint id)
    (hWin : ∀ T : Finset X, T ⊆ P.biUnion id → (∀ p ∈ P, (T ∩ p).card = 1) → D ∪ T ∈ ℱ) :
    MakerWinsAfterBreaker B ℱ P.card D S :=
  makerWinsAfterBreaker_of_pairing_aux P.card D S P rfl hSub hCard hDisj hWin

/-- **Pairing Strategy Criterion (Maker's turn)**: for an upward-closed winning family `ℱ`, the
same pairing condition guarantees a win in at most `P.card` moves from Maker's turn. -/
theorem makerWins_of_pairing {B : Finset X} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {D S : Finset X} (hDS : D ⊆ B \ S) (P : Finset (Finset X))
    (hSub : ∀ p ∈ P, p ⊆ B \ (D ∪ S)) (hCard : ∀ p ∈ P, p.card = 2)
    (hDisj : (P : Set (Finset X)).PairwiseDisjoint id)
    (hWin : ∀ T : Finset X, T ⊆ P.biUnion id → (∀ p ∈ P, (T ∩ p).card = 1) → D ∪ T ∈ ℱ) :
    MakerWins B ℱ P.card D S :=
  (makerWinsAfterBreaker_of_pairing P hSub hCard hDisj hWin).to_makerWins hℱ hDS

/-- **Indexed Pairing Strategy Criterion (Breaker's turn)**: given `m` disjoint unclaimed pairs
`{(u i, v i) | i : Fin m}` inside `B \ (D ∪ S)` such that
`D ∪ image (fun i ↦ if c i then u i else v i) ∈ ℱ` for every boolean choice `c : Fin m → Bool`,
Maker wins in at most `m` moves from Breaker's turn. -/
theorem makerWinsAfterBreaker_of_pairing_pairs {B : Finset X} {ℱ : Set (Finset X)}
    {D S : Finset X} {m : ℕ} (u v : Fin m → X)
    (hInj : Function.Injective (Sum.elim u v))
    (hMemU : ∀ i, u i ∈ B \ (D ∪ S)) (hMemV : ∀ i, v i ∈ B \ (D ∪ S))
    (hWin : ∀ c : Fin m → Bool,
      D ∪ Finset.univ.image (fun i ↦ if c i then u i else v i) ∈ ℱ) :
    MakerWinsAfterBreaker B ℱ m D S := by
  let pairFn : Fin m → Finset X := fun i ↦ {u i, v i}
  have hPairInj : Function.Injective pairFn := by
    intro i j hij
    have hu : u i ∈ pairFn j := hij ▸ Finset.mem_insert_self (u i) _
    simp only [pairFn, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with huv | huv
    · exact Sum.inl.inj (hInj huv)
    · exact False.elim (Sum.inl_ne_inr (hInj huv))
  let P : Finset (Finset X) := Finset.univ.image pairFn
  have hPCard : P.card = m := by
    rw [Finset.card_image_of_injective _ hPairInj, Finset.card_fin]
  rw [← hPCard]
  refine makerWinsAfterBreaker_of_pairing P ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hMemU i
    · rw [Finset.mem_singleton.mp hx']; exact hMemV i
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    have huv : u i ≠ v i := fun h ↦ Sum.inl_ne_inr (hInj h)
    exact Finset.card_pair huv
  · intro p hp q hq hpq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    have hij : i ≠ j := fun h ↦ hpq (h ▸ rfl)
    rw [Function.onFun, id_eq, Finset.disjoint_left]
    intro x hx hy
    dsimp only [id, pairFn] at hx hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h
    · exact hij (Sum.inl.inj (hInj h))
    · exact False.elim (Sum.inl_ne_inr (hInj h))
    · exact False.elim (Sum.inr_ne_inl (hInj h))
    · exact hij (Sum.inr.inj (hInj h))
  · intro T hTSub hTHit
    have hEx : ∀ i : Fin m, ∃ b : Bool, (if b then u i else v i) ∈ T := by
      intro i
      have hcard1 := hTHit (pairFn i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
      have hxmem : x ∈ T ∩ pairFn i := by rw [hx]; exact Finset.mem_singleton_self x
      obtain ⟨hxT, hxp⟩ := Finset.mem_inter.mp hxmem
      simp only [pairFn, Finset.mem_insert, Finset.mem_singleton] at hxp
      rcases hxp with rfl | rfl
      · exact ⟨true, hxT⟩
      · exact ⟨false, hxT⟩
    choose c hc using hEx
    have hEq : Finset.univ.image (fun i ↦ if c i then u i else v i) = T := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact hc i
      · intro hxT
        obtain ⟨p, hpP, hxp⟩ := Finset.mem_biUnion.mp (hTSub hxT)
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hpP
        have hcard1 := hTHit (pairFn i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
        have hx1 : x ∈ ({y} : Finset X) := hy ▸ Finset.mem_inter.mpr ⟨hxT, hxp⟩
        have hciP : (if c i then u i else v i) ∈ pairFn i := by
          by_cases hci : c i <;> simp [hci, pairFn]
        have hci1 : (if c i then u i else v i) ∈ ({y} : Finset X) :=
          hy ▸ Finset.mem_inter.mpr ⟨hc i, hciP⟩
        exact ⟨i, (Finset.mem_singleton.mp hci1).trans (Finset.mem_singleton.mp hx1).symm⟩
    rw [← hEq]
    exact hWin c

/-- **Indexed Pairing Strategy Criterion (Maker's turn)** for an upward-closed family. -/
theorem makerWins_of_pairing_pairs {B : Finset X} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {D S : Finset X} (hDS : D ⊆ B \ S) {m : ℕ} (u v : Fin m → X)
    (hInj : Function.Injective (Sum.elim u v))
    (hMemU : ∀ i, u i ∈ B \ (D ∪ S)) (hMemV : ∀ i, v i ∈ B \ (D ∪ S))
    (hWin : ∀ c : Fin m → Bool,
      D ∪ Finset.univ.image (fun i ↦ if c i then u i else v i) ∈ ℱ) :
    MakerWins B ℱ m D S :=
  (makerWinsAfterBreaker_of_pairing_pairs u v hInj hMemU hMemV hWin).to_makerWins hℱ hDS

end PairingStrategy

/-! ### 8. Disjoint-Board Composition -/

section DisjointComposition

variable {X : Type*} [DecidableEq X]

private lemma union_inter_eq_left_of_disjoint {B₁ B₂ A₁ A₂ : Finset X} (hDisj : Disjoint B₁ B₂)
    (hA₁ : A₁ ⊆ B₁) (hA₂ : A₂ ⊆ B₂) : (A₁ ∪ A₂) ∩ B₁ = A₁ := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨hx, hxB⟩ ↦ hx.elim id fun hxA₂ ↦
    False.elim (Finset.disjoint_left.mp hDisj hxB (hA₂ hxA₂)), fun hx ↦ ⟨Or.inl hx, hA₁ hx⟩⟩

private lemma insert_sdiff_subset {B₁ D₁ S₁ : Finset X}
    (hD₁ : D₁ ⊆ B₁ \ S₁) {v : X} (hv : v ∈ B₁ \ (D₁ ∪ S₁)) :
    insert v D₁ ⊆ B₁ \ S₁ := by
  refine Finset.insert_subset_iff.mpr ⟨?_, hD₁⟩
  have h := Finset.mem_sdiff.mp hv
  exact Finset.mem_sdiff.mpr ⟨h.1, fun hvS ↦ h.2 (Finset.mem_union_right _ hvS)⟩

private lemma sdiff_insert_right_subset {B₁ D₁ S₁ : Finset X} (hD₁ : D₁ ⊆ B₁ \ S₁)
    {s : X} (hs : s ∈ B₁ \ (D₁ ∪ S₁)) : D₁ ⊆ B₁ \ insert s S₁ := by
  intro x hx
  have hx' := Finset.mem_sdiff.mp (hD₁ hx)
  refine Finset.mem_sdiff.mpr ⟨hx'.1, fun hxS ↦ ?_⟩
  rcases Finset.mem_insert.mp hxS with rfl | hxS'
  · exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_left _ hx)
  · exact hx'.2 hxS'

private lemma disjoint_union_step_left {n : ℕ}
    {B₁ B₂ : Finset X} (hDisj : Disjoint B₁ B₂)
    {ℱ₁ ℱ₂ ℱ : Set (Finset X)} (hℱ₁ : IsUpperSet ℱ₁) (hℱ₂ : IsUpperSet ℱ₂)
    (hℱ : ∀ W : Finset X, W ∩ B₁ ∈ ℱ₁ → W ∩ B₂ ∈ ℱ₂ → W ∈ ℱ)
    (hIH : ∀ m < n, ∀ {C₁ C₂ : Finset X}, Disjoint C₁ C₂ →
      ∀ {𝒢₁ 𝒢₂ 𝒢 : Set (Finset X)}, IsUpperSet 𝒢₁ → IsUpperSet 𝒢₂ →
        (∀ W : Finset X, W ∩ C₁ ∈ 𝒢₁ → W ∩ C₂ ∈ 𝒢₂ → W ∈ 𝒢) →
        ∀ {j₁ j₂ : ℕ} {E₁ T₁ E₂ T₂ : Finset X},
          ((C₁ ∪ C₂) \ ((E₁ ∪ E₂) ∪ (T₁ ∪ T₂))).card = m →
          E₁ ⊆ C₁ \ T₁ → T₁ ⊆ C₁ → E₂ ⊆ C₂ \ T₂ → T₂ ⊆ C₂ →
          MakerWinsAfterBreaker C₁ 𝒢₁ j₁ E₁ T₁ →
          MakerWinsAfterBreaker C₂ 𝒢₂ j₂ E₂ T₂ →
          MakerWinsAfterBreaker (C₁ ∪ C₂) 𝒢 (j₁ + j₂) (E₁ ∪ E₂) (T₁ ∪ T₂))
    {k₁ k₂ : ℕ} {D₁ S₁ D₂ S₂ : Finset X}
    (hn : ((B₁ ∪ B₂) \ ((D₁ ∪ D₂) ∪ (S₁ ∪ S₂))).card = n)
    (hD₁ : D₁ ⊆ B₁ \ S₁) (hS₁ : S₁ ⊆ B₁) (hD₂ : D₂ ⊆ B₂ \ S₂) (hS₂ : S₂ ⊆ B₂)
    (hW₁ : MakerWinsAfterBreaker B₁ ℱ₁ k₁ D₁ S₁)
    (hW₂ : MakerWinsAfterBreaker B₂ ℱ₂ k₂ D₂ S₂)
    (hDone : ¬ (D₁ ∈ ℱ₁ ∧ D₂ ∈ ℱ₂)) {s : X}
    (hs₁ : s ∈ B₁ \ (D₁ ∪ S₁)) (hs : s ∈ (B₁ ∪ B₂) \ ((D₁ ∪ D₂) ∪ (S₁ ∪ S₂))) :
    MakerWins (B₁ ∪ B₂) ℱ (k₁ + k₂) (D₁ ∪ D₂) (insert s (S₁ ∪ S₂)) := by
  have hsB₁ : s ∈ B₁ := (Finset.mem_sdiff.mp hs₁).1
  have hD₁' : D₁ ⊆ B₁ \ insert s S₁ := sdiff_insert_right_subset hD₁ hs₁
  have hS₁' : insert s S₁ ⊆ B₁ := Finset.insert_subset_iff.mpr ⟨hsB₁, hS₁⟩
  by_cases hD₁ℱ : D₁ ∈ ℱ₁
  · have hN₂ : D₂ ∉ ℱ₂ := fun h2 ↦ hDone ⟨hD₁ℱ, h2⟩
    have hM₂ : MakerWins B₂ ℱ₂ k₂ D₂ S₂ := hW₂.to_makerWins hℱ₂ hD₂
    rcases makerWins_iff.mp hM₂ with h2 | ⟨m₂, rfl, v, hv₂, hNext₂⟩
    · exact absurd h2 hN₂
    · have hvB₂ : v ∈ B₂ := (Finset.mem_sdiff.mp hv₂).1
      have hvUncl : v ∈ (B₁ ∪ B₂) \ ((D₁ ∪ D₂) ∪ insert s (S₁ ∪ S₂)) := by
        have hv₂' := Finset.mem_sdiff.mp hv₂
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hvB₂, fun hU ↦ ?_⟩
        rcases Finset.mem_union.mp hU with hUD | hUS
        · rcases Finset.mem_union.mp hUD with hvD₁ | hvD₂
          · exact Finset.disjoint_left.mp hDisj ((hD₁.trans Finset.sdiff_subset) hvD₁) hvB₂
          · exact hv₂'.2 (Finset.mem_union_left _ hvD₂)
        · rcases Finset.mem_insert.mp hUS with rfl | hUS'
          · exact Finset.disjoint_left.mp hDisj hsB₁ hvB₂
          · rcases Finset.mem_union.mp hUS' with hvS₁ | hvS₂
            · exact Finset.disjoint_left.mp hDisj (hS₁ hvS₁) hvB₂
            · exact hv₂'.2 (Finset.mem_union_right _ hvS₂)
      have hCardLt :
          ((B₁ ∪ B₂) \ ((D₁ ∪ insert v D₂) ∪ (insert s S₁ ∪ S₂))).card < n := by
        rw [← hn]
        refine lt_of_le_of_lt (Finset.card_le_card ?_) (card_sdiff_insert_right_lt hs)
        refine Finset.sdiff_subset_sdiff subset_rfl fun x hx ↦ ?_
        simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
        tauto
      have hW₁' : MakerWinsAfterBreaker B₁ ℱ₁ k₁ D₁ (insert s S₁) :=
        MakerWinsAfterBreaker.done hD₁ℱ
      have hRec := hIH _ hCardLt hDisj hℱ₁ hℱ₂ hℱ rfl hD₁' hS₁'
        (insert_sdiff_subset hD₂ hv₂) hS₂ hW₁' hNext₂
      have hU₁ : insert v (D₁ ∪ D₂) = D₁ ∪ insert v D₂ := by
        ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      have hU₂ : insert s (S₁ ∪ S₂) = insert s S₁ ∪ S₂ := by
        ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      rw [← Nat.add_assoc k₁ m₂ 1]
      refine MakerWins.step v hvUncl ?_
      rw [hU₁, hU₂]
      exact hRec
  · rcases makerWinsAfterBreaker_iff.mp hW₁ with h1 | ⟨_, hNext₁⟩
    · exact absurd h1 hD₁ℱ
    · rcases makerWins_iff.mp (hNext₁ s hs₁) with h1 | ⟨m₁, rfl, v, hv₁, hNext₁'⟩
      · exact absurd h1 hD₁ℱ
      · have hvB₁ : v ∈ B₁ := (Finset.mem_sdiff.mp hv₁).1
        have hvUncl : v ∈ (B₁ ∪ B₂) \ ((D₁ ∪ D₂) ∪ insert s (S₁ ∪ S₂)) := by
          have hv₁' := Finset.mem_sdiff.mp hv₁
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hvB₁, fun hU ↦ ?_⟩
          rcases Finset.mem_union.mp hU with hUD | hUS
          · rcases Finset.mem_union.mp hUD with hvD₁ | hvD₂
            · exact hv₁'.2 (Finset.mem_union_left _ hvD₁)
            · exact Finset.disjoint_left.mp hDisj hvB₁ ((hD₂.trans Finset.sdiff_subset) hvD₂)
          · rcases Finset.mem_insert.mp hUS with rfl | hUS'
            · exact hv₁'.2 (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
            · rcases Finset.mem_union.mp hUS' with hvS₁ | hvS₂
              · exact hv₁'.2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem hvS₁))
              · exact Finset.disjoint_left.mp hDisj hvB₁ (hS₂ hvS₂)
        have hCardLt :
            ((B₁ ∪ B₂) \ ((insert v D₁ ∪ D₂) ∪ (insert s S₁ ∪ S₂))).card < n := by
          rw [← hn]
          refine lt_of_le_of_lt (Finset.card_le_card ?_) (card_sdiff_insert_right_lt hs)
          refine Finset.sdiff_subset_sdiff subset_rfl fun x hx ↦ ?_
          simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
          tauto
        have hRec := hIH _ hCardLt hDisj hℱ₁ hℱ₂ hℱ rfl
          (insert_sdiff_subset hD₁' hv₁) hS₁' hD₂ hS₂ hNext₁' hW₂
        have hU₁ : insert v (D₁ ∪ D₂) = insert v D₁ ∪ D₂ := by
          ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
        have hU₂ : insert s (S₁ ∪ S₂) = insert s S₁ ∪ S₂ := by
          ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
        rw [Nat.add_right_comm m₁ 1 k₂]
        refine MakerWins.step v hvUncl ?_
        rw [hU₁, hU₂]
        exact hRec

private lemma disjoint_union_aux :
    ∀ n : ℕ, ∀ {B₁ B₂ : Finset X} (_ : Disjoint B₁ B₂)
      {ℱ₁ ℱ₂ ℱ : Set (Finset X)} (_ : IsUpperSet ℱ₁) (_ : IsUpperSet ℱ₂)
      (_ : ∀ W : Finset X, W ∩ B₁ ∈ ℱ₁ → W ∩ B₂ ∈ ℱ₂ → W ∈ ℱ)
      {k₁ k₂ : ℕ} {D₁ S₁ D₂ S₂ : Finset X},
      ((B₁ ∪ B₂) \ ((D₁ ∪ D₂) ∪ (S₁ ∪ S₂))).card = n →
      D₁ ⊆ B₁ \ S₁ → S₁ ⊆ B₁ → D₂ ⊆ B₂ \ S₂ → S₂ ⊆ B₂ →
      MakerWinsAfterBreaker B₁ ℱ₁ k₁ D₁ S₁ →
      MakerWinsAfterBreaker B₂ ℱ₂ k₂ D₂ S₂ →
      MakerWinsAfterBreaker (B₁ ∪ B₂) ℱ (k₁ + k₂) (D₁ ∪ D₂) (S₁ ∪ S₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B₁ B₂ hDisj ℱ₁ ℱ₂ ℱ hℱ₁ hℱ₂ hℱ k₁ k₂ D₁ S₁ D₂ S₂ hn hD₁ hS₁ hD₂ hS₂ hW₁ hW₂
    have hD₁B : D₁ ⊆ B₁ := hD₁.trans Finset.sdiff_subset
    have hD₂B : D₂ ⊆ B₂ := hD₂.trans Finset.sdiff_subset
    by_cases hDone : D₁ ∈ ℱ₁ ∧ D₂ ∈ ℱ₂
    · refine MakerWinsAfterBreaker.done (hℱ _ ?_ ?_)
      · rw [union_inter_eq_left_of_disjoint hDisj hD₁B hD₂B]
        exact hDone.1
      · rw [Finset.union_comm D₁ D₂, union_inter_eq_left_of_disjoint hDisj.symm hD₂B hD₁B]
        exact hDone.2
    · have hne : ((B₁ ∪ B₂) \ ((D₁ ∪ D₂) ∪ (S₁ ∪ S₂))).Nonempty := by
        rw [not_and_or] at hDone
        rcases hDone with hN₁ | hN₂
        · rcases makerWinsAfterBreaker_iff.mp hW₁ with h1 | ⟨⟨v, hv⟩, _⟩
          · exact absurd h1 hN₁
          · have hvB₁ := Finset.mem_sdiff.mp hv
            refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hvB₁.1, fun hU ↦ ?_⟩⟩
            rcases Finset.mem_union.mp hU with hUD | hUS
            · rcases Finset.mem_union.mp hUD with hvD₁ | hvD₂
              · exact hvB₁.2 (Finset.mem_union_left _ hvD₁)
              · exact Finset.disjoint_left.mp hDisj hvB₁.1 (hD₂B hvD₂)
            · rcases Finset.mem_union.mp hUS with hvS₁ | hvS₂
              · exact hvB₁.2 (Finset.mem_union_right _ hvS₁)
              · exact Finset.disjoint_left.mp hDisj hvB₁.1 (hS₂ hvS₂)
        · rcases makerWinsAfterBreaker_iff.mp hW₂ with h2 | ⟨⟨v, hv⟩, _⟩
          · exact absurd h2 hN₂
          · have hvB₂ := Finset.mem_sdiff.mp hv
            refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hvB₂.1, fun hU ↦ ?_⟩⟩
            rcases Finset.mem_union.mp hU with hUD | hUS
            · rcases Finset.mem_union.mp hUD with hvD₁ | hvD₂
              · exact Finset.disjoint_left.mp hDisj (hD₁B hvD₁) hvB₂.1
              · exact hvB₂.2 (Finset.mem_union_left _ hvD₂)
            · rcases Finset.mem_union.mp hUS with hvS₁ | hvS₂
              · exact Finset.disjoint_left.mp hDisj (hS₁ hvS₁) hvB₂.1
              · exact hvB₂.2 (Finset.mem_union_right _ hvS₂)
      refine MakerWinsAfterBreaker.step hne fun s hs ↦ ?_
      have hsMem := Finset.mem_sdiff.mp hs
      rcases Finset.mem_union.mp hsMem.1 with hsB₁ | hsB₂
      · have hs₁ : s ∈ B₁ \ (D₁ ∪ S₁) := Finset.mem_sdiff.mpr ⟨hsB₁, fun hU ↦ hsMem.2 (by
          simp only [Finset.mem_union] at hU ⊢; tauto)⟩
        exact disjoint_union_step_left hDisj hℱ₁ hℱ₂ hℱ
          (fun m hm ↦ ih m hm) hn hD₁ hS₁ hD₂ hS₂ hW₁ hW₂ hDone hs₁ hs
      · have hs₂ : s ∈ B₂ \ (D₂ ∪ S₂) := Finset.mem_sdiff.mpr ⟨hsB₂, fun hU ↦ hsMem.2 (by
          simp only [Finset.mem_union] at hU ⊢; tauto)⟩
        have hsSw : s ∈ (B₂ ∪ B₁) \ ((D₂ ∪ D₁) ∪ (S₂ ∪ S₁)) := by
          rw [Finset.union_comm B₂ B₁, Finset.union_comm D₂ D₁, Finset.union_comm S₂ S₁]
          exact hs
        have hnSw : ((B₂ ∪ B₁) \ ((D₂ ∪ D₁) ∪ (S₂ ∪ S₁))).card = n := by
          rw [Finset.union_comm B₂ B₁, Finset.union_comm D₂ D₁, Finset.union_comm S₂ S₁]
          exact hn
        have hRes := disjoint_union_step_left hDisj.symm hℱ₂ hℱ₁ (fun W h2 h1 ↦ hℱ W h1 h2)
          (fun m hm ↦ ih m hm) hnSw hD₂ hS₂ hD₁ hS₁ hW₂ hW₁
          (fun h ↦ hDone ⟨h.2, h.1⟩) hs₂ hsSw
        rw [Finset.union_comm B₁ B₂, Finset.union_comm D₁ D₂, Finset.union_comm S₁ S₂,
          Nat.add_comm k₁ k₂]
        exact hRes

/-- **Disjoint-Board Composition (Breaker's turn)**: if Maker wins the Breaker-start game on
`B₁` (`ℱ₁`) in at most `k₁` moves and on a disjoint board `B₂` (`ℱ₂`) in at most `k₂` moves, and
both families are upward closed, then Maker wins on `B₁ ∪ B₂` in at most `k₁ + k₂` moves for any
winning family `ℱ` containing `{W | W ∩ B₁ ∈ ℱ₁ ∧ W ∩ B₂ ∈ ℱ₂}`. -/
theorem MakerWinsAfterBreaker.disjoint_union {B₁ B₂ : Finset X} (hDisj : Disjoint B₁ B₂)
    {ℱ₁ ℱ₂ ℱ : Set (Finset X)} (hℱ₁ : IsUpperSet ℱ₁) (hℱ₂ : IsUpperSet ℱ₂)
    (hℱ : ∀ W : Finset X, W ∩ B₁ ∈ ℱ₁ → W ∩ B₂ ∈ ℱ₂ → W ∈ ℱ)
    {k₁ k₂ : ℕ} {D₁ S₁ D₂ S₂ : Finset X}
    (hD₁ : D₁ ⊆ B₁ \ S₁) (hS₁ : S₁ ⊆ B₁) (hD₂ : D₂ ⊆ B₂ \ S₂) (hS₂ : S₂ ⊆ B₂)
    (hW₁ : MakerWinsAfterBreaker B₁ ℱ₁ k₁ D₁ S₁)
    (hW₂ : MakerWinsAfterBreaker B₂ ℱ₂ k₂ D₂ S₂) :
    MakerWinsAfterBreaker (B₁ ∪ B₂) ℱ (k₁ + k₂) (D₁ ∪ D₂) (S₁ ∪ S₂) :=
  disjoint_union_aux _ hDisj hℱ₁ hℱ₂ hℱ rfl hD₁ hS₁ hD₂ hS₂ hW₁ hW₂

/-- **Disjoint-Board Composition for move numbers**:
$\mu'(B_1 \cup B_2, \mathcal{F}) \le \mu'(B_1, \mathcal{F}_1) + \mu'(B_2, \mathcal{F}_2)$
whenever $B_1, B_2$ are disjoint, $\mathcal{F}_1, \mathcal{F}_2$ are upward closed, and
$W \cap B_1 \in \mathcal{F}_1 \land W \cap B_2 \in \mathcal{F}_2 \implies W \in \mathcal{F}$. -/
theorem makerSecondWinMoves_union_le {B₁ B₂ : Finset X} (hDisj : Disjoint B₁ B₂)
    {ℱ₁ ℱ₂ ℱ : Set (Finset X)} (hℱ₁ : IsUpperSet ℱ₁) (hℱ₂ : IsUpperSet ℱ₂)
    (hℱ : ∀ W : Finset X, W ∩ B₁ ∈ ℱ₁ → W ∩ B₂ ∈ ℱ₂ → W ∈ ℱ) :
    makerSecondWinMoves (B₁ ∪ B₂) ℱ ≤
      makerSecondWinMoves B₁ ℱ₁ + makerSecondWinMoves B₂ ℱ₂ := by
  by_cases h1 : makerSecondWinMoves B₁ ℱ₁ = ⊤
  · simp [h1]
  · by_cases h2 : makerSecondWinMoves B₂ ℱ₂ = ⊤
    · simp [h2]
    · obtain ⟨k₁, hk₁⟩ := ENat.ne_top_iff_exists.mp h1
      obtain ⟨k₂, hk₂⟩ := ENat.ne_top_iff_exists.mp h2
      have hW₁ := makerSecondWinMoves_le_iff.mp hk₁.symm.le
      have hW₂ := makerSecondWinMoves_le_iff.mp hk₂.symm.le
      rw [← hk₁, ← hk₂, ← Nat.cast_add, makerSecondWinMoves_le_iff]
      simpa using hW₁.disjoint_union hDisj hℱ₁ hℱ₂ hℱ (Finset.empty_subset _)
        (Finset.empty_subset _) (Finset.empty_subset _) (Finset.empty_subset _) hW₂

end DisjointComposition

/-! ### 9. Bijection Equivariance -/

section Equivariance

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

private lemma insert_map_emb (f : X ↪ Y) (x : X) (S : Finset X) :
    insert (f x) (S.map f) = (insert x S).map f := by
  ext y; simp

private lemma map_sdiff_union (e : X ≃ Y) (B D S : Finset X) :
    B.map e.toEmbedding \ (D.map e.toEmbedding ∪ S.map e.toEmbedding) =
      (B \ (D ∪ S)).map e.toEmbedding := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨x, hxB, rfl⟩, hNot⟩
    exact ⟨x, ⟨hxB, fun hU ↦ hNot (hU.elim (fun hxD ↦ Or.inl ⟨x, hxD, rfl⟩)
      (fun hxS ↦ Or.inr ⟨x, hxS, rfl⟩))⟩, rfl⟩
  · rintro ⟨x, ⟨hxB, hxU⟩, rfl⟩
    refine ⟨⟨x, hxB, rfl⟩, ?_⟩
    rintro (⟨x', hx', hEq⟩ | ⟨x', hx', hEq⟩)
    · exact hxU (Or.inl (e.injective hEq ▸ hx'))
    · exact hxU (Or.inr (e.injective hEq ▸ hx'))

private lemma makerWins_map_aux (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ) :
    ∀ k : ℕ,
      (∀ D S : Finset X, MakerWins B ℱ k D S →
        MakerWins (B.map e.toEmbedding) ℱ' k (D.map e.toEmbedding) (S.map e.toEmbedding)) ∧
      (∀ D S : Finset X, MakerWinsAfterBreaker B ℱ k D S →
        MakerWinsAfterBreaker (B.map e.toEmbedding) ℱ' k
          (D.map e.toEmbedding) (S.map e.toEmbedding)) := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro D S h
      exact MakerWins.done ((hℱ D).mpr (makerWins_zero_iff.mp h))
    · intro D S h
      exact MakerWinsAfterBreaker.done ((hℱ D).mpr (makerWinsAfterBreaker_zero_iff.mp h))
  | succ k ih =>
    have hM : ∀ D S : Finset X, MakerWins B ℱ (k + 1) D S →
        MakerWins (B.map e.toEmbedding) ℱ' (k + 1)
          (D.map e.toEmbedding) (S.map e.toEmbedding) := by
      intro D S h
      rcases makerWins_succ_iff.mp h with hD | ⟨v, hv, hNext⟩
      · exact MakerWins.done ((hℱ D).mpr hD)
      · refine MakerWins.step (e v)
          (by rw [map_sdiff_union]; exact Finset.mem_map_of_mem _ hv) ?_
        have hNext' := ih.2 (insert v D) S hNext
        simpa [insert_map_emb] using hNext'
    have hB : ∀ D S : Finset X, MakerWinsAfterBreaker B ℱ (k + 1) D S →
        MakerWinsAfterBreaker (B.map e.toEmbedding) ℱ' (k + 1)
          (D.map e.toEmbedding) (S.map e.toEmbedding) := by
      intro D S h
      rcases makerWinsAfterBreaker_iff.mp h with hD | ⟨hne, hNext⟩
      · exact MakerWinsAfterBreaker.done ((hℱ D).mpr hD)
      · refine MakerWinsAfterBreaker.step (by rw [map_sdiff_union]; exact hne.map) fun s' hs' ↦ ?_
        rw [map_sdiff_union] at hs'
        obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hs'
        have hNext' := hM D (insert s S) (hNext s hs)
        simpa [insert_map_emb] using hNext'
    exact ⟨hM, hB⟩

/-- Bijection equivariance of `Combinatorics.MakerWins`. -/
theorem makerWins_map_iff (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)} {ℱ' : Set (Finset Y)}
    (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ) (k : ℕ) (D S : Finset X) :
    MakerWins (B.map e.toEmbedding) ℱ' k (D.map e.toEmbedding) (S.map e.toEmbedding) ↔
      MakerWins B ℱ k D S := by
  refine ⟨fun h ↦ ?_, (makerWins_map_aux e hℱ k).1 D S⟩
  have hℱ' : ∀ T : Finset Y, T.map e.symm.toEmbedding ∈ ℱ ↔ T ∈ ℱ' := fun T ↦ by
    have hMap : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by ext y; simp
    simpa [hMap] using (hℱ (T.map e.symm.toEmbedding)).symm
  simpa [Finset.map_map] using (makerWins_map_aux e.symm hℱ' k).1 _ _ h

/-- Bijection equivariance of `Combinatorics.MakerWinsAfterBreaker`. -/
theorem makerWinsAfterBreaker_map_iff (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ)
    (k : ℕ) (D S : Finset X) :
    MakerWinsAfterBreaker (B.map e.toEmbedding) ℱ' k
        (D.map e.toEmbedding) (S.map e.toEmbedding) ↔
      MakerWinsAfterBreaker B ℱ k D S := by
  refine ⟨fun h ↦ ?_, (makerWins_map_aux e hℱ k).2 D S⟩
  have hℱ' : ∀ T : Finset Y, T.map e.symm.toEmbedding ∈ ℱ ↔ T ∈ ℱ' := fun T ↦ by
    have hMap : (T.map e.symm.toEmbedding).map e.toEmbedding = T := by ext y; simp
    simpa [hMap] using (hℱ (T.map e.symm.toEmbedding)).symm
  simpa [Finset.map_map] using (makerWins_map_aux e.symm hℱ' k).2 _ _ h

/-- Bijection equivariance of `Combinatorics.makerWinMoves`. -/
theorem makerWinMoves_map_eq (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)} {ℱ' : Set (Finset Y)}
    (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ) :
    makerWinMoves (B.map e.toEmbedding) ℱ' = makerWinMoves B ℱ := by
  rw [makerWinMoves_def, makerWinMoves_def]
  congr 1; ext m
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact exists_congr fun k ↦ and_congr_left fun _ ↦ by
    simpa using makerWins_map_iff e hℱ k ∅ ∅

/-- Bijection equivariance of `Combinatorics.makerSecondWinMoves`. -/
theorem makerSecondWinMoves_map_eq (e : X ≃ Y) {B : Finset X} {ℱ : Set (Finset X)}
    {ℱ' : Set (Finset Y)} (hℱ : ∀ S : Finset X, S.map e.toEmbedding ∈ ℱ' ↔ S ∈ ℱ) :
    makerSecondWinMoves (B.map e.toEmbedding) ℱ' = makerSecondWinMoves B ℱ := by
  rw [makerSecondWinMoves_def, makerSecondWinMoves_def]
  congr 1; ext m
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact exists_congr fun k ↦ and_congr_left fun _ ↦ by
    simpa using makerWinsAfterBreaker_map_iff e hℱ k ∅ ∅

end Equivariance

/-! ### 10. Nontrivial Witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness on `Fin 2`: for the pairing family `{S | S.Nonempty}`, Maker wins both the
first-player and second-player games in `1` move. -/
theorem exists_makerWinMoves_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), IsUpperSet ℱ ∧
      makerWinMoves Finset.univ ℱ = 1 ∧ makerSecondWinMoves Finset.univ ℱ = 1 := by
  refine ⟨{S : Finset (Fin 2) | S.Nonempty}, fun _ _ hSub ⟨x, hx⟩ ↦ ⟨x, hSub hx⟩, ?_, ?_⟩
  · rw [← Nat.cast_one, makerWinMoves_eq_coe_iff]
    refine ⟨?_, fun m hm ↦ ?_⟩
    · exact MakerWins.step 0 (by simp) (MakerWinsAfterBreaker.done (by simp))
    · obtain rfl : m = 0 := by omega
      simp
  · rw [← Nat.cast_one, makerSecondWinMoves_eq_coe_iff]
    refine ⟨?_, fun m hm ↦ ?_⟩
    · refine makerWinsAfterBreaker_of_pairing_pairs
        (u := fun _ : Fin 1 ↦ (0 : Fin 2)) (v := fun _ : Fin 1 ↦ (1 : Fin 2))
        (fun a b h ↦ ?_) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun c ↦ ?_)
      · rcases a with a | a <;> rcases b with b | b
        · simp [Subsingleton.elim a b]
        · exact False.elim (by cases h)
        · exact False.elim (by cases h)
        · simp [Subsingleton.elim a b]
      · exact ⟨if c 0 then 0 else 1, by simp⟩
    · obtain rfl : m = 0 := by omega
      simp

/-- Negative witness on `Fin 2`: for `{S | S = Finset.univ}`, Breaker blocks Maker from winning in
either starting order (`makerWinMoves = ⊤`, `makerSecondWinMoves = ⊤`). -/
theorem exists_makerWinMoves_top_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)), IsUpperSet ℱ ∧
      makerWinMoves Finset.univ ℱ = ⊤ ∧ makerSecondWinMoves Finset.univ ℱ = ⊤ := by
  have hUpper : IsUpperSet {S : Finset (Fin 2) | S = Finset.univ} := by
    intro S T hSub hS
    rw [Set.mem_ofPred_eq] at hS ⊢
    rw [hS] at hSub
    exact Finset.eq_univ_iff_forall.mpr fun x ↦ hSub (Finset.mem_univ x)
  refine ⟨{S : Finset (Fin 2) | S = Finset.univ}, hUpper, ?_, ?_⟩
  · rw [makerWinMoves_eq_top_iff]
    intro k
    refine not_makerWins_of_blocker_pair (Finset.empty_subset _) (by decide)
      (a := (0 : Fin 2)) (b := (1 : Fin 2)) (by decide) (by simp) (by simp)
      (fun W hW hmem ↦ ?_) (fun W hW hmem ↦ ?_) k
    · rw [Set.mem_ofPred_eq] at hmem; subst hmem; simp at hW
    · rw [Set.mem_ofPred_eq] at hmem; subst hmem; simp at hW
  · rw [makerSecondWinMoves_eq_top_iff]
    intro k hW
    have hNS := hW.to_makerWins hUpper (Finset.empty_subset _)
    refine not_makerWins_of_blocker_pair (Finset.empty_subset _) (by decide)
      (a := (0 : Fin 2)) (b := (1 : Fin 2)) (by decide) (by simp) (by simp)
      (fun W hW' hmem ↦ ?_) (fun W hW' hmem ↦ ?_) k hNS
    · rw [Set.mem_ofPred_eq] at hmem; subst hmem; simp at hW'
    · rw [Set.mem_ofPred_eq] at hmem; subst hmem; simp at hW'

end Witnesses

end Combinatorics
