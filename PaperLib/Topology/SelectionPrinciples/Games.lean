module

public import PaperLib.Topology.SelectionPrinciples.Basic

/-!
# Topological Selection Games $G_1$, $G_{\mathrm{fin}}$, and $G_k$

Infinite two-player selection games associated with Scheepers' selection principles on arbitrary set
families $\mathcal{A}, \mathcal{B} \subseteq \mathcal{P}(\alpha)$:

- **Single-selection game $G_1(\mathcal{A}, \mathcal{B})$**: in round $n \in \mathbb{N}$, Alice
  plays $A_n \in \mathcal{A}$ and Bob responds with $b_n \in A_n$; Bob wins if
  $\{b_n : n \in \mathbb{N}\} \in \mathcal{B}$, and Alice wins otherwise.
- **Finite-selection game $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$**: in round
  $n \in \mathbb{N}$, Alice plays $A_n \in \mathcal{A}$ and Bob responds with a finite subset
  $B_n \subseteq A_n$; Bob wins if $\bigcup_{n \in \mathbb{N}} B_n \in \mathcal{B}$, and Alice wins
  otherwise.
- **Exact-$k$ selection game $G_k(\mathcal{A}, \mathcal{B})$**: in round $n \in \mathbb{N}$, Alice
  plays $A_n \in \mathcal{A}$ and Bob responds with a finite subset $B_n \subseteq A_n$ of
  cardinality $|B_n| = k$; Bob wins if $\bigcup_{n \in \mathbb{N}} B_n \in \mathcal{B}$, and Alice
  wins otherwise.

We establish strategy-level mutual exclusion (no draw) and monotonicity for all three games, prove
Scheepers' unconditional game-to-selection hierarchy connecting $G_1$ and $G_{\mathrm{fin}}$ to
$S_1$ and $S_{\mathrm{fin}}$, analyze the $G_k$ boundary cases $k = 0$ and $k = 1$, prove the
block-padding reductions between $G_1$ and $G_k$ for $k > 0$ on upward-closed targets, introduce the
game-outcome duality predicate `Topology.AreDualGameOutcomes`, and provide concrete separation
witnesses on $\mathbb{N}$.

## Main declarations

- `Topology.SingleGameAliceStrategy`, `Topology.SingleGameAliceStrategy.IsWinning`,
  `Topology.AliceWinsSingleGame`, `Topology.SingleGameBobStrategy`,
  `Topology.SingleGameBobStrategy.IsWinning`, `Topology.BobWinsSingleGame`,
  `Topology.IsSingleGameIndeterminate`: strategies and outcomes for $G_1(\mathcal{A}, \mathcal{B})$.
- `Topology.FinGameAliceStrategy`, `Topology.FinGameAliceStrategy.IsWinning`,
  `Topology.AliceWinsFinGame`, `Topology.FinGameBobStrategy`,
  `Topology.FinGameBobStrategy.IsWinning`, `Topology.BobWinsFinGame`,
  `Topology.IsFinGameIndeterminate`: strategies and outcomes for
  $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$.
- `Topology.CardGameAliceStrategy`, `Topology.CardGameAliceStrategy.IsWinning`,
  `Topology.AliceWinsCardGame`, `Topology.CardGameBobStrategy`,
  `Topology.CardGameBobStrategy.IsWinning`, `Topology.BobWinsCardGame`,
  `Topology.IsCardGameIndeterminate`: strategies and outcomes for $G_k(\mathcal{A}, \mathcal{B})$.
- `Topology.BobWinsSingleGame.bobWinsFinGame`,
  `Topology.AliceWinsFinGame.aliceWinsSingleGame`,
  `Topology.not_aliceWinsFinGame_of_not_aliceWinsSingleGame`,
  `Topology.hasSingleSelection_of_not_aliceWinsSingleGame`,
  `Topology.BobWinsSingleGame.hasSingleSelection`,
  `Topology.hasFinSelection_of_not_aliceWinsFinGame`,
  `Topology.BobWinsFinGame.hasFinSelection`: Scheepers' game-to-selection hierarchy.
- `Topology.aliceWinsCardGame_zero_iff`, `Topology.bobWinsCardGame_zero_iff`,
  `Topology.aliceWinsCardGame_one_iff`, `Topology.bobWinsCardGame_one_iff`,
  `Topology.BobWinsCardGame.bobWinsFinGame`, `Topology.AliceWinsFinGame.aliceWinsCardGame`,
  `Topology.BobWinsSingleGame.bobWinsCardGame`,
  `Topology.AliceWinsCardGame.aliceWinsSingleGame`: $G_k$ boundary lemmas and block-padding
  reductions.
- `Topology.AreDualGameOutcomes`, `Topology.areDualGameOutcomes_cardGame_zero_compl`,
  `Topology.bobWinsSingleGame_singleton_univ_nat`,
  `Topology.aliceWinsCardGame_zero_and_not_one_singleton_univ_nat`,
  `Topology.exists_aliceWinsSingleGame_and_bobWinsCardGame_two_nat`: duality and witnesses on
  $\mathbb{N}$.

## References

* Leandro F. Aurichi, Maddalena Bonanzinga, Davide Giacopello, *On some topological games
  involving networks*, arXiv:2312.12052 (2023) (source licensed under CC BY 4.0).
-/

public section
open Set
namespace Topology

/-! ### Alternating-play recursion helper -/
section PlayHelper

private def playHist {α β : Type*} (moveA : List β → Set α) (moveB : List (Set α) → β) :
    ℕ → List (Set α) × List β :=
  Nat.rec ([], []) fun _ p ↦ let hA' := p.1 ++ [moveA p.2]; (hA', p.2 ++ [moveB hA'])

private def playAlice {α β : Type*} (moveA : List β → Set α) (moveB : List (Set α) → β)
    (n : ℕ) : Set α := moveA (playHist moveA moveB n).2

private def playBob {α β : Type*} (moveA : List β → Set α) (moveB : List (Set α) → β) (n : ℕ) :
    β := moveB ((playHist moveA moveB n).1 ++ [playAlice moveA moveB n])

private lemma playHist_eq {α β : Type*} (moveA : List β → Set α) (moveB : List (Set α) → β)
    (n : ℕ) :
    (playHist moveA moveB n).1 = List.ofFn (fun i : Fin n ↦ playAlice moveA moveB i) ∧
      (playHist moveA moveB n).2 = List.ofFn (fun i : Fin n ↦ playBob moveA moveB i) := by
  induction n with
  | zero => simp [playHist]
  | succ n ih =>
    exact ⟨by change (playHist moveA moveB n).1 ++ [playAlice moveA moveB n] = _
              rw [ih.1, List.ofFn_succ', List.concat_eq_append]; rfl,
      by change (playHist moveA moveB n).2 ++ [playBob moveA moveB n] = _
         rw [ih.2, List.ofFn_succ', List.concat_eq_append]; rfl⟩

private lemma moveB_ofFn_succ_playAlice {α β : Type*} (moveA : List β → Set α)
    (moveB : List (Set α) → β) (n : ℕ) :
    moveB (List.ofFn (fun i : Fin (n + 1) ↦ playAlice moveA moveB i)) =
      playBob moveA moveB n := by
  rw [List.ofFn_succ', List.concat_eq_append, Fin.val_last]
  simp only [Fin.val_castSucc]; rw [← (playHist_eq moveA moveB n).1]; rfl

private lemma moveA_ofFn_playBob {α β : Type*} (moveA : List β → Set α)
    (moveB : List (Set α) → β) (n : ℕ) :
    moveA (List.ofFn (fun i : Fin n ↦ playBob moveA moveB i)) = playAlice moveA moveB n := by
  rw [← (playHist_eq moveA moveB n).2]; rfl

end PlayHelper

/-! ### Single-selection game $G_1(\mathcal{A}, \mathcal{B})$ -/
section SingleGame
variable {α : Type*} {𝒜 𝒜' ℬ ℬ' : Set (Set α)}

/-- A strategy for Alice (Player I) in $G_1(\mathcal{A}, \mathcal{B})$: Alice responds to any
finite history `[b_0, ..., b_{n-1}]` of Bob's moves (`[]` at round $0$) with a set in
$\mathcal{A}$. -/
@[ext]
structure SingleGameAliceStrategy (𝒜 : Set (Set α)) where
  /-- Alice's response in $\mathcal{A}$ to Bob's finite move history `[b_0, ..., b_{n-1}]`. -/
  move : List α → Set α
  /-- Every move played by Alice belongs to $\mathcal{A}$. -/
  move_mem : ∀ h : List α, move h ∈ 𝒜

namespace SingleGameAliceStrategy

/-- When $\mathcal{A} = \emptyset$, Alice has no strategy in $G_1(\emptyset, \mathcal{B})$. -/
instance instIsEmptyEmpty : IsEmpty (SingleGameAliceStrategy (∅ : Set (Set α))) :=
  ⟨fun σ ↦ σ.move_mem []⟩

/-- An Alice strategy $\sigma$ in $G_1(\mathcal{A}, \mathcal{B})$ is *winning* if every legal
counterplay $b : \mathbb{N} \to \alpha$ by Bob satisfies $\{b_n : n \in \mathbb{N}\} \notin
\mathcal{B}$. -/
def IsWinning (σ : SingleGameAliceStrategy 𝒜) (ℬ : Set (Set α)) : Prop :=
  ∀ b : ℕ → α, (∀ n, b n ∈ σ.move (List.ofFn (fun i : Fin n ↦ b i))) → Set.range b ∉ ℬ

theorem isWinning_def (σ : SingleGameAliceStrategy 𝒜) (ℬ : Set (Set α)) :
    σ.IsWinning ℬ =
      (∀ b : ℕ → α, (∀ n, b n ∈ σ.move (List.ofFn (fun i : Fin n ↦ b i))) → Set.range b ∉ ℬ) := by
  rfl

@[simp, grind =] theorem isWinning_iff {σ : SingleGameAliceStrategy 𝒜} :
    σ.IsWinning ℬ ↔
      ∀ b : ℕ → α, (∀ n, b n ∈ σ.move (List.ofFn (fun i : Fin n ↦ b i))) → Set.range b ∉ ℬ := by
  rfl

end SingleGameAliceStrategy

/-- Alice wins $G_1(\mathcal{A}, \mathcal{B})$ if she possesses a winning strategy. -/
def AliceWinsSingleGame (𝒜 ℬ : Set (Set α)) : Prop :=
  ∃ σ : SingleGameAliceStrategy 𝒜, σ.IsWinning ℬ

theorem aliceWinsSingleGame_def (𝒜 ℬ : Set (Set α)) :
    AliceWinsSingleGame 𝒜 ℬ = ∃ σ : SingleGameAliceStrategy 𝒜, σ.IsWinning ℬ := by rfl

@[simp, grind =] theorem aliceWinsSingleGame_iff :
    AliceWinsSingleGame 𝒜 ℬ ↔ ∃ σ : SingleGameAliceStrategy 𝒜, σ.IsWinning ℬ := by rfl

/-- `AliceWinsSingleGame` is covariant in $\mathcal{A}$ and contravariant in $\mathcal{B}$. -/
theorem AliceWinsSingleGame.mono (h : AliceWinsSingleGame 𝒜 ℬ) (h𝒜 : 𝒜 ⊆ 𝒜') (hℬ : ℬ' ⊆ ℬ) :
    AliceWinsSingleGame 𝒜' ℬ' :=
  let ⟨σ, hσ⟩ := h; ⟨⟨σ.move, fun l ↦ h𝒜 (σ.move_mem l)⟩, fun b hb hr ↦ hσ b hb (hℬ hr)⟩

variable (α) in
/-- A strategy for Bob (Player II) in $G_1(\mathcal{A}, \mathcal{B})$: Bob responds to any finite
history `[A_0, ..., A_n]` of Alice's moves with a point of $\alpha$. -/
@[ext]
structure SingleGameBobStrategy where
  /-- Bob's point selection in response to Alice's finite move history `[A_0, ..., A_n]`. -/
  move : List (Set α) → α

namespace SingleGameBobStrategy

/-- On an inhabited type $\alpha$, the constant default move defines a `SingleGameBobStrategy`. -/
instance instInhabited [Inhabited α] : Inhabited (SingleGameBobStrategy α) := ⟨⟨fun _ ↦ default⟩⟩

/-- A Bob strategy $\tau$ in $G_1(\mathcal{A}, \mathcal{B})$ is *winning* if $\mathcal{A}$ is
nonempty and against every sequence $A : \mathbb{N} \to \mathcal{A}$ of Alice moves, Bob's
responses satisfy $b_n \in A_n$ for all $n$ and $\{b_n : n \in \mathbb{N}\} \in \mathcal{B}$. -/
def IsWinning (τ : SingleGameBobStrategy α) (𝒜 ℬ : Set (Set α)) : Prop :=
  𝒜.Nonempty ∧ ∀ A : ℕ → Set α, (∀ n, A n ∈ 𝒜) →
    (∀ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i)) ∈ A n) ∧
      Set.range (fun n ↦ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))) ∈ ℬ

theorem isWinning_def (τ : SingleGameBobStrategy α) (𝒜 ℬ : Set (Set α)) :
    τ.IsWinning 𝒜 ℬ = (𝒜.Nonempty ∧ ∀ A : ℕ → Set α, (∀ n, A n ∈ 𝒜) →
      (∀ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i)) ∈ A n) ∧
        Set.range (fun n ↦ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))) ∈ ℬ) := by rfl

@[simp, grind =] theorem isWinning_iff {τ : SingleGameBobStrategy α} :
    τ.IsWinning 𝒜 ℬ ↔ 𝒜.Nonempty ∧ ∀ A : ℕ → Set α, (∀ n, A n ∈ 𝒜) →
      (∀ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i)) ∈ A n) ∧
        Set.range (fun n ↦ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))) ∈ ℬ := by rfl

/-- If $\tau$ is winning for Bob in $G_1(\mathcal{A}, \mathcal{B})$, then no Alice strategy
$\sigma$ is winning. -/
theorem IsWinning.not_isWinning {τ : SingleGameBobStrategy α} (hτ : τ.IsWinning 𝒜 ℬ)
    (σ : SingleGameAliceStrategy 𝒜) : ¬ σ.IsWinning ℬ := by
  intro hσ
  obtain ⟨hb, hrng⟩ := hτ.2 (playAlice σ.move τ.move) fun _ ↦ σ.move_mem _
  simp_rw [moveB_ofFn_succ_playAlice] at hb hrng
  exact hσ (playBob σ.move τ.move) (fun n ↦ (moveA_ofFn_playBob σ.move τ.move n).symm ▸ hb n) hrng

end SingleGameBobStrategy

/-- Bob wins $G_1(\mathcal{A}, \mathcal{B})$ if he possesses a winning strategy. -/
def BobWinsSingleGame (𝒜 ℬ : Set (Set α)) : Prop :=
  ∃ τ : SingleGameBobStrategy α, τ.IsWinning 𝒜 ℬ

theorem bobWinsSingleGame_def (𝒜 ℬ : Set (Set α)) :
    BobWinsSingleGame 𝒜 ℬ = ∃ τ : SingleGameBobStrategy α, τ.IsWinning 𝒜 ℬ := by rfl

@[simp, grind =] theorem bobWinsSingleGame_iff :
    BobWinsSingleGame 𝒜 ℬ ↔ ∃ τ : SingleGameBobStrategy α, τ.IsWinning 𝒜 ℬ := by rfl

/-- `BobWinsSingleGame` is contravariant in nonempty $\mathcal{A}$ and covariant in $\mathcal{B}$.
-/
theorem BobWinsSingleGame.mono (h : BobWinsSingleGame 𝒜 ℬ) (h𝒜' : 𝒜'.Nonempty) (h𝒜 : 𝒜' ⊆ 𝒜)
    (hℬ : ℬ ⊆ ℬ') : BobWinsSingleGame 𝒜' ℬ' :=
  let ⟨τ, _, hτ⟩ := h; ⟨τ, h𝒜', fun A hA ↦ let ⟨hm, hr⟩ := hτ A fun n ↦ h𝒜 (hA n); ⟨hm, hℬ hr⟩⟩

/-- `BobWinsSingleGame` is monotone in the target family $\mathcal{B}$. -/
theorem BobWinsSingleGame.mono_right (h : BobWinsSingleGame 𝒜 ℬ) (hℬ : ℬ ⊆ ℬ') :
    BobWinsSingleGame 𝒜 ℬ' := let ⟨_, hne, _⟩ := h; h.mono hne Subset.rfl hℬ

/-- $G_1(\mathcal{A}, \mathcal{B})$ is *indeterminate* if neither player has a winning strategy. -/
def IsSingleGameIndeterminate (𝒜 ℬ : Set (Set α)) : Prop :=
  ¬ AliceWinsSingleGame 𝒜 ℬ ∧ ¬ BobWinsSingleGame 𝒜 ℬ

theorem isSingleGameIndeterminate_def (𝒜 ℬ : Set (Set α)) :
    IsSingleGameIndeterminate 𝒜 ℬ = (¬ AliceWinsSingleGame 𝒜 ℬ ∧ ¬ BobWinsSingleGame 𝒜 ℬ) := by rfl

@[simp, grind =] theorem isSingleGameIndeterminate_iff :
    IsSingleGameIndeterminate 𝒜 ℬ ↔ ¬ AliceWinsSingleGame 𝒜 ℬ ∧ ¬ BobWinsSingleGame 𝒜 ℬ := by rfl

/-- Mutual exclusion in $G_1(\mathcal{A}, \mathcal{B})$: Bob winning precludes Alice winning. -/
theorem BobWinsSingleGame.not_aliceWinsSingleGame (h : BobWinsSingleGame 𝒜 ℬ) :
    ¬ AliceWinsSingleGame 𝒜 ℬ := let ⟨_, hτ⟩ := h; fun ⟨σ, hσ⟩ ↦ hτ.not_isWinning σ hσ

/-- Mutual exclusion in $G_1(\mathcal{A}, \mathcal{B})$: Alice winning precludes Bob winning. -/
theorem AliceWinsSingleGame.not_bobWinsSingleGame (h : AliceWinsSingleGame 𝒜 ℬ) :
    ¬ BobWinsSingleGame 𝒜 ℬ := fun hB ↦ hB.not_aliceWinsSingleGame h

end SingleGame

/-! ### Finite-selection game $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$ -/
section FinGame
variable {α : Type*} {𝒜 𝒜' ℬ ℬ' : Set (Set α)}

/-- A strategy for Alice (Player I) in $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$: Alice responds
to any finite history `[B_0, ..., B_{n-1}]` of Bob's moves with a member of $\mathcal{A}$. -/
@[ext]
structure FinGameAliceStrategy (𝒜 : Set (Set α)) where
  /-- Alice's response in $\mathcal{A}$ to Bob's finite move history `[B_0, ..., B_{n-1}]`. -/
  move : List (Set α) → Set α
  /-- Every move played by Alice belongs to $\mathcal{A}$. -/
  move_mem : ∀ h : List (Set α), move h ∈ 𝒜

namespace FinGameAliceStrategy

/-- When $\mathcal{A} = \emptyset$, Alice has no strategy in
$G_{\mathrm{fin}}(\emptyset, \mathcal{B})$. -/
instance instIsEmptyEmpty : IsEmpty (FinGameAliceStrategy (∅ : Set (Set α))) :=
  ⟨fun σ ↦ σ.move_mem []⟩

/-- An Alice strategy $\sigma$ in $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$ is *winning* if
every legal counterplay $B : \mathbb{N} \to \mathcal{P}(\alpha)$ of finite subsets by Bob satisfies
$\bigcup_{n \in \mathbb{N}} B_n \notin \mathcal{B}$. -/
def IsWinning (σ : FinGameAliceStrategy 𝒜) (ℬ : Set (Set α)) : Prop :=
  ∀ B : ℕ → Set α,
    (∀ n, B n ⊆ σ.move (List.ofFn (fun i : Fin n ↦ B i)) ∧ (B n).Finite) → (⋃ n, B n) ∉ ℬ

theorem isWinning_def (σ : FinGameAliceStrategy 𝒜) (ℬ : Set (Set α)) :
    σ.IsWinning ℬ = (∀ B : ℕ → Set α,
      (∀ n, B n ⊆ σ.move (List.ofFn (fun i : Fin n ↦ B i)) ∧ (B n).Finite) →
        (⋃ n, B n) ∉ ℬ) := by rfl

@[simp, grind =] theorem isWinning_iff {σ : FinGameAliceStrategy 𝒜} :
    σ.IsWinning ℬ ↔ ∀ B : ℕ → Set α,
      (∀ n, B n ⊆ σ.move (List.ofFn (fun i : Fin n ↦ B i)) ∧ (B n).Finite) →
        (⋃ n, B n) ∉ ℬ := by rfl

end FinGameAliceStrategy

/-- Alice wins $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$ if she possesses a winning strategy. -/
def AliceWinsFinGame (𝒜 ℬ : Set (Set α)) : Prop :=
  ∃ σ : FinGameAliceStrategy 𝒜, σ.IsWinning ℬ

theorem aliceWinsFinGame_def (𝒜 ℬ : Set (Set α)) :
    AliceWinsFinGame 𝒜 ℬ = ∃ σ : FinGameAliceStrategy 𝒜, σ.IsWinning ℬ := by rfl

@[simp, grind =] theorem aliceWinsFinGame_iff :
    AliceWinsFinGame 𝒜 ℬ ↔ ∃ σ : FinGameAliceStrategy 𝒜, σ.IsWinning ℬ := by rfl

/-- `AliceWinsFinGame` is covariant in $\mathcal{A}$ and contravariant in $\mathcal{B}$. -/
theorem AliceWinsFinGame.mono (h : AliceWinsFinGame 𝒜 ℬ) (h𝒜 : 𝒜 ⊆ 𝒜') (hℬ : ℬ' ⊆ ℬ) :
    AliceWinsFinGame 𝒜' ℬ' :=
  let ⟨σ, hσ⟩ := h; ⟨⟨σ.move, fun l ↦ h𝒜 (σ.move_mem l)⟩, fun B hB hun ↦ hσ B hB (hℬ hun)⟩

variable (α) in
/-- A strategy for Bob (Player II) in $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$: Bob responds to
any finite history `[A_0, ..., A_n]` of Alice's moves with a subset of $\alpha$. -/
@[ext]
structure FinGameBobStrategy where
  /-- Bob's subset selection in response to Alice's finite move history `[A_0, ..., A_n]`. -/
  move : List (Set α) → Set α

namespace FinGameBobStrategy

/-- The empty-move strategy inhabits `FinGameBobStrategy α` on every type $\alpha$. -/
instance instInhabited : Inhabited (FinGameBobStrategy α) := ⟨⟨fun _ ↦ ∅⟩⟩

/-- A Bob strategy $\tau$ in $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$ is *winning* if
$\mathcal{A}$ is nonempty and against every sequence $A : \mathbb{N} \to \mathcal{A}$ of Alice
moves, Bob's responses $B_n$ are finite subsets of $A_n$ with $\bigcup_{n \in \mathbb{N}} B_n \in
\mathcal{B}$. -/
def IsWinning (τ : FinGameBobStrategy α) (𝒜 ℬ : Set (Set α)) : Prop :=
  𝒜.Nonempty ∧ ∀ A : ℕ → Set α, (∀ n, A n ∈ 𝒜) →
    (∀ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i)) ⊆ A n ∧
      (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))).Finite) ∧
      (⋃ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))) ∈ ℬ

theorem isWinning_def (τ : FinGameBobStrategy α) (𝒜 ℬ : Set (Set α)) :
    τ.IsWinning 𝒜 ℬ = (𝒜.Nonempty ∧ ∀ A : ℕ → Set α, (∀ n, A n ∈ 𝒜) →
      (∀ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i)) ⊆ A n ∧
        (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))).Finite) ∧
        (⋃ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))) ∈ ℬ) := by rfl

@[simp, grind =] theorem isWinning_iff {τ : FinGameBobStrategy α} :
    τ.IsWinning 𝒜 ℬ ↔ 𝒜.Nonempty ∧ ∀ A : ℕ → Set α, (∀ n, A n ∈ 𝒜) →
      (∀ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i)) ⊆ A n ∧
        (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))).Finite) ∧
        (⋃ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))) ∈ ℬ := by rfl

/-- If $\tau$ is winning for Bob in $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$, then no Alice
strategy $\sigma$ is winning. -/
theorem IsWinning.not_isWinning {τ : FinGameBobStrategy α} (hτ : τ.IsWinning 𝒜 ℬ)
    (σ : FinGameAliceStrategy 𝒜) : ¬ σ.IsWinning ℬ := by
  intro hσ
  obtain ⟨hB, hun⟩ := hτ.2 (playAlice σ.move τ.move) fun _ ↦ σ.move_mem _
  simp_rw [moveB_ofFn_succ_playAlice] at hB hun
  exact hσ (playBob σ.move τ.move)
    (fun n ↦ ⟨(moveA_ofFn_playBob σ.move τ.move n).symm ▸ (hB n).1, (hB n).2⟩) hun

end FinGameBobStrategy

/-- Bob wins $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$ if he possesses a winning strategy. -/
def BobWinsFinGame (𝒜 ℬ : Set (Set α)) : Prop :=
  ∃ τ : FinGameBobStrategy α, τ.IsWinning 𝒜 ℬ

theorem bobWinsFinGame_def (𝒜 ℬ : Set (Set α)) :
    BobWinsFinGame 𝒜 ℬ = ∃ τ : FinGameBobStrategy α, τ.IsWinning 𝒜 ℬ := by rfl

@[simp, grind =] theorem bobWinsFinGame_iff :
    BobWinsFinGame 𝒜 ℬ ↔ ∃ τ : FinGameBobStrategy α, τ.IsWinning 𝒜 ℬ := by rfl

/-- `BobWinsFinGame` is contravariant in nonempty $\mathcal{A}$ and covariant in $\mathcal{B}$. -/
theorem BobWinsFinGame.mono (h : BobWinsFinGame 𝒜 ℬ) (h𝒜' : 𝒜'.Nonempty) (h𝒜 : 𝒜' ⊆ 𝒜)
    (hℬ : ℬ ⊆ ℬ') : BobWinsFinGame 𝒜' ℬ' :=
  let ⟨τ, _, hτ⟩ := h; ⟨τ, h𝒜', fun A hA ↦ let ⟨hm, hun⟩ := hτ A fun n ↦ h𝒜 (hA n); ⟨hm, hℬ hun⟩⟩

/-- `BobWinsFinGame` is monotone in the target family $\mathcal{B}$. -/
theorem BobWinsFinGame.mono_right (h : BobWinsFinGame 𝒜 ℬ) (hℬ : ℬ ⊆ ℬ') :
    BobWinsFinGame 𝒜 ℬ' := let ⟨_, hne, _⟩ := h; h.mono hne Subset.rfl hℬ

/-- $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$ is *indeterminate* if neither player has a winning
strategy. -/
def IsFinGameIndeterminate (𝒜 ℬ : Set (Set α)) : Prop :=
  ¬ AliceWinsFinGame 𝒜 ℬ ∧ ¬ BobWinsFinGame 𝒜 ℬ

theorem isFinGameIndeterminate_def (𝒜 ℬ : Set (Set α)) :
    IsFinGameIndeterminate 𝒜 ℬ = (¬ AliceWinsFinGame 𝒜 ℬ ∧ ¬ BobWinsFinGame 𝒜 ℬ) := by rfl

@[simp, grind =] theorem isFinGameIndeterminate_iff :
    IsFinGameIndeterminate 𝒜 ℬ ↔ ¬ AliceWinsFinGame 𝒜 ℬ ∧ ¬ BobWinsFinGame 𝒜 ℬ := by rfl

/-- Mutual exclusion in $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$: Bob winning precludes Alice
winning. -/
theorem BobWinsFinGame.not_aliceWinsFinGame (h : BobWinsFinGame 𝒜 ℬ) :
    ¬ AliceWinsFinGame 𝒜 ℬ := let ⟨_, hτ⟩ := h; fun ⟨σ, hσ⟩ ↦ hτ.not_isWinning σ hσ

/-- Mutual exclusion in $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$: Alice winning precludes Bob
winning. -/
theorem AliceWinsFinGame.not_bobWinsFinGame (h : AliceWinsFinGame 𝒜 ℬ) :
    ¬ BobWinsFinGame 𝒜 ℬ := fun hB ↦ hB.not_aliceWinsFinGame h

end FinGame

/-! ### Exact-$k$ finite-selection game $G_k(\mathcal{A}, \mathcal{B})$ -/
section CardGame
variable {α : Type*} {𝒜 𝒜' ℬ ℬ' : Set (Set α)} {k : ℕ}

/-- A strategy for Alice (Player I) in $G_k(\mathcal{A}, \mathcal{B})$: Alice responds to any
finite history `[B_0, ..., B_{n-1}]` of Bob's moves with a member of $\mathcal{A}$. -/
@[ext]
structure CardGameAliceStrategy (𝒜 : Set (Set α)) where
  /-- Alice's response in $\mathcal{A}$ to Bob's finite move history `[B_0, ..., B_{n-1}]`. -/
  move : List (Set α) → Set α
  /-- Every move played by Alice belongs to $\mathcal{A}$. -/
  move_mem : ∀ h : List (Set α), move h ∈ 𝒜

namespace CardGameAliceStrategy

/-- When $\mathcal{A} = \emptyset$, Alice has no strategy in $G_k(\emptyset, \mathcal{B})$. -/
instance instIsEmptyEmpty : IsEmpty (CardGameAliceStrategy (∅ : Set (Set α))) :=
  ⟨fun σ ↦ σ.move_mem []⟩

/-- An Alice strategy $\sigma$ in $G_k(\mathcal{A}, \mathcal{B})$ is *winning* if every counterplay
$B : \mathbb{N} \to \mathcal{P}(\alpha)$ by Bob consisting of finite subsets $B_n \subseteq A_n$ of
cardinality $|B_n| = k$ satisfies $\bigcup_{n \in \mathbb{N}} B_n \notin \mathcal{B}$. -/
def IsWinning (σ : CardGameAliceStrategy 𝒜) (ℬ : Set (Set α)) (k : ℕ) : Prop :=
  ∀ B : ℕ → Set α,
    (∀ n, B n ⊆ σ.move (List.ofFn (fun i : Fin n ↦ B i)) ∧ (B n).Finite ∧ (B n).ncard = k) →
      (⋃ n, B n) ∉ ℬ

theorem isWinning_def (σ : CardGameAliceStrategy 𝒜) (ℬ : Set (Set α)) (k : ℕ) :
    σ.IsWinning ℬ k = (∀ B : ℕ → Set α,
      (∀ n, B n ⊆ σ.move (List.ofFn (fun i : Fin n ↦ B i)) ∧ (B n).Finite ∧ (B n).ncard = k) →
        (⋃ n, B n) ∉ ℬ) := by rfl

@[simp, grind =] theorem isWinning_iff {σ : CardGameAliceStrategy 𝒜} :
    σ.IsWinning ℬ k ↔ ∀ B : ℕ → Set α,
      (∀ n, B n ⊆ σ.move (List.ofFn (fun i : Fin n ↦ B i)) ∧ (B n).Finite ∧ (B n).ncard = k) →
        (⋃ n, B n) ∉ ℬ := by rfl

end CardGameAliceStrategy

/-- Alice wins $G_k(\mathcal{A}, \mathcal{B})$ if she possesses a winning strategy for $k$. -/
def AliceWinsCardGame (𝒜 ℬ : Set (Set α)) (k : ℕ) : Prop :=
  ∃ σ : CardGameAliceStrategy 𝒜, σ.IsWinning ℬ k

theorem aliceWinsCardGame_def (𝒜 ℬ : Set (Set α)) (k : ℕ) :
    AliceWinsCardGame 𝒜 ℬ k = ∃ σ : CardGameAliceStrategy 𝒜, σ.IsWinning ℬ k := by rfl

@[simp, grind =] theorem aliceWinsCardGame_iff :
    AliceWinsCardGame 𝒜 ℬ k ↔ ∃ σ : CardGameAliceStrategy 𝒜, σ.IsWinning ℬ k := by rfl

/-- `AliceWinsCardGame` is covariant in $\mathcal{A}$ and contravariant in $\mathcal{B}$. -/
theorem AliceWinsCardGame.mono (h : AliceWinsCardGame 𝒜 ℬ k) (h𝒜 : 𝒜 ⊆ 𝒜') (hℬ : ℬ' ⊆ ℬ) :
    AliceWinsCardGame 𝒜' ℬ' k :=
  let ⟨σ, hσ⟩ := h; ⟨⟨σ.move, fun l ↦ h𝒜 (σ.move_mem l)⟩, fun B hB hun ↦ hσ B hB (hℬ hun)⟩

variable (α) in
/-- A strategy for Bob (Player II) in $G_k(\mathcal{A}, \mathcal{B})$: Bob responds to any finite
history `[A_0, ..., A_n]` of Alice's moves with a subset of $\alpha$. -/
@[ext]
structure CardGameBobStrategy where
  /-- Bob's subset selection in response to Alice's finite move history `[A_0, ..., A_n]`. -/
  move : List (Set α) → Set α

namespace CardGameBobStrategy

/-- The empty-move strategy inhabits `CardGameBobStrategy α` on every type $\alpha$. -/
instance instInhabited : Inhabited (CardGameBobStrategy α) := ⟨⟨fun _ ↦ ∅⟩⟩

/-- A Bob strategy $\tau$ in $G_k(\mathcal{A}, \mathcal{B})$ is *winning* if $\mathcal{A}$ is
nonempty and against every sequence $A : \mathbb{N} \to \mathcal{A}$ of Alice moves, Bob's
responses $B_n$ are finite subsets of $A_n$ of cardinality $|B_n| = k$ satisfying
$\bigcup_{n \in \mathbb{N}} B_n \in \mathcal{B}$. -/
def IsWinning (τ : CardGameBobStrategy α) (𝒜 ℬ : Set (Set α)) (k : ℕ) : Prop :=
  𝒜.Nonempty ∧ ∀ A : ℕ → Set α, (∀ n, A n ∈ 𝒜) →
    (∀ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i)) ⊆ A n ∧
      (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))).Finite ∧
      (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))).ncard = k) ∧
      (⋃ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))) ∈ ℬ

theorem isWinning_def (τ : CardGameBobStrategy α) (𝒜 ℬ : Set (Set α)) (k : ℕ) :
    τ.IsWinning 𝒜 ℬ k = (𝒜.Nonempty ∧ ∀ A : ℕ → Set α, (∀ n, A n ∈ 𝒜) →
      (∀ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i)) ⊆ A n ∧
        (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))).Finite ∧
        (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))).ncard = k) ∧
        (⋃ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))) ∈ ℬ) := by rfl

@[simp, grind =] theorem isWinning_iff {τ : CardGameBobStrategy α} :
    τ.IsWinning 𝒜 ℬ k ↔ 𝒜.Nonempty ∧ ∀ A : ℕ → Set α, (∀ n, A n ∈ 𝒜) →
      (∀ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i)) ⊆ A n ∧
        (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))).Finite ∧
        (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))).ncard = k) ∧
        (⋃ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))) ∈ ℬ := by rfl

/-- If $\tau$ is winning for Bob in $G_k(\mathcal{A}, \mathcal{B})$, then no Alice strategy
$\sigma$ is winning. -/
theorem IsWinning.not_isWinning {τ : CardGameBobStrategy α} (hτ : τ.IsWinning 𝒜 ℬ k)
    (σ : CardGameAliceStrategy 𝒜) : ¬ σ.IsWinning ℬ k := by
  intro hσ
  obtain ⟨hB, hun⟩ := hτ.2 (playAlice σ.move τ.move) fun _ ↦ σ.move_mem _
  simp_rw [moveB_ofFn_succ_playAlice] at hB hun
  exact hσ (playBob σ.move τ.move)
    (fun n ↦ ⟨(moveA_ofFn_playBob σ.move τ.move n).symm ▸ (hB n).1, (hB n).2⟩) hun

end CardGameBobStrategy

/-- Bob wins $G_k(\mathcal{A}, \mathcal{B})$ if he possesses a winning strategy for $k$. -/
def BobWinsCardGame (𝒜 ℬ : Set (Set α)) (k : ℕ) : Prop :=
  ∃ τ : CardGameBobStrategy α, τ.IsWinning 𝒜 ℬ k

theorem bobWinsCardGame_def (𝒜 ℬ : Set (Set α)) (k : ℕ) :
    BobWinsCardGame 𝒜 ℬ k = ∃ τ : CardGameBobStrategy α, τ.IsWinning 𝒜 ℬ k := by rfl

@[simp, grind =] theorem bobWinsCardGame_iff :
    BobWinsCardGame 𝒜 ℬ k ↔ ∃ τ : CardGameBobStrategy α, τ.IsWinning 𝒜 ℬ k := by rfl

/-- `BobWinsCardGame` is contravariant in nonempty $\mathcal{A}$ and covariant in $\mathcal{B}$. -/
theorem BobWinsCardGame.mono (h : BobWinsCardGame 𝒜 ℬ k) (h𝒜' : 𝒜'.Nonempty) (h𝒜 : 𝒜' ⊆ 𝒜)
    (hℬ : ℬ ⊆ ℬ') : BobWinsCardGame 𝒜' ℬ' k :=
  let ⟨τ, _, hτ⟩ := h; ⟨τ, h𝒜', fun A hA ↦ let ⟨hm, hun⟩ := hτ A fun n ↦ h𝒜 (hA n); ⟨hm, hℬ hun⟩⟩

/-- `BobWinsCardGame` is monotone in the target family $\mathcal{B}$. -/
theorem BobWinsCardGame.mono_right (h : BobWinsCardGame 𝒜 ℬ k) (hℬ : ℬ ⊆ ℬ') :
    BobWinsCardGame 𝒜 ℬ' k := let ⟨_, hne, _⟩ := h; h.mono hne Subset.rfl hℬ

/-- $G_k(\mathcal{A}, \mathcal{B})$ is *indeterminate* if neither player has a winning strategy. -/
def IsCardGameIndeterminate (𝒜 ℬ : Set (Set α)) (k : ℕ) : Prop :=
  ¬ AliceWinsCardGame 𝒜 ℬ k ∧ ¬ BobWinsCardGame 𝒜 ℬ k

theorem isCardGameIndeterminate_def (𝒜 ℬ : Set (Set α)) (k : ℕ) :
    IsCardGameIndeterminate 𝒜 ℬ k = (¬ AliceWinsCardGame 𝒜 ℬ k ∧ ¬ BobWinsCardGame 𝒜 ℬ k) := by rfl

@[simp, grind =] theorem isCardGameIndeterminate_iff :
    IsCardGameIndeterminate 𝒜 ℬ k ↔ ¬ AliceWinsCardGame 𝒜 ℬ k ∧ ¬ BobWinsCardGame 𝒜 ℬ k := by rfl

/-- Mutual exclusion in $G_k(\mathcal{A}, \mathcal{B})$: Bob winning precludes Alice winning. -/
theorem BobWinsCardGame.not_aliceWinsCardGame (h : BobWinsCardGame 𝒜 ℬ k) :
    ¬ AliceWinsCardGame 𝒜 ℬ k := let ⟨_, hτ⟩ := h; fun ⟨σ, hσ⟩ ↦ hτ.not_isWinning σ hσ

/-- Mutual exclusion in $G_k(\mathcal{A}, \mathcal{B})$: Alice winning precludes Bob winning. -/
theorem AliceWinsCardGame.not_bobWinsCardGame (h : AliceWinsCardGame 𝒜 ℬ k) :
    ¬ BobWinsCardGame 𝒜 ℬ k := fun hB ↦ hB.not_aliceWinsCardGame h

end CardGame

/-! ### Scheepers' general game-to-selection hierarchy -/
section GameToSelection
variable {α : Type*} {𝒜 ℬ : Set (Set α)}

/-- If Bob wins $G_1(\mathcal{A}, \mathcal{B})$, then Bob wins
$G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$ by playing singleton sets. -/
theorem BobWinsSingleGame.bobWinsFinGame (h : BobWinsSingleGame 𝒜 ℬ) : BobWinsFinGame 𝒜 ℬ := by
  obtain ⟨τ, hne, hτ⟩ := h
  refine ⟨⟨fun l ↦ {τ.move l}⟩, hne, fun A hA ↦ ?_⟩
  obtain ⟨hb, hrng⟩ := hτ A hA
  exact ⟨fun n ↦ ⟨singleton_subset_iff.mpr (hb n), finite_singleton _⟩,
    by simpa only [iUnion_singleton_eq_range] using hrng⟩

/-- If Alice wins $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$, then Alice wins
$G_1(\mathcal{A}, \mathcal{B})$ by viewing Bob's singletons as finite-set moves. -/
theorem AliceWinsFinGame.aliceWinsSingleGame (h : AliceWinsFinGame 𝒜 ℬ) :
    AliceWinsSingleGame 𝒜 ℬ := by
  obtain ⟨σ, hσ⟩ := h
  let σ' : SingleGameAliceStrategy 𝒜 :=
    ⟨fun l ↦ σ.move (l.map fun x ↦ ({x} : Set α)), fun _ ↦ σ.move_mem _⟩
  refine ⟨σ', fun b hb ↦ ?_⟩
  have hB : ∀ n, ({b n} : Set α) ⊆ σ.move (List.ofFn (fun i : Fin n ↦ ({b i} : Set α))) ∧
      ({b n} : Set α).Finite := fun n ↦ by
    refine ⟨singleton_subset_iff.mpr ?_, finite_singleton _⟩
    have hbn : b n ∈ σ.move ((List.ofFn (fun i : Fin n ↦ b i)).map fun x ↦ ({x} : Set α)) := hb n
    rwa [List.map_ofFn] at hbn
  simpa only [iUnion_singleton_eq_range] using hσ (fun n ↦ {b n}) hB

/-- Contrapositive of `AliceWinsFinGame.aliceWinsSingleGame`: if Alice has no winning strategy in
$G_1(\mathcal{A}, \mathcal{B})$, then she has none in
$G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$. -/
theorem not_aliceWinsFinGame_of_not_aliceWinsSingleGame (h : ¬ AliceWinsSingleGame 𝒜 ℬ) :
    ¬ AliceWinsFinGame 𝒜 ℬ := fun hF ↦ h hF.aliceWinsSingleGame

/-- If Alice has no winning strategy in $G_1(\mathcal{A}, \mathcal{B})$, then the selection
principle $S_1(\mathcal{A}, \mathcal{B})$ holds. -/
theorem hasSingleSelection_of_not_aliceWinsSingleGame (h : ¬ AliceWinsSingleGame 𝒜 ℬ) :
    HasSingleSelection 𝒜 ℬ :=
  hasSingleSelection_iff.mpr fun U hU ↦ by
    have hnot : ¬ (⟨fun l ↦ U l.length, fun l ↦ hU l.length⟩ :
        SingleGameAliceStrategy 𝒜).IsWinning ℬ := fun hwin ↦ h ⟨_, hwin⟩
    rw [SingleGameAliceStrategy.isWinning_iff] at hnot
    push Not at hnot
    obtain ⟨b, hb, hrng⟩ := hnot
    exact ⟨b, fun n ↦ by simpa only [List.length_ofFn] using hb n, hrng⟩

/-- If Bob wins $G_1(\mathcal{A}, \mathcal{B})$, then $S_1(\mathcal{A}, \mathcal{B})$ holds. -/
theorem BobWinsSingleGame.hasSingleSelection (h : BobWinsSingleGame 𝒜 ℬ) :
    HasSingleSelection 𝒜 ℬ :=
  hasSingleSelection_of_not_aliceWinsSingleGame h.not_aliceWinsSingleGame

/-- If Alice has no winning strategy in $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$, then the
selection principle $S_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$ holds. -/
theorem hasFinSelection_of_not_aliceWinsFinGame (h : ¬ AliceWinsFinGame 𝒜 ℬ) :
    HasFinSelection 𝒜 ℬ :=
  hasFinSelection_iff.mpr fun U hU ↦ by
    have hnot : ¬ (⟨fun l ↦ U l.length, fun l ↦ hU l.length⟩ :
        FinGameAliceStrategy 𝒜).IsWinning ℬ := fun hwin ↦ h ⟨_, hwin⟩
    rw [FinGameAliceStrategy.isWinning_iff] at hnot
    push Not at hnot
    obtain ⟨B, hB, hun⟩ := hnot
    exact ⟨B, fun n ↦ by simpa only [List.length_ofFn] using hB n, hun⟩

/-- If Bob wins $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$, then
$S_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$ holds. -/
theorem BobWinsFinGame.hasFinSelection (h : BobWinsFinGame 𝒜 ℬ) : HasFinSelection 𝒜 ℬ :=
  hasFinSelection_of_not_aliceWinsFinGame h.not_aliceWinsFinGame

end GameToSelection

/-! ### Exact-$k$ game reductions and block-padding equivalences -/
section CardGameReductions
variable {α : Type*} {𝒜 ℬ : Set (Set α)} {k : ℕ}

private noncomputable def extractPoint (S : Set α) : Option α := by
  classical exact if h : S.Nonempty then some h.some else none

private lemma extractPoint_singleton (x : α) : extractPoint ({x} : Set α) = some x := by
  classical
  have hne : ({x} : Set α).Nonempty := singleton_nonempty x
  have hmem : hne.some = x := mem_singleton_iff.mp hne.some_mem
  simp [extractPoint, hne, hmem]

/-- For nonempty $\mathcal{A}$, Alice wins $G_0(\mathcal{A}, \mathcal{B})$ if and only if
$\emptyset \notin \mathcal{B}$. -/
theorem aliceWinsCardGame_zero_iff (h𝒜 : 𝒜.Nonempty) : AliceWinsCardGame 𝒜 ℬ 0 ↔ ∅ ∉ ℬ := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hwin := hσ (fun _ ↦ ∅) fun _ ↦ ⟨empty_subset _, finite_empty, ncard_empty α⟩
    rwa [iUnion_empty] at hwin
  · intro hempty
    obtain ⟨A₀, hA₀⟩ := h𝒜
    refine ⟨⟨fun _ ↦ A₀, fun _ ↦ hA₀⟩, fun B hB ↦ ?_⟩
    have hBeq : ∀ n, B n = ∅ := fun n ↦ (ncard_eq_zero (hB n).2.1).mp (hB n).2.2
    simpa only [hBeq, iUnion_empty] using hempty

/-- For nonempty $\mathcal{A}$, Bob wins $G_0(\mathcal{A}, \mathcal{B})$ if and only if
$\emptyset \in \mathcal{B}$. -/
theorem bobWinsCardGame_zero_iff (h𝒜 : 𝒜.Nonempty) : BobWinsCardGame 𝒜 ℬ 0 ↔ ∅ ∈ ℬ := by
  constructor
  · rintro ⟨τ, _, hτ⟩
    obtain ⟨A₀, hA₀⟩ := h𝒜
    obtain ⟨hB, hun⟩ := hτ (fun _ ↦ A₀) fun _ ↦ hA₀
    have hBeq : ∀ n, τ.move (List.ofFn (fun _ : Fin (n + 1) ↦ A₀)) = ∅ :=
      fun n ↦ (ncard_eq_zero (hB n).2.1).mp (hB n).2.2
    simpa only [hBeq, iUnion_empty] using hun
  · intro hempty
    exact ⟨⟨fun _ ↦ ∅⟩, h𝒜, fun _ _ ↦
      ⟨fun _ ↦ ⟨empty_subset _, finite_empty, ncard_empty α⟩,
        by simpa only [iUnion_empty] using hempty⟩⟩

/-- Alice wins $G_1^{\mathrm{card}}(\mathcal{A}, \mathcal{B})$ ($k = 1$) if and only if Alice wins
the single-selection game $G_1(\mathcal{A}, \mathcal{B})$. -/
theorem aliceWinsCardGame_one_iff : AliceWinsCardGame 𝒜 ℬ 1 ↔ AliceWinsSingleGame 𝒜 ℬ := by
  constructor
  · rintro ⟨σ, hσ⟩
    let σ' : SingleGameAliceStrategy 𝒜 :=
      ⟨fun l ↦ σ.move (l.map fun x ↦ ({x} : Set α)), fun _ ↦ σ.move_mem _⟩
    refine ⟨σ', fun b hb ↦ ?_⟩
    have hB : ∀ n, ({b n} : Set α) ⊆ σ.move (List.ofFn (fun i : Fin n ↦ ({b i} : Set α))) ∧
        ({b n} : Set α).Finite ∧ ({b n} : Set α).ncard = 1 := fun n ↦ by
      refine ⟨singleton_subset_iff.mpr ?_, finite_singleton _, ncard_singleton _⟩
      have hbn : b n ∈ σ.move ((List.ofFn (fun i : Fin n ↦ b i)).map fun x ↦ ({x} : Set α)) := hb n
      rwa [List.map_ofFn] at hbn
    simpa only [iUnion_singleton_eq_range] using hσ (fun n ↦ {b n}) hB
  · rintro ⟨σ, hσ⟩
    let σ' : CardGameAliceStrategy 𝒜 :=
      ⟨fun l ↦ σ.move (l.filterMap extractPoint), fun _ ↦ σ.move_mem _⟩
    refine ⟨σ', fun B hB ↦ ?_⟩
    have hsing : ∀ n, ∃ x, B n = {x} := fun n ↦ by
      rw [← encard_eq_one, ← (hB n).2.1.cast_ncard_eq, (hB n).2.2]; rfl
    choose b hb using hsing
    have hfilt : ∀ n, (List.ofFn (fun i : Fin n ↦ B i)).filterMap extractPoint =
        List.ofFn (fun i : Fin n ↦ b i) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.ofFn_succ', List.concat_eq_append, List.filterMap_append]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih, hb n, List.filterMap_cons_some (extractPoint_singleton (b n)),
          List.filterMap_nil, List.ofFn_succ', List.concat_eq_append]
        rfl
    have hb_mem : ∀ n, b n ∈ σ.move (List.ofFn (fun i : Fin n ↦ b i)) := fun n ↦ by
      rw [← hfilt n]; exact (hB n).1 (hb n ▸ mem_singleton (b n))
    have hun_eq : (⋃ n, B n) = Set.range b := by simp_rw [hb, iUnion_singleton_eq_range]
    exact hun_eq ▸ hσ b hb_mem

/-- Bob wins $G_1^{\mathrm{card}}(\mathcal{A}, \mathcal{B})$ ($k = 1$) if and only if Bob wins the
single-selection game $G_1(\mathcal{A}, \mathcal{B})$. -/
theorem bobWinsCardGame_one_iff : BobWinsCardGame 𝒜 ℬ 1 ↔ BobWinsSingleGame 𝒜 ℬ := by
  classical
  constructor
  · rintro ⟨τ, ⟨A₀, hA₀⟩, hτ⟩
    have h0 := (hτ (fun _ ↦ A₀) fun _ ↦ hA₀).1 0
    obtain ⟨x₀, _⟩ := nonempty_of_ncard_ne_zero (by rw [h0.2.2]; exact one_ne_zero)
    let τ' : SingleGameBobStrategy α := ⟨fun l ↦ if h : (τ.move l).Nonempty then h.some else x₀⟩
    refine ⟨τ', ⟨A₀, hA₀⟩, fun A hA ↦ ?_⟩
    obtain ⟨hB, hun⟩ := hτ A hA
    have hSne : ∀ n, (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))).Nonempty := fun n ↦
      nonempty_of_ncard_ne_zero (by rw [(hB n).2.2]; exact one_ne_zero)
    have hτ'_eq : ∀ n, ({τ'.move (List.ofFn (fun i : Fin (n + 1) ↦ A i))} : Set α) =
        τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i)) := fun n ↦ by
      have hm : τ'.move (List.ofFn (fun i : Fin (n + 1) ↦ A i)) ∈
          τ.move (List.ofFn (fun i : Fin (n + 1) ↦ A i)) := by
        simp only [τ', hSne n, ↓reduceDIte]; exact (hSne n).some_mem
      exact eq_of_subset_of_ncard_le (singleton_subset_iff.mpr hm)
        (by rw [(hB n).2.2, ncard_singleton]) (hB n).2.1
    refine ⟨fun n ↦ (hB n).1 ?_, ?_⟩
    · rw [← hτ'_eq n]; exact mem_singleton _
    · rw [← iUnion_singleton_eq_range]; simpa only [hτ'_eq] using hun
  · rintro ⟨τ, hne, hτ⟩
    refine ⟨⟨fun l ↦ {τ.move l}⟩, hne, fun A hA ↦ ?_⟩
    obtain ⟨hb, hrng⟩ := hτ A hA
    exact ⟨fun n ↦ ⟨singleton_subset_iff.mpr (hb n), finite_singleton _, ncard_singleton _⟩,
      by simpa only [iUnion_singleton_eq_range] using hrng⟩

/-- If Bob wins $G_k(\mathcal{A}, \mathcal{B})$, then Bob wins
$G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$. -/
theorem BobWinsCardGame.bobWinsFinGame (h : BobWinsCardGame 𝒜 ℬ k) : BobWinsFinGame 𝒜 ℬ :=
  let ⟨τ, hne, hτ⟩ := h
  ⟨⟨τ.move⟩, hne, fun A hA ↦ let ⟨hB, hun⟩ := hτ A hA; ⟨fun n ↦ ⟨(hB n).1, (hB n).2.1⟩, hun⟩⟩

/-- If Alice wins $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$, then Alice wins
$G_k(\mathcal{A}, \mathcal{B})$ for every $k \in \mathbb{N}$. -/
theorem AliceWinsFinGame.aliceWinsCardGame (h : AliceWinsFinGame 𝒜 ℬ) : AliceWinsCardGame 𝒜 ℬ k :=
  let ⟨σ, hσ⟩ := h; ⟨⟨σ.move, σ.move_mem⟩, fun B hB ↦ hσ B fun n ↦ ⟨(hB n).1, (hB n).2.1⟩⟩

/-- If Bob wins $G_k(\mathcal{A}, \mathcal{B})$, then $S_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$
holds. -/
theorem BobWinsCardGame.hasFinSelection (h : BobWinsCardGame 𝒜 ℬ k) : HasFinSelection 𝒜 ℬ :=
  h.bobWinsFinGame.hasFinSelection

private noncomputable def padSubset (k : ℕ) (s A : Set α) : Set α := by
  classical
  exact if h : ∃ r : Set α, s ⊆ r ∧ r ⊆ A ∧ r.Finite ∧ r.ncard = k then h.choose else s

private lemma padSubset_spec {s A : Set α} (hst : s ⊆ A) (hs : s.Finite) (hsk : s.ncard ≤ k)
    (hkA : (k : ENat) ≤ A.encard) :
    s ⊆ padSubset k s A ∧ padSubset k s A ⊆ A ∧ (padSubset k s A).Finite ∧
      (padSubset k s A).ncard = k := by
  classical
  have hex : ∃ r : Set α, s ⊆ r ∧ r ⊆ A ∧ r.Finite ∧ r.ncard = k := by
    have hsk_enat : s.encard ≤ (k : ENat) := by rw [← hs.cast_ncard_eq]; exact Nat.cast_le.mpr hsk
    obtain ⟨r, hsr, hrA, hrenc⟩ := exists_superset_subset_encard_eq hst hsk_enat hkA
    exact ⟨r, hsr, hrA, finite_of_encard_eq_coe hrenc,
      by rw [ncard_def, hrenc, ENat.toNat_natCast]⟩
  simp only [padSubset, hex, ↓reduceDIte]; exact hex.choose_spec

private lemma blockIndex_lt_length {n k : ℕ} (j : Fin (n / k)) (r : Fin k) :
    j.val * k + r.val < n := by
  have hk : 0 < k := Nat.zero_lt_of_lt r.isLt
  have hj : (j.val + 1) * k ≤ n := (Nat.le_div_iff_mul_le hk).mp (Nat.add_one_le_iff.mpr j.isLt)
  calc
    j.val * k + r.val < j.val * k + k := Nat.add_lt_add_left r.isLt (j.val * k)
    _ = (j.val + 1) * k := (Nat.succ_mul j.val k).symm
    _ ≤ n := hj

private def rawBlocks (k : ℕ) (l : List α) : List (Set α) :=
  List.ofFn (fun j : Fin (l.length / k) ↦
    Set.range (fun r : Fin k ↦ l[j.val * k + r.val]'(blockIndex_lt_length j r)))

private lemma rawBlocks_ofFn (k : ℕ) (b : ℕ → α) (m : ℕ) :
    rawBlocks k (List.ofFn (fun i : Fin m ↦ b i)) =
      List.ofFn (fun j : Fin (m / k) ↦ Set.range (fun r : Fin k ↦ b (j.val * k + r.val))) := by
  refine List.ext_getElem (by simp [rawBlocks]) fun idx h₁ h₂ ↦ ?_
  simp only [rawBlocks, List.getElem_ofFn]

private noncomputable def scanPaddedMoves (k : ℕ) (σ : CardGameAliceStrategy 𝒜)
    (raws : List (Set α)) : List (Set α) :=
  raws.foldl (fun acc S ↦ acc ++ [padSubset k S (σ.move acc)]) []

private lemma scanPaddedMoves_append_singleton (k : ℕ) (σ : CardGameAliceStrategy 𝒜)
    (raws : List (Set α)) (S : Set α) :
    scanPaddedMoves k σ (raws ++ [S]) =
      scanPaddedMoves k σ raws ++ [padSubset k S (σ.move (scanPaddedMoves k σ raws))] := by
  simp [scanPaddedMoves]

private lemma scanPaddedMoves_ofFn (k : ℕ) (σ : CardGameAliceStrategy 𝒜) (S : ℕ → Set α)
    (q : ℕ) :
    scanPaddedMoves k σ (List.ofFn (fun j : Fin q ↦ S j)) =
      List.ofFn (fun j : Fin q ↦
        padSubset k (S j)
          (σ.move (scanPaddedMoves k σ (List.ofFn (fun i : Fin j.val ↦ S i))))) := by
  induction q with
  | zero => simp [scanPaddedMoves]
  | succ q ih =>
    rw [List.ofFn_succ', List.concat_eq_append, scanPaddedMoves_append_singleton,
      List.ofFn_succ', List.concat_eq_append]
    simp only [Fin.val_castSucc, Fin.val_last]; exact congrArg (· ++ _) ih

/-- For $k > 0$, if every set in $\mathcal{A}$ has extended cardinality at least $k$ and
$\mathcal{B}$ is upward closed under subset inclusion, then Bob winning
$G_1(\mathcal{A}, \mathcal{B})$ implies Bob winning $G_k(\mathcal{A}, \mathcal{B})$ by padding each
singleton selection inside Alice's move to a $k$-element subset. -/
theorem BobWinsSingleGame.bobWinsCardGame (h : BobWinsSingleGame 𝒜 ℬ) (hk : 0 < k)
    (hcard : ∀ A ∈ 𝒜, (k : ENat) ≤ A.encard)
    (hup : ∀ ⦃S T : Set α⦄, S ⊆ T → S ∈ ℬ → T ∈ ℬ) : BobWinsCardGame 𝒜 ℬ k := by
  obtain ⟨τ, hne, hτ⟩ := h
  let τ' : CardGameBobStrategy α :=
    ⟨fun l ↦ match l.getLast? with
      | none => ∅
      | some A => padSubset k {τ.move l} A⟩
  refine ⟨τ', hne, fun A hA ↦ ?_⟩
  obtain ⟨hb, hrng⟩ := hτ A hA
  let l : ℕ → List (Set α) := fun n ↦ List.ofFn (fun i : Fin (n + 1) ↦ A i)
  have hlast : ∀ n, (l n).getLast? = some (A n) := fun n ↦ by
    dsimp only [l]; rw [List.ofFn_succ', List.concat_eq_append, List.getLast?_concat]; rfl
  have hpad : ∀ n,
      {τ.move (l n)} ⊆ τ'.move (l n) ∧ τ'.move (l n) ⊆ A n ∧
        (τ'.move (l n)).Finite ∧ (τ'.move (l n)).ncard = k := fun n ↦ by
    simp only [τ', hlast n]
    exact padSubset_spec (singleton_subset_iff.mpr (hb n)) (finite_singleton _)
      (by rw [ncard_singleton]; exact hk) (hcard (A n) (hA n))
  refine ⟨fun n ↦ ⟨(hpad n).2.1, (hpad n).2.2.1, (hpad n).2.2.2⟩, hup ?_ hrng⟩
  rintro _ ⟨n, rfl⟩; exact mem_iUnion.mpr ⟨n, (hpad n).1 (mem_singleton _)⟩

/-- For $k > 0$, if every set in $\mathcal{A}$ has extended cardinality at least $k$ and
$\mathcal{B}$ is upward closed under subset inclusion, then Alice winning
$G_k(\mathcal{A}, \mathcal{B})$ implies Alice winning $G_1(\mathcal{A}, \mathcal{B})$: Alice holds
each move of her $G_k$-strategy constant across blocks of $k$ consecutive rounds and pads Bob's $k$
point selections to an exact-$k$ subset. -/
theorem AliceWinsCardGame.aliceWinsSingleGame (h : AliceWinsCardGame 𝒜 ℬ k) (hk : 0 < k)
    (hcard : ∀ A ∈ 𝒜, (k : ENat) ≤ A.encard)
    (hup : ∀ ⦃S T : Set α⦄, S ⊆ T → S ∈ ℬ → T ∈ ℬ) : AliceWinsSingleGame 𝒜 ℬ := by
  obtain ⟨σ, hσ⟩ := h
  let σ' : SingleGameAliceStrategy 𝒜 :=
    ⟨fun l ↦ σ.move (scanPaddedMoves k σ (rawBlocks k l)), fun _ ↦ σ.move_mem _⟩
  refine ⟨σ', fun b hb hrng ↦ ?_⟩
  let S : ℕ → Set α := fun q ↦ Set.range (fun r : Fin k ↦ b (q * k + r.val))
  let B : ℕ → Set α := fun q ↦
    padSubset k (S q) (σ.move (scanPaddedMoves k σ (List.ofFn (fun j : Fin q ↦ S j))))
  have hscan : ∀ q, scanPaddedMoves k σ (List.ofFn (fun j : Fin q ↦ S j)) =
      List.ofFn (fun j : Fin q ↦ B j) := fun q ↦ scanPaddedMoves_ofFn k σ S q
  have hS_sub : ∀ q, S q ⊆ σ.move (List.ofFn (fun j : Fin q ↦ B j)) := by
    rintro q _ ⟨r, rfl⟩
    have hdiv : (q * k + r.val) / k = q := by
      rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt r.isLt, zero_add]
    have hbm := hb (q * k + r.val)
    dsimp only [σ'] at hbm
    rw [rawBlocks_ofFn] at hbm
    have hlen : List.ofFn (fun j : Fin ((q * k + r.val) / k) ↦ S j.val) =
        List.ofFn (fun j : Fin q ↦ S j.val) := by rw [hdiv]
    rwa [hlen, hscan q] at hbm
  have hB_spec : ∀ q, S q ⊆ B q ∧ B q ⊆ σ.move (List.ofFn (fun j : Fin q ↦ B j)) ∧
      (B q).Finite ∧ (B q).ncard = k := fun q ↦ by
    have hB_eq : B q = padSubset k (S q) (σ.move (List.ofFn (fun j : Fin q ↦ B j))) := by
      dsimp only [B]; rw [hscan q]
    rw [hB_eq]
    have hS_ncard : (S q).ncard ≤ k := by
      dsimp only [S]; rw [← image_univ]; exact (ncard_image_le finite_univ).trans (by simp)
    exact padSubset_spec (hS_sub q) (finite_range _) hS_ncard (hcard _ (σ.move_mem _))
  have hrange_sub : Set.range b ⊆ ⋃ q, B q := by
    rintro _ ⟨m, rfl⟩
    let q := m / k
    let r : Fin k := ⟨m % k, Nat.mod_lt m hk⟩
    have hm : q * k + r.val = m := by dsimp only [q, r]; rw [mul_comm]; exact Nat.div_add_mod m k
    exact mem_iUnion.mpr ⟨q, (hB_spec q).1 ⟨r, congrArg b hm⟩⟩
  exact hσ B (fun q ↦ ⟨(hB_spec q).2.1, (hB_spec q).2.2.1, (hB_spec q).2.2.2⟩)
    (hup hrange_sub hrng)

/-- Contrapositive of `AliceWinsCardGame.aliceWinsSingleGame`: for $k > 0$, if every set in
$\mathcal{A}$ has extended cardinality at least $k$ and $\mathcal{B}$ is upward closed, then Alice
having no winning strategy in $G_1(\mathcal{A}, \mathcal{B})$ implies Alice having no winning
strategy in $G_k(\mathcal{A}, \mathcal{B})$. -/
theorem not_aliceWinsCardGame_of_not_aliceWinsSingleGame (h : ¬ AliceWinsSingleGame 𝒜 ℬ)
    (hk : 0 < k) (hcard : ∀ A ∈ 𝒜, (k : ENat) ≤ A.encard)
    (hup : ∀ ⦃S T : Set α⦄, S ⊆ T → S ∈ ℬ → T ∈ ℬ) : ¬ AliceWinsCardGame 𝒜 ℬ k :=
  fun hC ↦ h (hC.aliceWinsSingleGame hk hcard hup)

end CardGameReductions

/-! ### Game-outcome duality and separation witnesses on $\mathbb{N}$ -/
section DualityAndWitnesses

/-- Two game outcome pairs `(A₁, B₁)` and `(A₂, B₂)` are *dual* if Player I winning the first game
is equivalent to Player II winning the second game, and Player I winning the second game is
equivalent to Player II winning the first game. -/
def AreDualGameOutcomes (A₁ B₁ A₂ B₂ : Prop) : Prop := (A₁ ↔ B₂) ∧ (A₂ ↔ B₁)

theorem areDualGameOutcomes_def (A₁ B₁ A₂ B₂ : Prop) :
    AreDualGameOutcomes A₁ B₁ A₂ B₂ = ((A₁ ↔ B₂) ∧ (A₂ ↔ B₁)) := by rfl

@[simp, grind =] theorem areDualGameOutcomes_iff {A₁ B₁ A₂ B₂ : Prop} :
    AreDualGameOutcomes A₁ B₁ A₂ B₂ ↔ (A₁ ↔ B₂) ∧ (A₂ ↔ B₁) := by rfl

/-- Symmetry of `AreDualGameOutcomes`. -/
theorem AreDualGameOutcomes.symm {A₁ B₁ A₂ B₂ : Prop} (h : AreDualGameOutcomes A₁ B₁ A₂ B₂) :
    AreDualGameOutcomes A₂ B₂ A₁ B₁ := ⟨h.2, h.1⟩

/-- Dual game outcome pairs are simultaneously determinate or indeterminate. -/
theorem AreDualGameOutcomes.indeterminate_iff {A₁ B₁ A₂ B₂ : Prop}
    (h : AreDualGameOutcomes A₁ B₁ A₂ B₂) : (¬ A₁ ∧ ¬ B₁) ↔ (¬ A₂ ∧ ¬ B₂) := by grind

/-- Dual single-selection games have equivalent indeterminacy. -/
theorem AreDualGameOutcomes.isSingleGameIndeterminate_iff {α β : Type*}
    {𝒜₁ ℬ₁ : Set (Set α)} {𝒜₂ ℬ₂ : Set (Set β)}
    (h : AreDualGameOutcomes (AliceWinsSingleGame 𝒜₁ ℬ₁) (BobWinsSingleGame 𝒜₁ ℬ₁)
      (AliceWinsSingleGame 𝒜₂ ℬ₂) (BobWinsSingleGame 𝒜₂ ℬ₂)) :
    IsSingleGameIndeterminate 𝒜₁ ℬ₁ ↔ IsSingleGameIndeterminate 𝒜₂ ℬ₂ := by
  simp only [Topology.isSingleGameIndeterminate_iff]; exact h.indeterminate_iff

/-- Dual finite-selection games have equivalent indeterminacy. -/
theorem AreDualGameOutcomes.isFinGameIndeterminate_iff {α β : Type*}
    {𝒜₁ ℬ₁ : Set (Set α)} {𝒜₂ ℬ₂ : Set (Set β)}
    (h : AreDualGameOutcomes (AliceWinsFinGame 𝒜₁ ℬ₁) (BobWinsFinGame 𝒜₁ ℬ₁)
      (AliceWinsFinGame 𝒜₂ ℬ₂) (BobWinsFinGame 𝒜₂ ℬ₂)) :
    IsFinGameIndeterminate 𝒜₁ ℬ₁ ↔ IsFinGameIndeterminate 𝒜₂ ℬ₂ := by
  simp only [Topology.isFinGameIndeterminate_iff]; exact h.indeterminate_iff

/-- For every nonempty family $\mathcal{A}$, the $k = 0$ games $G_0(\mathcal{A}, \mathcal{B})$ and
$G_0(\mathcal{A}, \mathcal{B}^c)$ have dual outcomes. -/
theorem areDualGameOutcomes_cardGame_zero_compl {α : Type*} {𝒜 ℬ : Set (Set α)}
    (h𝒜 : 𝒜.Nonempty) :
    AreDualGameOutcomes (AliceWinsCardGame 𝒜 ℬ 0) (BobWinsCardGame 𝒜 ℬ 0)
      (AliceWinsCardGame 𝒜 ℬᶜ 0) (BobWinsCardGame 𝒜 ℬᶜ 0) := by
  rw [areDualGameOutcomes_iff, aliceWinsCardGame_zero_iff h𝒜, bobWinsCardGame_zero_iff h𝒜,
    aliceWinsCardGame_zero_iff h𝒜, bobWinsCardGame_zero_iff h𝒜, mem_compl_iff, not_not]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Positive witness on $\mathbb{N}$: for $\mathcal{A} = \mathcal{B} = \{\mathbb{N}\}$, Bob wins
$G_1(\mathcal{A}, \mathcal{B})$ by enumerating $\mathbb{N}$ via $b_n = n$. -/
theorem bobWinsSingleGame_singleton_univ_nat :
    BobWinsSingleGame ({S : Set ℕ | S = Set.univ}) ({S : Set ℕ | S = Set.univ}) := by
  refine ⟨⟨fun l ↦ l.length - 1⟩, ⟨Set.univ, rfl⟩, fun A hA ↦ ⟨fun n ↦ ?_, ?_⟩⟩
  · rw [hA n]; exact mem_univ _
  · simp only [List.length_ofFn, Nat.add_sub_cancel, mem_ofPred_eq]
    exact eq_univ_iff_forall.mpr fun n ↦ ⟨n, rfl⟩

/-- Negative witness on $\mathbb{N}$: for $\mathcal{A} = \mathcal{B} = \{\mathbb{N}\}$, Alice does
not win $G_1(\mathcal{A}, \mathcal{B})$. -/
theorem not_aliceWinsSingleGame_singleton_univ_nat :
    ¬ AliceWinsSingleGame ({S : Set ℕ | S = Set.univ}) ({S : Set ℕ | S = Set.univ}) :=
  bobWinsSingleGame_singleton_univ_nat.not_aliceWinsSingleGame

/-- Boundary-sharpness witness on $\mathbb{N}$: for $\mathcal{A} = \mathcal{B} = \{\mathbb{N}\}$,
Alice wins $G_0(\mathcal{A}, \mathcal{B})$ while failing to win $G_1(\mathcal{A}, \mathcal{B})$,
showing that `0 < k` cannot be omitted from `AliceWinsCardGame.aliceWinsSingleGame`. -/
theorem aliceWinsCardGame_zero_and_not_one_singleton_univ_nat :
    AliceWinsCardGame ({S : Set ℕ | S = Set.univ}) ({S : Set ℕ | S = Set.univ}) 0 ∧
      ¬ AliceWinsCardGame ({S : Set ℕ | S = Set.univ}) ({S : Set ℕ | S = Set.univ}) 1 := by
  refine ⟨(aliceWinsCardGame_zero_iff ⟨Set.univ, rfl⟩).mpr ?_,
    mt aliceWinsCardGame_one_iff.mp not_aliceWinsSingleGame_singleton_univ_nat⟩
  intro hempty
  have hmem : (0 : ℕ) ∈ (∅ : Set ℕ) := by rw [mem_ofPred_eq.mp hempty]; trivial
  exact notMem_empty 0 hmem

/-- Positive witness on $\mathbb{N}$ for Alice winning $G_{\mathrm{fin}}$: when every member of
$\mathcal{A}$ omits $0$ and $\mathcal{B} = \{\mathbb{N}\}$, Alice wins
$G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$. -/
theorem aliceWinsFinGame_notMem_zero_nat :
    AliceWinsFinGame ({S : Set ℕ | 0 ∉ S}) ({S : Set ℕ | S = Set.univ}) := by
  refine ⟨⟨fun _ ↦ {0}ᶜ, fun _ ↦ fun h0 ↦ h0 rfl⟩, fun B hB hun ↦ ?_⟩
  have h0_mem : (0 : ℕ) ∈ ⋃ n, B n := by rw [mem_ofPred_eq.mp hun]; trivial
  obtain ⟨n, hn⟩ := mem_iUnion.mp h0_mem
  exact (hB n).1 hn rfl

/-- Separation witness on $\mathbb{N}$: there exist families $\mathcal{A}, \mathcal{B}$ on
$\mathbb{N}$ such that every $A \in \mathcal{A}$ has $|A| = 2$ and $\mathcal{B}$ is upward closed,
yet Alice wins $G_1(\mathcal{A}, \mathcal{B})$ while Bob wins $G_2(\mathcal{A}, \mathcal{B})$
(and hence $G_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$). -/
theorem exists_aliceWinsSingleGame_and_bobWinsCardGame_two_nat :
    ∃ 𝒜 ℬ : Set (Set ℕ), (∀ A ∈ 𝒜, (2 : ENat) ≤ A.encard) ∧
      (∀ ⦃S T : Set ℕ⦄, S ⊆ T → S ∈ ℬ → T ∈ ℬ) ∧
      AliceWinsSingleGame 𝒜 ℬ ∧ BobWinsCardGame 𝒜 ℬ 2 := by
  let pairSet : ℕ → Set ℕ := fun n ↦ {2 * n, 2 * n + 1}
  let 𝒜 : Set (Set ℕ) := Set.range pairSet
  let ℬ : Set (Set ℕ) := {S : Set ℕ | ∃ n : ℕ, 2 * n ∈ S ∧ 2 * n + 1 ∈ S}
  refine ⟨𝒜, ℬ, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    rw [show (2 : ENat) = ((2 : ℕ) : ENat) from rfl,
      ← ((finite_singleton _).insert _).cast_ncard_eq, Nat.cast_le, ncard_pair (by omega)]
  · exact fun _ _ hST ⟨n, h0, h1⟩ ↦ ⟨n, hST h0, hST h1⟩
  · refine ⟨⟨fun l ↦ pairSet l.length, fun l ↦ ⟨l.length, rfl⟩⟩, fun b hb ⟨n, h0, h1⟩ ↦ ?_⟩
    obtain ⟨m₀, hm₀⟩ := h0
    obtain ⟨m₁, hm₁⟩ := h1
    have hbm₀ : 2 * n = 2 * m₀ ∨ 2 * n = 2 * m₀ + 1 := by
      rw [← hm₀]
      simpa only [pairSet, List.length_ofFn, mem_insert_iff, mem_singleton_iff] using hb m₀
    have hbm₁ : 2 * n + 1 = 2 * m₁ ∨ 2 * n + 1 = 2 * m₁ + 1 := by
      rw [← hm₁]
      simpa only [pairSet, List.length_ofFn, mem_insert_iff, mem_singleton_iff] using hb m₁
    have eq₀ : m₀ = n := by omega
    have eq₁ : m₁ = n := by omega
    subst eq₀ eq₁; omega
  · let τ : CardGameBobStrategy ℕ := ⟨fun l ↦ l.getLastD ∅⟩
    refine ⟨τ, ⟨pairSet 0, 0, rfl⟩, fun A hA ↦ ?_⟩
    have hlast : ∀ m, τ.move (List.ofFn (fun i : Fin (m + 1) ↦ A i)) = A m := fun m ↦ by
      dsimp only [τ]
      rw [List.ofFn_succ', List.concat_eq_append, List.getLastD_concat, Fin.val_last]
    refine ⟨fun m ↦ ?_, ?_⟩
    · obtain ⟨n, hn⟩ := hA m
      rw [hlast m, ← hn]
      exact ⟨Subset.rfl, (finite_singleton _).insert _, ncard_pair (by omega)⟩
    · obtain ⟨n₀, hn₀⟩ := hA 0
      refine ⟨n₀, mem_iUnion.mpr ⟨0, ?_⟩, mem_iUnion.mpr ⟨0, ?_⟩⟩
      · rw [hlast 0, ← hn₀]; exact mem_insert _ _
      · rw [hlast 0, ← hn₀]; exact mem_insert_of_mem _ (mem_singleton _)

end DualityAndWitnesses
end Topology
