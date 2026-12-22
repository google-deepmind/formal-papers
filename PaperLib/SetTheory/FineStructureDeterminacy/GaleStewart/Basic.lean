module

public import PaperLib.SetTheory.Descriptive.PrunedTree

/-!
# Gale–Stewart Infinite Games: Strategies, Strategic Plays, and Determinacy

Core foundation for infinite two-player Gale–Stewart games on `ℕ → A`: even and odd finite
histories, Player I and Player II strategies, following relations, unique strategic plays
`Descriptive.strategicPlay` (`σ * τ`), opponent-move parametrizations `Descriptive.playAgainstOne`
and `Descriptive.playAgainstTwo`, winning strategies and determinacy (`Descriptive.IsWinningOne`,
`Descriptive.IsWinningTwo`, `Descriptive.IsDetermined`), mutual exclusivity of winning strategies,
empty and subsingleton alphabet determinacy, first-move strategy decompositions, and alphabet
monotonicity via `Descriptive.liftPayoffInjective`.

## Main declarations

- `Descriptive.EvenHistory`, `Descriptive.OddHistory`, `Descriptive.PlayerOneStrategy`,
  `Descriptive.PlayerTwoStrategy`: finite even/odd histories and strategies for Players I and II.
- `Descriptive.FollowsOne`, `Descriptive.FollowsTwo`, `Descriptive.strategicPlayHist`,
  `Descriptive.strategicPlay`, `Descriptive.eq_strategicPlay_of_followsOne_of_followsTwo`,
  `Descriptive.existsUnique_followsOne_and_followsTwo`: following relations and uniqueness of
  strategic play `σ * τ`.
- `Descriptive.playAgainstOne`, `Descriptive.playAgainstTwo`: opponent-move parametrizations of
  plays following a strategy.
- `Descriptive.IsWinningOne`, `Descriptive.IsWinningTwo`, `Descriptive.IsDetermined`,
  `Descriptive.not_isWinningOne_and_isWinningTwo`, `Descriptive.isDetermined_of_isEmpty`,
  `Descriptive.isDetermined_of_subsingleton`: winning strategies, determinacy, mutual exclusivity,
  and trivial-alphabet determinacy.
- `Descriptive.prependMoveOne`, `Descriptive.tailStrategyTwo`, `Descriptive.tailStrategyOne`,
  `Descriptive.joinFirstMoveTwo`, `Descriptive.isWinningOne_iff_exists_firstMove`,
  `Descriptive.isWinningTwo_iff_forall_firstMove`, `Descriptive.isDetermined_of_forall_firstMove`:
  first-move strategy and determinacy decompositions.
- `Descriptive.liftPayoffInjective`, `Descriptive.IsDetermined.of_liftPayoffInjective`,
  `Descriptive.forall_isDetermined_of_injective`: alphabet monotonicity along injective maps.
-/

@[expose] public section

open Function PiNat Set

namespace Descriptive

section StrategiesAndDeterminacy

variable {A B : Type*}
/-- Even-length finite histories in `List A`, at which Player I moves in a Gale–Stewart game. -/
abbrev EvenHistory (A : Type*) : Type _ := {s : List A // Even s.length}

/-- Odd-length finite histories in `List A`, at which Player II moves in a Gale–Stewart game. -/
abbrev OddHistory (A : Type*) : Type _ := {s : List A // Odd s.length}

/-- A strategy for Player I on alphabet `A`, assigning a move in `A` to each even history. -/
abbrev PlayerOneStrategy (A : Type*) : Type _ := EvenHistory A → A

/-- A strategy for Player II on alphabet `A`, assigning a move in `A` to each odd history. -/
abbrev PlayerTwoStrategy (A : Type*) : Type _ := OddHistory A → A

/-- `EvenHistory A` is inhabited by the empty history `[]`. -/
instance instInhabitedEvenHistory (A : Type*) : Inhabited (EvenHistory A) := ⟨⟨[], by simp⟩⟩

/-- Over an empty alphabet `A`, there are no odd-length histories. -/
instance instIsEmptyOddHistory [IsEmpty A] : IsEmpty (OddHistory A) :=
  ⟨fun h ↦ by
    cases hs : h.val with
    | nil => rcases h.property with ⟨k, hk⟩; simp [hs] at hk
    | cons a _ => exact isEmptyElim a⟩

/-- Over an empty alphabet `A`, Player II possesses a unique (empty) strategy. -/
instance instUniquePlayerTwoStrategy [IsEmpty A] : Unique (PlayerTwoStrategy A) :=
  Pi.uniqueOfIsEmpty _

lemma even_length_seqPrefix_two_mul (x : ℕ → A) (k : ℕ) : Even (seqPrefix x (2 * k)).length :=
  ⟨k, by simp [two_mul]⟩

lemma odd_length_seqPrefix_two_mul_add_one (x : ℕ → A) (k : ℕ) :
    Odd (seqPrefix x (2 * k + 1)).length := ⟨k, by simp⟩

private lemma evenHistory_ext {s t : List A} {hs : Even s.length} {ht : Even t.length}
    (h : s = t) : (⟨s, hs⟩ : EvenHistory A) = ⟨t, ht⟩ := Subtype.ext h

private lemma oddHistory_ext {s t : List A} {hs : Odd s.length} {ht : Odd t.length}
    (h : s = t) : (⟨s, hs⟩ : OddHistory A) = ⟨t, ht⟩ := Subtype.ext h

/-- A play `x : ℕ → A` **follows** `σ : PlayerOneStrategy A` if `x (2 * k) = σ (x ↾ 2k)`. -/
def FollowsOne (σ : PlayerOneStrategy A) (x : ℕ → A) : Prop :=
  ∀ k : ℕ, x (2 * k) = σ ⟨seqPrefix x (2 * k), even_length_seqPrefix_two_mul x k⟩

lemma followsOne_def (σ : PlayerOneStrategy A) (x : ℕ → A) : FollowsOne σ x =
    ∀ k : ℕ, x (2 * k) = σ ⟨seqPrefix x (2 * k), even_length_seqPrefix_two_mul x k⟩ := rfl

@[simp, grind =] lemma followsOne_iff {σ : PlayerOneStrategy A} {x : ℕ → A} : FollowsOne σ x ↔
    ∀ k : ℕ, x (2 * k) = σ ⟨seqPrefix x (2 * k), even_length_seqPrefix_two_mul x k⟩ := Iff.rfl

/-- A play `x : ℕ → A` **follows** `τ : PlayerTwoStrategy A` if `x (2k + 1) = τ (x ↾ (2k + 1))`. -/
def FollowsTwo (τ : PlayerTwoStrategy A) (x : ℕ → A) : Prop :=
  ∀ k : ℕ, x (2 * k + 1) = τ ⟨seqPrefix x (2 * k + 1), odd_length_seqPrefix_two_mul_add_one x k⟩

lemma followsTwo_def (τ : PlayerTwoStrategy A) (x : ℕ → A) : FollowsTwo τ x = ∀ k : ℕ,
    x (2 * k + 1) = τ ⟨seqPrefix x (2 * k + 1), odd_length_seqPrefix_two_mul_add_one x k⟩ := rfl

@[simp, grind =] lemma followsTwo_iff {τ : PlayerTwoStrategy A} {x : ℕ → A} : FollowsTwo τ x ↔
    ∀ k : ℕ, x (2 * k + 1) =
      τ ⟨seqPrefix x (2 * k + 1), odd_length_seqPrefix_two_mul_add_one x k⟩ := Iff.rfl

/-- Length-indexed finite history generated by pairing `σ` and `τ`. -/
def strategicPlayHist (σ : PlayerOneStrategy A) (τ : PlayerTwoStrategy A) :
    ∀ n : ℕ, {s : List A // s.length = n}
  | 0 => ⟨[], rfl⟩
  | n + 1 =>
    let p := strategicPlayHist σ τ n
    ⟨p.val ++ [if hn : Even n then σ ⟨p.val, p.property.symm ▸ hn⟩
      else τ ⟨p.val, p.property.symm ▸ Nat.not_even_iff_odd.mp hn⟩], by simp [p.property]⟩

/-- The unique infinite play `σ * τ : ℕ → A` generated by pitting `σ` against `τ`. -/
def strategicPlay (σ : PlayerOneStrategy A) (τ : PlayerTwoStrategy A) (n : ℕ) : A :=
  let p := strategicPlayHist σ τ n
  if hn : Even n then σ ⟨p.val, p.property.symm ▸ hn⟩ else τ ⟨p.val, p.property.symm ▸
      Nat.not_even_iff_odd.mp hn⟩

lemma strategicPlay_def (σ : PlayerOneStrategy A) (τ : PlayerTwoStrategy A) (n : ℕ) :
    strategicPlay σ τ n = (let p := strategicPlayHist σ τ n
      if hn : Even n then σ ⟨p.val, p.property.symm ▸ hn⟩
      else τ ⟨p.val, p.property.symm ▸ Nat.not_even_iff_odd.mp hn⟩) := rfl

@[simp, grind =]
lemma val_strategicPlayHist (σ : PlayerOneStrategy A) (τ : PlayerTwoStrategy A) (n : ℕ) :
    (strategicPlayHist σ τ n).val = seqPrefix (strategicPlay σ τ) n := by
  induction n with
  | zero => simp [strategicPlayHist]
  | succ n ih =>
    change (strategicPlayHist σ τ n).val ++ [strategicPlay σ τ n] = _; rw [ih, seqPrefix_succ]

@[simp, grind =]
lemma strategicPlay_two_mul (σ : PlayerOneStrategy A) (τ : PlayerTwoStrategy A) (k : ℕ) :
    strategicPlay σ τ (2 * k) = σ ⟨seqPrefix (strategicPlay σ τ) (2 * k),
      even_length_seqPrefix_two_mul (strategicPlay σ τ) k⟩ := by
  rw [strategicPlay_def]; dsimp only; rw [dite_eq_left ⟨k, two_mul k⟩]
  exact congrArg σ (evenHistory_ext (val_strategicPlayHist σ τ (2 * k)))

@[simp, grind =]
lemma strategicPlay_two_mul_add_one (σ : PlayerOneStrategy A) (τ : PlayerTwoStrategy A) (k : ℕ) :
    strategicPlay σ τ (2 * k + 1) = τ ⟨seqPrefix (strategicPlay σ τ) (2 * k + 1),
      odd_length_seqPrefix_two_mul_add_one (strategicPlay σ τ) k⟩ := by
  rw [strategicPlay_def]; dsimp only; rw [dite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩)]
  exact congrArg τ (oddHistory_ext (val_strategicPlayHist σ τ (2 * k + 1)))

/-- `strategicPlay σ τ` follows `σ`. -/
theorem followsOne_strategicPlay (σ : PlayerOneStrategy A) (τ : PlayerTwoStrategy A) :
    FollowsOne σ (strategicPlay σ τ) := strategicPlay_two_mul σ τ

/-- `strategicPlay σ τ` follows `τ`. -/
theorem followsTwo_strategicPlay (σ : PlayerOneStrategy A) (τ : PlayerTwoStrategy A) :
    FollowsTwo τ (strategicPlay σ τ) := strategicPlay_two_mul_add_one σ τ

/-- **Uniqueness of strategic play**: if `x` follows `σ` and `τ`, then `x = strategicPlay σ τ`. -/
theorem eq_strategicPlay_of_followsOne_of_followsTwo {σ : PlayerOneStrategy A}
    {τ : PlayerTwoStrategy A} {x : ℕ → A} (h₁ : FollowsOne σ x) (h₂ : FollowsTwo τ x) :
    x = strategicPlay σ τ := by
  have hpref (n : ℕ) : seqPrefix x n = seqPrefix (strategicPlay σ τ) n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [seqPrefix_succ, seqPrefix_succ, ih]; congr 1
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · congr 1; rw [h₁ k, strategicPlay_two_mul]; exact congrArg σ (evenHistory_ext ih)
      · congr 1; rw [h₂ k, strategicPlay_two_mul_add_one]; exact congrArg τ (oddHistory_ext ih)
  ext n; simpa using congrArg (fun l ↦ l[n]?) (hpref (n + 1))

/-- For every `(σ, τ)`, there exists a unique play following both `σ` and `τ`. -/
theorem existsUnique_followsOne_and_followsTwo (σ : PlayerOneStrategy A)
    (τ : PlayerTwoStrategy A) : ∃! x : ℕ → A, FollowsOne σ x ∧ FollowsTwo τ x :=
  ⟨strategicPlay σ τ, ⟨followsOne_strategicPlay σ τ, followsTwo_strategicPlay σ τ⟩,
    fun _ hx ↦ eq_strategicPlay_of_followsOne_of_followsTwo hx.1 hx.2⟩

/-- Play against Player I's strategy `σ` when Player II plays `b k` at round `2 * k + 1`. -/
def playAgainstOne (σ : PlayerOneStrategy A) (b : ℕ → A) : ℕ → A :=
  strategicPlay σ (fun s ↦ b (s.val.length / 2))

lemma playAgainstOne_def (σ : PlayerOneStrategy A) (b : ℕ → A) :
    playAgainstOne σ b = strategicPlay σ (fun s ↦ b (s.val.length / 2)) := rfl

@[simp, grind =] lemma playAgainstOne_two_mul (σ : PlayerOneStrategy A) (b : ℕ → A) (k : ℕ) :
    playAgainstOne σ b (2 * k) = σ ⟨seqPrefix (playAgainstOne σ b) (2 * k),
      even_length_seqPrefix_two_mul (playAgainstOne σ b) k⟩ := strategicPlay_two_mul σ _ k

@[simp, grind =] lemma playAgainstOne_two_mul_add_one (σ : PlayerOneStrategy A) (b : ℕ → A)
    (k : ℕ) : playAgainstOne σ b (2 * k + 1) = b k := by
  rw [playAgainstOne_def, strategicPlay_two_mul_add_one, length_seqPrefix]
  exact congrArg b (by omega)

/-- Every play `playAgainstOne σ b` follows `σ`. -/
theorem followsOne_playAgainstOne (σ : PlayerOneStrategy A) (b : ℕ → A) :
    FollowsOne σ (playAgainstOne σ b) := followsOne_strategicPlay σ _

/-- Sending opponent move sequences `b` to `playAgainstOne σ b` is injective. -/
theorem playAgainstOne_injective (σ : PlayerOneStrategy A) : Injective (playAgainstOne σ) :=
  fun _ _ h ↦ funext fun k ↦ by simpa using congrFun h (2 * k + 1)

/-- Every sequence `x` following `σ` equals `playAgainstOne σ (fun k ↦ x (2 * k + 1))`. -/
theorem eq_playAgainstOne_of_followsOne {σ : PlayerOneStrategy A} {x : ℕ → A}
    (hx : FollowsOne σ x) : x = playAgainstOne σ (fun k ↦ x (2 * k + 1)) :=
  eq_strategicPlay_of_followsOne_of_followsTwo hx fun k ↦ by
    rw [length_seqPrefix]; exact congrArg x (by omega)

lemma seqPrefix_playAgainstOne_two_mul_congr (σ : PlayerOneStrategy A) {b₁ b₂ : ℕ → A} {k : ℕ}
    (hb : ∀ i < k, b₁ i = b₂ i) :
    seqPrefix (playAgainstOne σ b₁) (2 * k) = seqPrefix (playAgainstOne σ b₂) (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih fun i hi ↦ hb i (Nat.lt_succ_of_lt hi)
    have hev : playAgainstOne σ b₁ (2 * k) = playAgainstOne σ b₂ (2 * k) := by
      rw [playAgainstOne_two_mul, playAgainstOne_two_mul]; exact congrArg σ (evenHistory_ext ih')
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, seqPrefix_succ, seqPrefix_succ,
      seqPrefix_succ, seqPrefix_succ, ih', hev]; simpa using hb k (Nat.lt_succ_self k)

lemma playAgainstOne_two_mul_congr (σ : PlayerOneStrategy A) {b₁ b₂ : ℕ → A} {k : ℕ}
    (hb : ∀ i < k, b₁ i = b₂ i) : playAgainstOne σ b₁ (2 * k) = playAgainstOne σ b₂ (2 * k) := by
  rw [playAgainstOne_two_mul, playAgainstOne_two_mul]
  exact congrArg σ (evenHistory_ext (seqPrefix_playAgainstOne_two_mul_congr σ hb))

/-- Play against Player II's strategy `τ` when Player I plays `a k` at round `2 * k`. -/
def playAgainstTwo (τ : PlayerTwoStrategy A) (a : ℕ → A) : ℕ → A :=
  strategicPlay (fun s ↦ a (s.val.length / 2)) τ

lemma playAgainstTwo_def (τ : PlayerTwoStrategy A) (a : ℕ → A) :
    playAgainstTwo τ a = strategicPlay (fun s ↦ a (s.val.length / 2)) τ := rfl

@[simp, grind =] lemma playAgainstTwo_two_mul (τ : PlayerTwoStrategy A) (a : ℕ → A) (k : ℕ) :
    playAgainstTwo τ a (2 * k) = a k := by
  rw [playAgainstTwo_def, strategicPlay_two_mul, length_seqPrefix]; exact congrArg a (by omega)

@[simp, grind =] lemma playAgainstTwo_two_mul_add_one (τ : PlayerTwoStrategy A) (a : ℕ → A)
    (k : ℕ) : playAgainstTwo τ a (2 * k + 1) = τ ⟨seqPrefix (playAgainstTwo τ a) (2 * k + 1),
      odd_length_seqPrefix_two_mul_add_one (playAgainstTwo τ a) k⟩ :=
  strategicPlay_two_mul_add_one _ τ k

/-- Every play `playAgainstTwo τ a` follows `τ`. -/
theorem followsTwo_playAgainstTwo (τ : PlayerTwoStrategy A) (a : ℕ → A) :
    FollowsTwo τ (playAgainstTwo τ a) := followsTwo_strategicPlay _ τ

/-- Sending opponent move sequences `a` to `playAgainstTwo τ a` is injective. -/
theorem playAgainstTwo_injective (τ : PlayerTwoStrategy A) : Injective (playAgainstTwo τ) :=
  fun _ _ h ↦ funext fun k ↦ by simpa using congrFun h (2 * k)

/-- Every sequence `x` following `τ` equals `playAgainstTwo τ (fun k ↦ x (2 * k))`. -/
theorem eq_playAgainstTwo_of_followsTwo {τ : PlayerTwoStrategy A} {x : ℕ → A}
    (hx : FollowsTwo τ x) : x = playAgainstTwo τ (fun k ↦ x (2 * k)) :=
  eq_strategicPlay_of_followsOne_of_followsTwo
    (fun k ↦ by rw [length_seqPrefix]; exact congrArg x (by omega)) hx

lemma seqPrefix_playAgainstTwo_two_mul_congr (τ : PlayerTwoStrategy A) {a₁ a₂ : ℕ → A} {k : ℕ}
    (ha : ∀ i < k, a₁ i = a₂ i) :
    seqPrefix (playAgainstTwo τ a₁) (2 * k) = seqPrefix (playAgainstTwo τ a₂) (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih fun i hi ↦ ha i (Nat.lt_succ_of_lt hi)
    have h2k1 : seqPrefix (playAgainstTwo τ a₁) (2 * k + 1) =
        seqPrefix (playAgainstTwo τ a₂) (2 * k + 1) := by
      rw [seqPrefix_succ, seqPrefix_succ, ih']; simpa using ha k (Nat.lt_succ_self k)
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, seqPrefix_succ,
      seqPrefix_succ (playAgainstTwo τ a₂), h2k1, playAgainstTwo_two_mul_add_one,
      playAgainstTwo_two_mul_add_one, congrArg τ (oddHistory_ext h2k1)]

lemma playAgainstTwo_two_mul_add_one_congr (τ : PlayerTwoStrategy A) {a₁ a₂ : ℕ → A} {k : ℕ}
    (ha : ∀ i ≤ k, a₁ i = a₂ i) :
    playAgainstTwo τ a₁ (2 * k + 1) = playAgainstTwo τ a₂ (2 * k + 1) := by
  have h2k := seqPrefix_playAgainstTwo_two_mul_congr τ fun i hi ↦ ha i (Nat.le_of_lt hi)
  have h2k1 : seqPrefix (playAgainstTwo τ a₁) (2 * k + 1) =
      seqPrefix (playAgainstTwo τ a₂) (2 * k + 1) := by
    rw [seqPrefix_succ, seqPrefix_succ, h2k, playAgainstTwo_two_mul, playAgainstTwo_two_mul,
      ha k le_rfl]
  rw [playAgainstTwo_two_mul_add_one, playAgainstTwo_two_mul_add_one]
  exact congrArg τ (oddHistory_ext h2k1)

/-- A strategy `σ` for Player I is **winning** for `X ⊆ (ℕ → A)` if every `σ`-play lies in `X`. -/
def IsWinningOne (X : Set (ℕ → A)) (σ : PlayerOneStrategy A) : Prop :=
  ∀ ⦃x : ℕ → A⦄, FollowsOne σ x → x ∈ X

lemma isWinningOne_def (X : Set (ℕ → A)) (σ : PlayerOneStrategy A) :
    IsWinningOne X σ = ∀ ⦃x : ℕ → A⦄, FollowsOne σ x → x ∈ X := rfl

@[simp, grind =] lemma isWinningOne_iff {X : Set (ℕ → A)} {σ : PlayerOneStrategy A} :
    IsWinningOne X σ ↔ ∀ ⦃x : ℕ → A⦄, FollowsOne σ x → x ∈ X := Iff.rfl

lemma isWinningOne_iff_forall_playAgainstOne {X : Set (ℕ → A)} {σ : PlayerOneStrategy A} :
    IsWinningOne X σ ↔ ∀ b : ℕ → A, playAgainstOne σ b ∈ X :=
  ⟨fun h b ↦ h (followsOne_playAgainstOne σ b),
    fun h _ hx ↦ eq_playAgainstOne_of_followsOne hx ▸ h _⟩

lemma IsWinningOne.mono {X Y : Set (ℕ → A)} (hXY : X ⊆ Y) {σ : PlayerOneStrategy A}
    (hσ : IsWinningOne X σ) : IsWinningOne Y σ := fun _ hx ↦ hXY (hσ hx)

/-- A strategy `τ` for Player II is **winning** for `X ⊆ (ℕ → A)` if every `τ`-play avoids `X`. -/
def IsWinningTwo (X : Set (ℕ → A)) (τ : PlayerTwoStrategy A) : Prop :=
  ∀ ⦃x : ℕ → A⦄, FollowsTwo τ x → x ∉ X

lemma isWinningTwo_def (X : Set (ℕ → A)) (τ : PlayerTwoStrategy A) :
    IsWinningTwo X τ = ∀ ⦃x : ℕ → A⦄, FollowsTwo τ x → x ∉ X := rfl

@[simp, grind =] lemma isWinningTwo_iff {X : Set (ℕ → A)} {τ : PlayerTwoStrategy A} :
    IsWinningTwo X τ ↔ ∀ ⦃x : ℕ → A⦄, FollowsTwo τ x → x ∉ X := Iff.rfl

lemma isWinningTwo_iff_forall_playAgainstTwo {X : Set (ℕ → A)} {τ : PlayerTwoStrategy A} :
    IsWinningTwo X τ ↔ ∀ a : ℕ → A, playAgainstTwo τ a ∉ X :=
  ⟨fun h a ↦ h (followsTwo_playAgainstTwo τ a),
    fun h _ hx ↦ eq_playAgainstTwo_of_followsTwo hx ▸ h _⟩

lemma IsWinningTwo.anti {X Y : Set (ℕ → A)} (hXY : X ⊆ Y) {τ : PlayerTwoStrategy A}
    (hτ : IsWinningTwo Y τ) : IsWinningTwo X τ := fun _ hx hxX ↦ hτ hx (hXY hxX)

/-- A payoff `X ⊆ (ℕ → A)` is **determined** if Player I or Player II wins `G(A, X)`. -/
def IsDetermined (X : Set (ℕ → A)) : Prop :=
  (∃ σ : PlayerOneStrategy A, IsWinningOne X σ) ∨ (∃ τ : PlayerTwoStrategy A, IsWinningTwo X τ)

lemma isDetermined_def (X : Set (ℕ → A)) : IsDetermined X =
    ((∃ σ : PlayerOneStrategy A, IsWinningOne X σ) ∨
      (∃ τ : PlayerTwoStrategy A, IsWinningTwo X τ)) := rfl

@[simp, grind =] lemma isDetermined_iff {X : Set (ℕ → A)} : IsDetermined X ↔
    (∃ σ : PlayerOneStrategy A, IsWinningOne X σ) ∨
      (∃ τ : PlayerTwoStrategy A, IsWinningTwo X τ) := Iff.rfl

lemma IsWinningOne.isDetermined {X : Set (ℕ → A)} {σ : PlayerOneStrategy A}
    (hσ : IsWinningOne X σ) : IsDetermined X := Or.inl ⟨σ, hσ⟩

lemma IsWinningTwo.isDetermined {X : Set (ℕ → A)} {τ : PlayerTwoStrategy A}
    (hτ : IsWinningTwo X τ) : IsDetermined X := Or.inr ⟨τ, hτ⟩

/-- Player I and Player II cannot simultaneously hold winning strategies for `X`. -/
theorem IsWinningOne.not_isWinningTwo {X : Set (ℕ → A)} {σ : PlayerOneStrategy A}
    (hσ : IsWinningOne X σ) {τ : PlayerTwoStrategy A} : ¬ IsWinningTwo X τ :=
  fun hτ ↦ hτ (followsTwo_strategicPlay σ τ) (hσ (followsOne_strategicPlay σ τ))

/-- **Mutual exclusivity**: Players I and II cannot both possess winning strategies in `G(A, X)`. -/
theorem not_isWinningOne_and_isWinningTwo (X : Set (ℕ → A)) :
    ¬ ((∃ σ : PlayerOneStrategy A, IsWinningOne X σ) ∧
        (∃ τ : PlayerTwoStrategy A, IsWinningTwo X τ)) :=
  fun ⟨⟨_, hσ⟩, ⟨_, hτ⟩⟩ ↦ hσ.not_isWinningTwo hτ

/-- Over an empty alphabet `A`, Player II's unique empty strategy wins every game. -/
theorem exists_isWinningTwo_of_isEmpty [IsEmpty A] (X : Set (ℕ → A)) :
    ∃ τ : PlayerTwoStrategy A, IsWinningTwo X τ := ⟨default, fun x _ ↦ isEmptyElim (x 0)⟩

/-- Over an empty alphabet `A`, every game `G(A, X)` is determined. -/
theorem isDetermined_of_isEmpty [IsEmpty A] (X : Set (ℕ → A)) : IsDetermined X :=
  Or.inr (exists_isWinningTwo_of_isEmpty X)

/-- Over any subsingleton alphabet `A` (`|A| ≤ 1`), every game `G(A, X)` is determined. -/
theorem isDetermined_of_subsingleton [Subsingleton A] (X : Set (ℕ → A)) : IsDetermined X := by
  rcases isEmpty_or_nonempty A with hE | hne
  · exact isDetermined_of_isEmpty X
  · rcases hne with ⟨a₀⟩
    by_cases hmem : (fun _ : ℕ ↦ a₀) ∈ X
    · exact Or.inl ⟨fun _ ↦ a₀, fun x _ ↦
        (funext fun _ ↦ Subsingleton.elim _ _ : x = fun _ ↦ a₀) ▸ hmem⟩
    · exact Or.inr ⟨fun _ ↦ a₀, fun x _ hx ↦
        hmem ((funext fun _ ↦ Subsingleton.elim _ _ : (fun _ ↦ a₀) = x) ▸ hx)⟩

/-- Strategy for Player I playing `a₀` at `[]` and following `τ` on nonempty even histories. -/
def prependMoveOne (a₀ : A) (τ : PlayerTwoStrategy A) : PlayerOneStrategy A :=
  fun h ↦ match hs : h.val with
    | [] => a₀
    | _ :: t => τ ⟨t, by
        rcases h.property with ⟨k, hk⟩; simp only [hs, List.length_cons] at hk
        rcases k with _ | k <;> [omega; exact ⟨k, by omega⟩]⟩

@[simp, grind =] lemma prependMoveOne_nil (a₀ : A) (τ : PlayerTwoStrategy A)
    (he : Even ([] : List A).length) : prependMoveOne a₀ τ ⟨[], he⟩ = a₀ := rfl

@[simp, grind =] lemma prependMoveOne_cons (a₀ c : A) (τ : PlayerTwoStrategy A) (t : List A)
    (he : Even (c :: t).length) : prependMoveOne a₀ τ ⟨c :: t, he⟩ = τ ⟨t, by
      rcases he with ⟨k, hk⟩; simp only [List.length_cons] at hk
      rcases k with _ | k <;> [omega; exact ⟨k, by omega⟩]⟩ := rfl

/-- Residual Player II strategy induced by `σ : PlayerOneStrategy A` after `σ ⟨[], _⟩`. -/
def tailStrategyTwo (σ : PlayerOneStrategy A) : PlayerTwoStrategy A :=
  fun h ↦ σ ⟨σ ⟨[], by simp⟩ :: h.val, by
    rcases h.property with ⟨k, hk⟩; exact ⟨k + 1, by simp [hk, two_mul]; omega⟩⟩

/-- Residual Player I strategy induced by `τ : PlayerTwoStrategy A` after opening move `a₀`. -/
def tailStrategyOne (a₀ : A) (τ : PlayerTwoStrategy A) : PlayerOneStrategy A :=
  fun h ↦ τ ⟨a₀ :: h.val, by rcases h.property with ⟨k, hk⟩; exact ⟨k, by simp [hk, two_mul]⟩⟩

/-- Strategy for Player II dispatching on Player I's opening move `a₀` to `F a₀`. -/
def joinFirstMoveTwo (F : A → PlayerOneStrategy A) : PlayerTwoStrategy A :=
  fun h ↦ match hs : h.val with
    | [] => by exfalso; rcases h.property with ⟨k, hk⟩; simp [hs] at hk
    | a₀ :: t => F a₀ ⟨t, by
      rcases h.property with ⟨k, hk⟩; simp only [hs, List.length_cons] at hk; exact ⟨k, by omega⟩⟩

@[simp, grind =] lemma joinFirstMoveTwo_cons (F : A → PlayerOneStrategy A) (a₀ : A) (t : List A)
    (ho : Odd (a₀ :: t).length) : joinFirstMoveTwo F ⟨a₀ :: t, ho⟩ = F a₀ ⟨t, by
      rcases ho with ⟨k, hk⟩; simp only [List.length_cons] at hk; exact ⟨k, by omega⟩⟩ := rfl

private lemma seqPrefix_prependWord_singleton_succ (a₀ : A) (y : ℕ → A) (n : ℕ) :
    seqPrefix (prependWord [a₀] y) (n + 1) = a₀ :: seqPrefix y n := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_seqPrefix]; rcases i with _ | i
  · simp [prependWord_apply_of_lt (show 0 < ([a₀] : List A).length by simp)]
  · rw [prependWord_apply_of_le (show ([a₀] : List A).length ≤ i + 1 by simp)]; simp

private lemma prependWord_singleton_tail {x : ℕ → A} {a₀ : A} (hx0 : x 0 = a₀) :
    prependWord [a₀] (fun n ↦ x (1 + n)) = x :=
  prependWord_eq_self (w := [a₀]) (y := x) fun i hi ↦ by
    obtain rfl : i = 0 := by simpa using hi
    simpa using hx0

/-- `prependMoveOne a₀ τ` wins `X` for Player I when `τ` wins `{y | prependWord [a₀] y ∉ X}`. -/
theorem isWinningOne_prependMoveOne {X : Set (ℕ → A)} {a₀ : A} {τ : PlayerTwoStrategy A}
    (hτ : IsWinningTwo {y : ℕ → A | prependWord [a₀] y ∉ X} τ) :
    IsWinningOne X (prependMoveOne a₀ τ) := fun x hx ↦ by
  let y : ℕ → A := fun n ↦ x (1 + n)
  have hxy : prependWord [a₀] y = x := prependWord_singleton_tail (by simpa using hx 0)
  have hy : FollowsTwo τ y := fun k ↦ by
    have hpref : seqPrefix x (2 * (k + 1)) = a₀ :: seqPrefix y (2 * k + 1) := by
      rw [← hxy, show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      exact seqPrefix_prependWord_singleton_succ a₀ y (2 * k + 1)
    have hsub : (⟨seqPrefix x (2 * (k + 1)), even_length_seqPrefix_two_mul x (k + 1)⟩ :
        EvenHistory A) =
        ⟨a₀ :: seqPrefix y (2 * k + 1), hpref ▸ even_length_seqPrefix_two_mul x (k + 1)⟩ :=
      Subtype.ext hpref
    rw [show y (2 * k + 1) = x (2 * (k + 1)) from congrArg x (by omega), hx (k + 1),
      hsub, prependMoveOne_cons]
  simpa [hxy] using hτ hy

/-- `tailStrategyTwo σ` wins `{y | prependWord [σ ⟨[], _⟩] y ∉ X}` when `σ` wins `X`. -/
theorem IsWinningOne.tailStrategyTwo {X : Set (ℕ → A)} {σ : PlayerOneStrategy A}
    (hσ : IsWinningOne X σ) :
    IsWinningTwo {y : ℕ → A | prependWord [σ ⟨[], by simp⟩] y ∉ X} (tailStrategyTwo σ) :=
  fun y hy hmem ↦ hmem <| hσ fun k ↦ by
    let a₀ := σ ⟨[], by simp⟩
    rcases k with _ | k
    · simp [prependWord_apply_of_lt]
    · have hpref : seqPrefix (prependWord [a₀] y) (2 * (k + 1)) =
          a₀ :: seqPrefix y (2 * k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        exact seqPrefix_prependWord_singleton_succ a₀ y (2 * k + 1)
      have hcoord : prependWord [a₀] y (2 * (k + 1)) = y (2 * k + 1) := by
        rw [show 2 * (k + 1) = ([a₀] : List A).length + (2 * k + 1) by simp; omega,
          prependWord_apply_length_add]
      rw [hcoord, hy k, Descriptive.tailStrategyTwo]; exact congrArg σ (Subtype.ext hpref.symm)

/-- **First-move decomposition for Player I**: Player I wins `G(A, X)` iff there exists `a₀ : A`
such that Player II wins `{y | prependWord [a₀] y ∉ X}`. -/
theorem isWinningOne_iff_exists_firstMove {X : Set (ℕ → A)} :
    (∃ σ : PlayerOneStrategy A, IsWinningOne X σ) ↔
      ∃ a₀ : A, ∃ τ : PlayerTwoStrategy A,
        IsWinningTwo {y : ℕ → A | prependWord [a₀] y ∉ X} τ :=
  ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ ⟨[], by simp⟩, tailStrategyTwo σ, hσ.tailStrategyTwo⟩,
    fun ⟨a₀, τ, hτ⟩ ↦ ⟨prependMoveOne a₀ τ, isWinningOne_prependMoveOne hτ⟩⟩

/-- `tailStrategyOne a₀ τ` wins `{y | prependWord [a₀] y ∉ X}` when `τ` wins `X`. -/
theorem IsWinningTwo.tailStrategyOne {X : Set (ℕ → A)} {τ : PlayerTwoStrategy A}
    (hτ : IsWinningTwo X τ) (a₀ : A) :
    IsWinningOne {y : ℕ → A | prependWord [a₀] y ∉ X} (tailStrategyOne a₀ τ) :=
  fun y hy ↦ hτ fun k ↦ by
    have hpref := seqPrefix_prependWord_singleton_succ a₀ y (2 * k)
    have hcoord : prependWord [a₀] y (2 * k + 1) = y (2 * k) := by
      rw [show 2 * k + 1 = ([a₀] : List A).length + 2 * k by simp; omega,
        prependWord_apply_length_add]
    rw [hcoord, hy k, Descriptive.tailStrategyOne]; exact congrArg τ (Subtype.ext hpref.symm)

/-- `joinFirstMoveTwo F` wins `X` when each `F a₀` wins `{y | prependWord [a₀] y ∉ X}`. -/
theorem isWinningTwo_joinFirstMoveTwo {X : Set (ℕ → A)} {F : A → PlayerOneStrategy A}
    (hF : ∀ a₀ : A, IsWinningOne {y : ℕ → A | prependWord [a₀] y ∉ X} (F a₀)) :
    IsWinningTwo X (joinFirstMoveTwo F) := fun x hx ↦ by
  let a₀ := x 0; let y : ℕ → A := fun n ↦ x (1 + n)
  have hxy : prependWord [a₀] y = x := prependWord_singleton_tail rfl
  have hy : FollowsOne (F a₀) y := fun k ↦ by
    have hpref : seqPrefix x (2 * k + 1) = a₀ :: seqPrefix y (2 * k) :=
      hxy ▸ seqPrefix_prependWord_singleton_succ a₀ y (2 * k)
    have hsub : (⟨seqPrefix x (2 * k + 1), odd_length_seqPrefix_two_mul_add_one x k⟩ :
        OddHistory A) =
        ⟨a₀ :: seqPrefix y (2 * k), hpref ▸ odd_length_seqPrefix_two_mul_add_one x k⟩ :=
      Subtype.ext hpref
    rw [show y (2 * k) = x (2 * k + 1) from congrArg x (by omega), hx k,
      hsub, joinFirstMoveTwo_cons]
  simpa [hxy] using hF a₀ hy

/-- **First-move decomposition for Player II**: Player II wins `G(A, X)` iff for every `a₀ : A`,
Player I wins `{y | prependWord [a₀] y ∉ X}`. -/
theorem isWinningTwo_iff_forall_firstMove {X : Set (ℕ → A)} :
    (∃ τ : PlayerTwoStrategy A, IsWinningTwo X τ) ↔
      ∀ a₀ : A, ∃ σ : PlayerOneStrategy A,
        IsWinningOne {y : ℕ → A | prependWord [a₀] y ∉ X} σ :=
  ⟨fun ⟨τ, hτ⟩ a₀ ↦ ⟨tailStrategyOne a₀ τ, hτ.tailStrategyOne a₀⟩,
    fun h ↦ let ⟨F, hF⟩ := Classical.axiomOfChoice h; ⟨joinFirstMoveTwo F,
      isWinningTwo_joinFirstMoveTwo hF⟩⟩

/-- `X` is determined whenever `{y | prependWord [a₀] y ∉ X}` is determined for every `a₀ : A`. -/
theorem isDetermined_of_forall_firstMove {X : Set (ℕ → A)}
    (h : ∀ a₀ : A, IsDetermined {y : ℕ → A | prependWord [a₀] y ∉ X}) : IsDetermined X := by
  by_cases hex : ∃ a₀ : A, ∃ τ : PlayerTwoStrategy A,
      IsWinningTwo {y : ℕ → A | prependWord [a₀] y ∉ X} τ
  · exact Or.inl (isWinningOne_iff_exists_firstMove.mpr hex)
  · exact Or.inr (isWinningTwo_iff_forall_firstMove.mpr fun a₀ ↦
      (h a₀).resolve_right fun h₂ ↦ hex ⟨a₀, h₂⟩)

/-- Lifted payoff `X_f ⊆ (ℕ → B)`: either the first exit index from `range f` is odd, or
`y = f ∘ x` with `x ∈ X`. -/
def liftPayoffInjective (f : A → B) (X : Set (ℕ → A)) : Set (ℕ → B) :=
  {y : ℕ → B | (∃ k : ℕ, (∀ m < 2 * k + 1, y m ∈ range f) ∧ y (2 * k + 1) ∉ range f) ∨
    ∃ x ∈ X, f ∘ x = y}

lemma liftPayoffInjective_def (f : A → B) (X : Set (ℕ → A)) : liftPayoffInjective f X =
    {y : ℕ → B | (∃ k : ℕ, (∀ m < 2 * k + 1, y m ∈ range f) ∧ y (2 * k + 1) ∉ range f) ∨
      ∃ x ∈ X, f ∘ x = y} := rfl

@[simp, grind =] lemma mem_liftPayoffInjective_iff {f : A → B} {X : Set (ℕ → A)} {y : ℕ → B} :
    y ∈ liftPayoffInjective f X ↔
      (∃ k : ℕ, (∀ m < 2 * k + 1, y m ∈ range f) ∧ y (2 * k + 1) ∉ range f) ∨
        ∃ x ∈ X, f ∘ x = y := Iff.rfl

private lemma map_seqPrefix (f : A → B) (x : ℕ → A) (n : ℕ) :
    (seqPrefix x n).map f = seqPrefix (f ∘ x) n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private lemma seqPrefix_congr {x y : ℕ → B} {n : ℕ} (h : ∀ i < n, x i = y i) :
    seqPrefix x n = seqPrefix y n :=
  List.ext_getElem (by simp) fun i hi _ ↦ by
    rw [getElem_seqPrefix, getElem_seqPrefix]; exact h i (by simpa using hi)

private lemma exists_preimage_strategyOne_step [Nonempty A] {f : A → B} {X : Set (ℕ → A)}
    {σ' : PlayerOneStrategy B} (hσ' : IsWinningOne (liftPayoffInjective f X) σ') {x : ℕ → A}
    {k : ℕ} (ih : ∀ j < k, (f ∘ x) (2 * j) =
      σ' ⟨seqPrefix (f ∘ x) (2 * j), even_length_seqPrefix_two_mul (f ∘ x) j⟩) :
    ∃ a : A, f a = σ' ⟨seqPrefix (f ∘ x) (2 * k), even_length_seqPrefix_two_mul (f ∘ x) k⟩ := by
  classical
  by_contra hnot
  let b' : ℕ → B := fun m ↦ if m < k then f (x (2 * m + 1)) else f (Classical.arbitrary A)
  have hzy (m : ℕ) (hm : m < 2 * k) : playAgainstOne σ' b' m = (f ∘ x) m := by
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · rw [playAgainstOne_two_mul, ih j (by omega)]
        exact congrArg σ' (evenHistory_ext (seqPrefix_congr fun i hi ↦ ihm i hi (by omega)))
      · simp [b', show j < k by omega]
  have hz_bad : playAgainstOne σ' b' (2 * k) ∉ range f := by
    rw [playAgainstOne_two_mul, mem_range, congrArg σ' (evenHistory_ext (seqPrefix_congr hzy))]
    exact hnot
  rcases hσ' (followsOne_playAgainstOne σ' b') with ⟨r, hr_lt, hr_out⟩ | ⟨x', _, hx'⟩
  · rcases lt_or_ge (2 * k) (2 * r + 1) with hkr | hkr
    · exact hz_bad (hr_lt (2 * k) hkr)
    · rw [hzy (2 * r + 1) (by omega)] at hr_out; exact hr_out ⟨x (2 * r + 1), rfl⟩
  · exact hz_bad ⟨x' (2 * k), congrFun hx' (2 * k)⟩

private lemma exists_preimage_strategyTwo_step [Nonempty A] {f : A → B} {X : Set (ℕ → A)}
    {τ' : PlayerTwoStrategy B} (hτ' : IsWinningTwo (liftPayoffInjective f X) τ') {x : ℕ → A}
    {k : ℕ} (ih : ∀ j < k, (f ∘ x) (2 * j + 1) =
      τ' ⟨seqPrefix (f ∘ x) (2 * j + 1), odd_length_seqPrefix_two_mul_add_one (f ∘ x) j⟩) :
    ∃ a : A, f a =
      τ' ⟨seqPrefix (f ∘ x) (2 * k + 1), odd_length_seqPrefix_two_mul_add_one (f ∘ x) k⟩ := by
  classical
  by_contra hnot
  let a' : ℕ → B := fun m ↦ if m ≤ k then f (x (2 * m)) else f (Classical.arbitrary A)
  have hzy (m : ℕ) (hm : m < 2 * k + 1) : playAgainstTwo τ' a' m = (f ∘ x) m := by
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
      · simp [a', show j ≤ k by omega]
      · rw [playAgainstTwo_two_mul_add_one, ih j (by omega)]
        exact congrArg τ' (oddHistory_ext (seqPrefix_congr fun i hi ↦ ihm i hi (by omega)))
  have hz_bad : playAgainstTwo τ' a' (2 * k + 1) ∉ range f := by
    rw [playAgainstTwo_two_mul_add_one, mem_range,
      congrArg τ' (oddHistory_ext (seqPrefix_congr hzy))]; exact hnot
  exact hτ' (followsTwo_playAgainstTwo τ' a')
    (Or.inl ⟨k, fun m hm ↦ hzy m hm ▸ ⟨x m, rfl⟩, hz_bad⟩)

/-- **Alphabet monotonicity for a single payoff**: if `f : A → B` is injective and
`liftPayoffInjective f X` is determined on `B`, then `X` is determined on `A`. -/
theorem IsDetermined.of_liftPayoffInjective {f : A → B} (hf : Injective f) {X : Set (ℕ → A)}
    (h : IsDetermined (liftPayoffInjective f X)) : IsDetermined X := by
  classical
  rcases isEmpty_or_nonempty A with hE | hne
  · exact isDetermined_of_isEmpty X
  rcases h with ⟨σ', hσ'⟩ | ⟨τ', hτ'⟩
  · let σ : PlayerOneStrategy A := fun s ↦
      if hm : ∃ a : A, f a = σ' ⟨s.val.map f, by simpa using s.property⟩ then hm.choose
      else Classical.arbitrary A
    refine Or.inl ⟨σ, fun x hx ↦ ?_⟩
    have hy_step (k : ℕ) : (f ∘ x) (2 * k) =
        σ' ⟨seqPrefix (f ∘ x) (2 * k), even_length_seqPrefix_two_mul (f ∘ x) k⟩ := by
      induction k using Nat.strongRecOn with
      | ind k ih =>
        have heq : σ' ⟨(seqPrefix x (2 * k)).map f, by simp⟩ =
            σ' ⟨seqPrefix (f ∘ x) (2 * k), even_length_seqPrefix_two_mul (f ∘ x) k⟩ :=
          congrArg σ' (evenHistory_ext (map_seqPrefix f x (2 * k)))
        change f (x (2 * k)) = _; rw [hx k]; dsimp only [σ]; split_ifs with hm
        · exact hm.choose_spec.trans heq
        · exact False.elim (hm (heq.symm ▸ exists_preimage_strategyOne_step hσ' ih))
    rcases hσ' hy_step with ⟨r, _, hr_out⟩ | ⟨x', hx'X, hx'eq⟩
    · exact False.elim (hr_out ⟨x (2 * r + 1), rfl⟩)
    · exact (funext fun n ↦ hf (congrFun hx'eq n) : x' = x) ▸ hx'X
  · let τ : PlayerTwoStrategy A := fun s ↦
      if hm : ∃ a : A, f a = τ' ⟨s.val.map f, by simpa using s.property⟩ then hm.choose
      else Classical.arbitrary A
    refine Or.inr ⟨τ, fun x hx hxX ↦ ?_⟩
    have hy_step (k : ℕ) : (f ∘ x) (2 * k + 1) =
        τ' ⟨seqPrefix (f ∘ x) (2 * k + 1), odd_length_seqPrefix_two_mul_add_one (f ∘ x) k⟩ := by
      induction k using Nat.strongRecOn with
      | ind k ih =>
        have heq : τ' ⟨(seqPrefix x (2 * k + 1)).map f, by simp⟩ =
            τ' ⟨seqPrefix (f ∘ x) (2 * k + 1), odd_length_seqPrefix_two_mul_add_one (f ∘ x) k⟩ :=
          congrArg τ' (oddHistory_ext (map_seqPrefix f x (2 * k + 1)))
        change f (x (2 * k + 1)) = _; rw [hx k]; dsimp only [τ]; split_ifs with hm
        · exact hm.choose_spec.trans heq
        · exact False.elim (hm (heq.symm ▸ exists_preimage_strategyTwo_step hτ' ih))
    exact hτ' hy_step (Or.inr ⟨x, hxX, rfl⟩)

/-- **Alphabet monotonicity**: if `Injective f`, global determinacy on `B` implies it on `A`. -/
theorem forall_isDetermined_of_injective {f : A → B} (hf : Injective f)
    (hB : ∀ Y : Set (ℕ → B), IsDetermined Y) (X : Set (ℕ → A)) : IsDetermined X :=
  (hB (liftPayoffInjective f X)).of_liftPayoffInjective hf

end StrategiesAndDeterminacy

end Descriptive
