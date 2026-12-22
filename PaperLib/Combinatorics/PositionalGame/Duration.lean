module

public import PaperLib.Combinatorics.PositionalGame.PickerChooser

/-!
# Bounded-Round Determinacy and Game Duration for Picker–Chooser Games

Bounded-round game trees, delay strategies, finite bounded-round determinacy, optimal round counts
`pickerMinRounds` and `waiterClientMinRounds`, composable bounded-round strategy combinators
(`PickerForcesWithin`), stateful delay invariant lower bounds, and exact round-count evaluations for
biased Picker–Chooser (Waiter–Client) positional games.

## Bias Convention

In `PaperLib.Combinatorics.PositionalGame.PickerChooser` and throughout this module, the integer
bias parameter `b : ℕ` denotes the exact number of elements `Q.card = b` that Picker offers per
round. Under the standard Waiter–Client bias convention `b_WC`, Waiter offers `b_WC + 1` elements
per round and Client keeps one while discarding `b_WC`, so `waiterClientMinRounds b ℱ` is defined
as `pickerMinRounds (b + 1) ℱ` (in particular, the unbiased Waiter–Client game `b_WC = 1`
corresponds to `b = 2`).

## Main declarations

- `Combinatorics.PickerWinsWithinFrom`, `Combinatorics.PickerWinsWithin`,
  `Combinatorics.pickerWinsWithin_def`, `Combinatorics.ChooserDelaysFrom`,
  `Combinatorics.ChooserDelaysFrom.of_forall_exists`, `Combinatorics.ChooserDelays`,
  `Combinatorics.chooserDelays_def`
- `Combinatorics.not_pickerWinsWithinFrom_zero_bias`,
  `Combinatorics.not_chooserDelaysFrom_zero_bias`,
  `Combinatorics.not_pickerWinsWithin_zero_bias`, `Combinatorics.not_chooserDelays_zero_bias`,
  `Combinatorics.pickerWinsWithinFrom_zero_iff`, `Combinatorics.chooserDelaysFrom_zero_iff`,
  `Combinatorics.pickerWinsWithinFrom_succ_iff`, `Combinatorics.chooserDelaysFrom_succ_iff`,
  `Combinatorics.PickerWinsWithinFrom.mono_rounds`, `Combinatorics.PickerWinsWithin.mono_rounds`,
  `Combinatorics.ChooserDelaysFrom.anti_rounds`, `Combinatorics.ChooserDelays.anti_rounds`,
  `Combinatorics.PickerWinsWithinFrom.mono_family`, `Combinatorics.PickerWinsWithin.mono_family`,
  `Combinatorics.ChooserDelaysFrom.anti_family`, `Combinatorics.ChooserDelays.anti_family`,
  `Combinatorics.PickerWinsWithinFrom.mono_state`,
  `Combinatorics.PickerWinsWithinFrom.anti_bias_state`, `Combinatorics.PickerWinsWithin.anti_bias`
- `Combinatorics.chooserDelaysFrom_iff_not_pickerWinsWithinFrom`,
  `Combinatorics.chooserDelays_iff_not_pickerWinsWithin`,
  `Combinatorics.pickerWinsWithin_iff_not_chooserDelays`, `Combinatorics.ChooserDelays.mono_bias`,
  `Combinatorics.PickerWinsWithinFrom.to_pickerWinsFrom`,
  `Combinatorics.PickerWinsWithin.to_pickerWins`,
  `Combinatorics.PickerWinsFrom.pickerWinsWithinFrom_div`,
  `Combinatorics.PickerWins.pickerWinsWithin_card_div`,
  `Combinatorics.exists_pickerWinsWithinFrom_iff`, `Combinatorics.exists_pickerWinsWithin_iff`,
  `Combinatorics.pickerWins_iff_pickerWinsWithin_card_div`
- `Combinatorics.pickerMinRoundsFrom`, `Combinatorics.pickerMinRoundsFrom_def`,
  `Combinatorics.pickerMinRounds`, `Combinatorics.pickerMinRounds_def`,
  `Combinatorics.pickerMinRounds_eq_pickerMinRoundsFrom`, `Combinatorics.waiterClientMinRounds`,
  `Combinatorics.waiterClientMinRounds_def`,
  `Combinatorics.waiterClientMinRounds_eq_pickerMinRounds`,
  `Combinatorics.pickerMinRounds_zero_bias`,
  `Combinatorics.pickerMinRoundsFrom_le_of_pickerWinsWithinFrom`,
  `Combinatorics.pickerMinRounds_le_of_pickerWinsWithin`,
  `Combinatorics.pickerWinsWithinFrom_pickerMinRoundsFrom`,
  `Combinatorics.PickerWinsFrom.pickerWinsWithinFrom_pickerMinRoundsFrom`,
  `Combinatorics.pickerWinsWithin_pickerMinRounds`,
  `Combinatorics.PickerWins.pickerWinsWithin_pickerMinRounds`,
  `Combinatorics.pickerWinsWithin_of_pickerMinRounds_le`,
  `Combinatorics.PickerWins.pickerWinsWithin_of_pickerMinRounds_le`,
  `Combinatorics.pickerMinRounds_le_div_card`, `Combinatorics.le_pickerMinRounds_of_chooserDelays`,
  `Combinatorics.PickerWins.le_pickerMinRounds_of_chooserDelays`,
  `Combinatorics.chooserDelays_of_lt_pickerMinRounds`, `Combinatorics.pickerMinRounds_mono_bias`,
  `Combinatorics.pickerMinRounds_anti_family`,
  `Combinatorics.PickerWins.pickerMinRounds_anti_family`,
  `Combinatorics.pickerMinRounds_mapFamily`, `Combinatorics.waiterClientMinRounds_mapFamily`
- `Combinatorics.PickerForcesWithin`, `Combinatorics.PickerForcesWithin.mono_rounds`,
  `Combinatorics.PickerForcesWithin.mono_post`, `Combinatorics.PickerForcesWithin.bind`,
  `Combinatorics.PickerForcesWithin.pair`,
  `Combinatorics.PickerForcesWithin.to_pickerWinsWithinFrom`,
  `Combinatorics.pickerMinRounds_le_of_pickerForcesWithin`,
  `Combinatorics.pickerForcesWithin_of_potential`,
  `Combinatorics.pickerWinsWithinFrom_lower_of_stateful_invariant`,
  `Combinatorics.pickerWinsWithin_lower_of_stateful_invariant`,
  `Combinatorics.le_pickerMinRounds_of_stateful_invariant`,
  `Combinatorics.le_pickerMinRounds_of_stateful_invariant_of_pickerWins`,
  `Combinatorics.le_waiterClientMinRounds_of_stateful_invariant`,
  `Combinatorics.le_waiterClientMinRounds_of_stateful_invariant_of_pickerWins`,
  `Combinatorics.le_pickerMinRounds_of_invariant`,
  `Combinatorics.le_pickerMinRounds_of_invariant_of_pickerWins`
- `Combinatorics.pickerMinRounds_hittingFamily`, `Combinatorics.pickerMinRounds_hittingFamily_self`,
  `Combinatorics.pickerMinRounds_principalUpper`, `Combinatorics.pickerMinRounds_dictator`,
  `Combinatorics.waiterClientMinRounds_hittingFamily`,
  `Combinatorics.exists_pickerWinsWithin_fin_three`,
  `Combinatorics.exists_chooserDelays_fin_three`,
  `Combinatorics.pickerMinRounds_principalUpper_fin_three`,
  `Combinatorics.waiterClientMinRounds_hittingFamily_fin_three`

## References

* Vojtěch Dvořák, *Waiter-Client Triangle-Factor Game on the Edges of the Complete Graph*,
  arXiv:2103.00066 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace Combinatorics

/-! ### Board State Helpers -/

section BoardHelpers
variable {X : Type*} [DecidableEq X]

private lemma union_step_eq {S D Q : Finset X} {q : X} (hq : q ∈ Q) :
    insert q S ∪ (D ∪ Q.erase q) = S ∪ D ∪ Q := by
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ((rfl | hxS) | (hxD | ⟨_, hxQ⟩))
    · exact Or.inr hq
    · exact Or.inl (Or.inl hxS)
    · exact Or.inl (Or.inr hxD)
    · exact Or.inr hxQ
  · rintro ((hxS | hxD) | hxQ)
    · exact Or.inl (Or.inr hxS)
    · exact Or.inr (Or.inl hxD)
    · by_cases hxq : x = q
      · exact Or.inl (Or.inl hxq)
      · exact Or.inr (Or.inr ⟨hxq, hxQ⟩)

variable [Fintype X]

private lemma sdiff_step_eq {S D Q : Finset X} {q : X} (hq : q ∈ Q) :
    Finset.univ \ (insert q S ∪ (D ∪ Q.erase q)) = (Finset.univ \ (S ∪ D)) \ Q := by
  rw [union_step_eq hq]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or]

private lemma card_sdiff_step {S D Q : Finset X} {q : X}
    (hSub : Q ⊆ Finset.univ \ (S ∪ D)) (hq : q ∈ Q) :
    (Finset.univ \ (insert q S ∪ (D ∪ Q.erase q))).card + Q.card =
      (Finset.univ \ (S ∪ D)).card := by
  rw [sdiff_step_eq hq]
  exact Finset.card_sdiff_add_card_eq_card hSub

private lemma disjoint_step {S D Q : Finset X} {q : X}
    (hDisj : Disjoint S D) (hSub : Q ⊆ Finset.univ \ (S ∪ D)) (hq : q ∈ Q) :
    Disjoint (insert q S) (D ∪ Q.erase q) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have hQDisj : ∀ y ∈ Q, y ∉ S ∧ y ∉ D := fun y hy ↦ by
    have hMem := Finset.mem_sdiff.mp (hSub hy)
    simpa [Finset.mem_union] using hMem.2
  rcases Finset.mem_insert.mp hx₁ with rfl | hxS
  · rcases Finset.mem_union.mp hx₂ with hxD | hxEr
    · exact (hQDisj x hq).2 hxD
    · exact (Finset.mem_erase.mp hxEr).1 rfl
  · rcases Finset.mem_union.mp hx₂ with hxD | hxEr
    · exact Finset.disjoint_left.mp hDisj hxS hxD
    · exact (hQDisj x (Finset.mem_erase.mp hxEr).2).1 hxS

end BoardHelpers

/-! ### Bounded-Round Game Predicates -/

section BoundedGamePredicates
variable {X : Type*} [Fintype X]

/-- Picker has a winning strategy in the $b$-biased Picker–Chooser game on $\mathcal{F}$ from
position `(S, D)` completing in at most `k` additional rounds (`0 < b`). Note that `done` triggers
immediately whenever `S ∈ ℱ`, without requiring fewer than `b` unclaimed elements to remain. -/
inductive PickerWinsWithinFrom [DecidableEq X] (b : ℕ) (ℱ : Set (Finset X)) :
    ℕ → Finset X → Finset X → Prop where
  | done {k : ℕ} {S D : Finset X} (hb : 0 < b) (hWin : S ∈ ℱ) :
      PickerWinsWithinFrom b ℱ k S D
  | step {k : ℕ} {S D Q : Finset X} (hb : 0 < b)
      (hSub : Q ⊆ Finset.univ \ (S ∪ D)) (hCard : Q.card = b)
      (hNext : ∀ q ∈ Q, PickerWinsWithinFrom b ℱ k (insert q S) (D ∪ Q.erase q)) :
      PickerWinsWithinFrom b ℱ (k + 1) S D

/-- Picker has a strategy in the $b$-biased Picker–Chooser game on $\mathcal{F}$ from the empty
initial board `(∅, ∅)` that achieves a set in $\mathcal{F}$ within at most `k` rounds. -/
def PickerWinsWithin (b : ℕ) (ℱ : Set (Finset X)) (k : ℕ) : Prop :=
  by classical exact PickerWinsWithinFrom b ℱ k ∅ ∅

/-- Definitional unfolding of `Combinatorics.PickerWinsWithin` for any `DecidableEq` instance. -/
lemma pickerWinsWithin_def [DecidableEq X] (b : ℕ) (ℱ : Set (Finset X)) (k : ℕ) :
    PickerWinsWithin b ℱ k ↔ PickerWinsWithinFrom b ℱ k ∅ ∅ := by
  simp only [PickerWinsWithin]
  convert Iff.rfl

/-- Chooser has a delay strategy in the $b$-biased Picker–Chooser game on $\mathcal{F}$ from
position `(S, D)` avoiding `S' ∈ ℱ` for `m` rounds (`0 < b`): `zero` requires `S ∉ ℱ` at the
current state, and `step` selects a response `resp Q ∈ Q.1` to every valid $b$-element offer `Q`
preserving the delay invariant for `m` further rounds. -/
inductive ChooserDelaysFrom [DecidableEq X] (b : ℕ) (ℱ : Set (Finset X)) :
    ℕ → Finset X → Finset X → Prop where
  | zero {S D : Finset X} (hb : 0 < b) (hSafe : S ∉ ℱ) :
      ChooserDelaysFrom b ℱ 0 S D
  | step {m : ℕ} {S D : Finset X} (hb : 0 < b) (hSafe : S ∉ ℱ)
      (resp : {Q : Finset X // Q ⊆ Finset.univ \ (S ∪ D) ∧ Q.card = b} → X)
      (hMem : ∀ Q, resp Q ∈ Q.val)
      (hNext : ∀ Q, ChooserDelaysFrom b ℱ m (insert (resp Q) S) (D ∪ Q.val.erase (resp Q))) :
      ChooserDelaysFrom b ℱ (m + 1) S D

/-- Step introduction rule for `Combinatorics.ChooserDelaysFrom` from an existential response for
every valid $b$-element offer. -/
lemma ChooserDelaysFrom.of_forall_exists [DecidableEq X] {b m : ℕ} (hb : 0 < b)
    {ℱ : Set (Finset X)} {S D : Finset X} (hSafe : S ∉ ℱ)
    (hResp : ∀ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) → Q.card = b →
      ∃ q ∈ Q, ChooserDelaysFrom b ℱ m (insert q S) (D ∪ Q.erase q)) :
    ChooserDelaysFrom b ℱ (m + 1) S D := by
  classical
  have hEx : ∀ Q : {Q : Finset X // Q ⊆ Finset.univ \ (S ∪ D) ∧ Q.card = b},
      ∃ q ∈ Q.val, ChooserDelaysFrom b ℱ m (insert q S) (D ∪ Q.val.erase q) :=
    fun Q ↦ hResp Q.val Q.property.1 Q.property.2
  exact ChooserDelaysFrom.step hb hSafe (fun Q ↦ (hEx Q).choose)
    (fun Q ↦ (hEx Q).choose_spec.1) (fun Q ↦ (hEx Q).choose_spec.2)

/-- Chooser has a strategy in the $b$-biased Picker–Chooser game on $\mathcal{F}$ from the empty
initial board `(∅, ∅)` avoiding winning sets in $\mathcal{F}$ for at least `m` rounds. -/
def ChooserDelays (b : ℕ) (ℱ : Set (Finset X)) (m : ℕ) : Prop :=
  by classical exact ChooserDelaysFrom b ℱ m ∅ ∅

/-- Definitional unfolding of `Combinatorics.ChooserDelays` for any `DecidableEq` instance. -/
lemma chooserDelays_def [DecidableEq X] (b : ℕ) (ℱ : Set (Finset X)) (m : ℕ) :
    ChooserDelays b ℱ m ↔ ChooserDelaysFrom b ℱ m ∅ ∅ := by
  simp only [ChooserDelays]
  convert Iff.rfl

/-! ### Unfolding, Boundary, and Structural Monotonicity Lemmas -/

/-- Any bounded-round winning witness for Picker forces `0 < b`. -/
lemma PickerWinsWithinFrom.bias_pos [DecidableEq X] {b : ℕ} {ℱ : Set (Finset X)}
    {k : ℕ} {S D : Finset X} (h : PickerWinsWithinFrom b ℱ k S D) : 0 < b := by
  cases h with
  | done hb _ => exact hb
  | step hb _ _ _ => exact hb

/-- Any delay witness for Chooser forces `0 < b`. -/
lemma ChooserDelaysFrom.bias_pos [DecidableEq X] {b : ℕ} {ℱ : Set (Finset X)}
    {m : ℕ} {S D : Finset X} (h : ChooserDelaysFrom b ℱ m S D) : 0 < b := by
  cases h with
  | zero hb _ => exact hb
  | step hb _ _ _ _ => exact hb

/-- Any initial-board delay witness for Chooser forces `0 < b`. -/
lemma ChooserDelays.bias_pos {b : ℕ} {ℱ : Set (Finset X)} {m : ℕ}
    (h : ChooserDelays b ℱ m) : 0 < b := by
  classical
  exact ((chooserDelays_def b ℱ m).mp h).bias_pos

/-- Picker cannot win within `k` rounds at bias `0`. -/
@[simp] lemma not_pickerWinsWithinFrom_zero_bias [DecidableEq X] (ℱ : Set (Finset X))
    (k : ℕ) (S D : Finset X) : ¬ PickerWinsWithinFrom 0 ℱ k S D :=
  fun h ↦ Nat.lt_irrefl 0 h.bias_pos

/-- Chooser cannot delay for `m` rounds at bias `0`. -/
@[simp] lemma not_chooserDelaysFrom_zero_bias [DecidableEq X] (ℱ : Set (Finset X))
    (m : ℕ) (S D : Finset X) : ¬ ChooserDelaysFrom 0 ℱ m S D :=
  fun h ↦ Nat.lt_irrefl 0 h.bias_pos

/-- Picker cannot win from the empty board at bias `0`. -/
@[simp] lemma not_pickerWinsWithin_zero_bias (ℱ : Set (Finset X)) (k : ℕ) :
    ¬ PickerWinsWithin 0 ℱ k := by
  classical
  exact (pickerWinsWithin_def 0 ℱ k).not.mpr (not_pickerWinsWithinFrom_zero_bias ℱ k ∅ ∅)

/-- Chooser cannot delay from the empty board at bias `0`. -/
@[simp] lemma not_chooserDelays_zero_bias (ℱ : Set (Finset X)) (m : ℕ) :
    ¬ ChooserDelays 0 ℱ m := by
  classical
  exact (chooserDelays_def 0 ℱ m).not.mpr (not_chooserDelaysFrom_zero_bias ℱ m ∅ ∅)

/-- Zero-round characterization for `Combinatorics.PickerWinsWithinFrom`. -/
@[simp] lemma pickerWinsWithinFrom_zero_iff [DecidableEq X] (b : ℕ) (ℱ : Set (Finset X))
    (S D : Finset X) : PickerWinsWithinFrom b ℱ 0 S D ↔ 0 < b ∧ S ∈ ℱ := by
  constructor
  · intro h
    cases h with
    | done hb hWin => exact ⟨hb, hWin⟩
  · rintro ⟨hb, hWin⟩
    exact PickerWinsWithinFrom.done hb hWin

/-- Zero-round characterization for `Combinatorics.ChooserDelaysFrom`. -/
@[simp] lemma chooserDelaysFrom_zero_iff [DecidableEq X] (b : ℕ) (ℱ : Set (Finset X))
    (S D : Finset X) : ChooserDelaysFrom b ℱ 0 S D ↔ 0 < b ∧ S ∉ ℱ := by
  constructor
  · intro h
    cases h with
    | zero hb hSafe => exact ⟨hb, hSafe⟩
  · rintro ⟨hb, hSafe⟩
    exact ChooserDelaysFrom.zero hb hSafe

/-- Successor-round unfolding for `Combinatorics.PickerWinsWithinFrom`. -/
lemma pickerWinsWithinFrom_succ_iff [DecidableEq X] (b : ℕ) (ℱ : Set (Finset X))
    (k : ℕ) (S D : Finset X) :
    PickerWinsWithinFrom b ℱ (k + 1) S D ↔
      0 < b ∧ (S ∈ ℱ ∨ ∃ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) ∧ Q.card = b ∧
        ∀ q ∈ Q, PickerWinsWithinFrom b ℱ k (insert q S) (D ∪ Q.erase q)) := by
  constructor
  · intro h
    cases h with
    | done hb hWin => exact ⟨hb, Or.inl hWin⟩
    | step hb hSub hCard hNext => exact ⟨hb, Or.inr ⟨_, hSub, hCard, hNext⟩⟩
  · rintro ⟨hb, hWin | ⟨Q, hSub, hCard, hNext⟩⟩
    · exact PickerWinsWithinFrom.done hb hWin
    · exact PickerWinsWithinFrom.step hb hSub hCard hNext

/-- Successor-round unfolding for `Combinatorics.ChooserDelaysFrom`. -/
lemma chooserDelaysFrom_succ_iff [DecidableEq X] (b : ℕ) (ℱ : Set (Finset X))
    (m : ℕ) (S D : Finset X) :
    ChooserDelaysFrom b ℱ (m + 1) S D ↔
      0 < b ∧ S ∉ ℱ ∧ ∀ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) → Q.card = b →
        ∃ q ∈ Q, ChooserDelaysFrom b ℱ m (insert q S) (D ∪ Q.erase q) := by
  constructor
  · intro h
    cases h with
    | step hb hSafe resp hMem hNext =>
      exact ⟨hb, hSafe, fun Q hSub hCard ↦
        ⟨resp ⟨Q, hSub, hCard⟩, hMem ⟨Q, hSub, hCard⟩, hNext ⟨Q, hSub, hCard⟩⟩⟩
  · rintro ⟨hb, hSafe, hResp⟩
    exact ChooserDelaysFrom.of_forall_exists hb hSafe hResp

/-- Round monotonicity for `Combinatorics.PickerWinsWithinFrom`: winning within `k₁` rounds
implies winning within any `k₂ ≥ k₁` rounds. -/
lemma PickerWinsWithinFrom.mono_rounds [DecidableEq X] {b : ℕ} {ℱ : Set (Finset X)}
    {k₁ k₂ : ℕ} (hLe : k₁ ≤ k₂) {S D : Finset X} (h : PickerWinsWithinFrom b ℱ k₁ S D) :
    PickerWinsWithinFrom b ℱ k₂ S D := by
  induction h generalizing k₂ with
  | done hb hWin => exact PickerWinsWithinFrom.done hb hWin
  | step hb hSub hCard _ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂' => exact PickerWinsWithinFrom.step hb hSub hCard fun q hq ↦ ih q hq (by omega)

/-- Round monotonicity for `Combinatorics.PickerWinsWithin`. -/
lemma PickerWinsWithin.mono_rounds {b : ℕ} {ℱ : Set (Finset X)} {k₁ k₂ : ℕ}
    (hLe : k₁ ≤ k₂) (h : PickerWinsWithin b ℱ k₁) : PickerWinsWithin b ℱ k₂ := by
  classical
  exact (pickerWinsWithin_def b ℱ k₂).mpr
    (((pickerWinsWithin_def b ℱ k₁).mp h).mono_rounds hLe)

/-- Round antitonicity for `Combinatorics.ChooserDelaysFrom`: delaying for `m₂` rounds implies
delaying for any `m₁ ≤ m₂` rounds. -/
lemma ChooserDelaysFrom.anti_rounds [DecidableEq X] {b : ℕ} {ℱ : Set (Finset X)}
    {m₁ m₂ : ℕ} (hLe : m₁ ≤ m₂) {S D : Finset X} (h : ChooserDelaysFrom b ℱ m₂ S D) :
    ChooserDelaysFrom b ℱ m₁ S D := by
  induction h generalizing m₁ with
  | zero hb hSafe =>
    cases Nat.le_zero.mp hLe
    exact ChooserDelaysFrom.zero hb hSafe
  | step hb hSafe resp hMem _ ih =>
    cases m₁ with
    | zero => exact ChooserDelaysFrom.zero hb hSafe
    | succ m₁' =>
      exact ChooserDelaysFrom.step hb hSafe resp hMem fun Q ↦ ih Q (by omega)

/-- Round antitonicity for `Combinatorics.ChooserDelays`. -/
lemma ChooserDelays.anti_rounds {b : ℕ} {ℱ : Set (Finset X)} {m₁ m₂ : ℕ}
    (hLe : m₁ ≤ m₂) (h : ChooserDelays b ℱ m₂) : ChooserDelays b ℱ m₁ := by
  classical
  exact (chooserDelays_def b ℱ m₁).mpr
    (((chooserDelays_def b ℱ m₂).mp h).anti_rounds hLe)

/-- Family monotonicity for `Combinatorics.PickerWinsWithinFrom`. -/
lemma PickerWinsWithinFrom.mono_family [DecidableEq X] {b : ℕ} {ℱ₁ ℱ₂ : Set (Finset X)}
    (hSub : ℱ₁ ⊆ ℱ₂) {k : ℕ} {S D : Finset X} (h : PickerWinsWithinFrom b ℱ₁ k S D) :
    PickerWinsWithinFrom b ℱ₂ k S D := by
  induction h with
  | done hb hWin => exact PickerWinsWithinFrom.done hb (hSub hWin)
  | step hb hQSub hCard _ ih => exact PickerWinsWithinFrom.step hb hQSub hCard ih

/-- Family monotonicity for `Combinatorics.PickerWinsWithin`. -/
lemma PickerWinsWithin.mono_family {b : ℕ} {ℱ₁ ℱ₂ : Set (Finset X)}
    (hSub : ℱ₁ ⊆ ℱ₂) {k : ℕ} (h : PickerWinsWithin b ℱ₁ k) :
    PickerWinsWithin b ℱ₂ k := by
  classical
  exact (pickerWinsWithin_def b ℱ₂ k).mpr
    (((pickerWinsWithin_def b ℱ₁ k).mp h).mono_family hSub)

/-- Family antitonicity for `Combinatorics.ChooserDelaysFrom`. -/
lemma ChooserDelaysFrom.anti_family [DecidableEq X] {b : ℕ} {ℱ₁ ℱ₂ : Set (Finset X)}
    (hSub : ℱ₁ ⊆ ℱ₂) {m : ℕ} {S D : Finset X} (h : ChooserDelaysFrom b ℱ₂ m S D) :
    ChooserDelaysFrom b ℱ₁ m S D := by
  induction h with
  | zero hb hSafe => exact ChooserDelaysFrom.zero hb fun hMem ↦ hSafe (hSub hMem)
  | step hb hSafe resp hMem _ ih =>
    exact ChooserDelaysFrom.step hb (fun hMem ↦ hSafe (hSub hMem)) resp hMem ih

/-- Family antitonicity for `Combinatorics.ChooserDelays`. -/
lemma ChooserDelays.anti_family {b : ℕ} {ℱ₁ ℱ₂ : Set (Finset X)}
    (hSub : ℱ₁ ⊆ ℱ₂) {m : ℕ} (h : ChooserDelays b ℱ₂ m) :
    ChooserDelays b ℱ₁ m := by
  classical
  exact (chooserDelays_def b ℱ₁ m).mpr
    (((chooserDelays_def b ℱ₂ m).mp h).anti_family hSub)

/-- **Bias and state monotonicity (bounded rounds)**: for an upper set $\mathcal{F}$ and
$1 \le b' \le b$, if Picker wins within `k` rounds at bias $b$ from `(S₁, D₁)`, then Picker also
wins within `k` rounds at bias $b'$ from any more favorable position `(S₂, D₂)` with `S₁ ⊆ S₂` and
`S₂ ∪ D₂ ⊆ S₁ ∪ D₁`. -/
theorem PickerWinsWithinFrom.anti_bias_state [DecidableEq X] {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {b b' : ℕ} (hb' : 1 ≤ b') (hLe : b' ≤ b) {k : ℕ}
    {S₁ D₁ : Finset X} (hWin : PickerWinsWithinFrom b ℱ k S₁ D₁) :
    ∀ {S₂ D₂ : Finset X}, S₁ ⊆ S₂ → S₂ ∪ D₂ ⊆ S₁ ∪ D₁ →
      PickerWinsWithinFrom b' ℱ k S₂ D₂ := by
  induction hWin with
  | @done k S₁ D₁ _ hMem =>
    intro S₂ D₂ hS _
    exact PickerWinsWithinFrom.done (by omega) (hℱ hS hMem)
  | @step k S₁ D₁ Q _ hQSub hQCard _ ih =>
    intro S₂ D₂ hS hUD
    have hQSub₂ : Q ⊆ Finset.univ \ (S₂ ∪ D₂) :=
      hQSub.trans (Finset.sdiff_subset_sdiff subset_rfl hUD)
    obtain ⟨Q', hQ'SubQ, hQ'Card⟩ := Finset.exists_subset_card_eq (s := Q) (hQCard ▸ hLe)
    refine PickerWinsWithinFrom.step (by omega) (hQ'SubQ.trans hQSub₂) hQ'Card fun q hq' ↦ ?_
    have hq : q ∈ Q := hQ'SubQ hq'
    refine ih q hq (Finset.insert_subset_insert q hS) ?_
    rw [union_step_eq hq, union_step_eq hq']
    exact Finset.union_subset_union hUD hQ'SubQ

/-- **State monotonicity (bounded rounds)**: for an upper set $\mathcal{F}$, winning within `k`
rounds from `(S₁, D₁)` transfers to any position `(S₂, D₂)` with `S₁ ⊆ S₂` and
`S₂ ∪ D₂ ⊆ S₁ ∪ D₁`. -/
theorem PickerWinsWithinFrom.mono_state [DecidableEq X] {b : ℕ} {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {k : ℕ} {S₁ D₁ : Finset X}
    (hWin : PickerWinsWithinFrom b ℱ k S₁ D₁) {S₂ D₂ : Finset X}
    (hS : S₁ ⊆ S₂) (hUD : S₂ ∪ D₂ ⊆ S₁ ∪ D₁) :
    PickerWinsWithinFrom b ℱ k S₂ D₂ :=
  hWin.anti_bias_state hℱ hWin.bias_pos le_rfl hS hUD

/-- **Bias monotonicity (bounded rounds)**: for an upper set $\mathcal{F}$ and $1 \le b' \le b$,
winning within `k` rounds at bias $b$ implies winning within `k` rounds at bias $b'$. -/
theorem PickerWinsWithin.anti_bias {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {b b' k : ℕ} (hb' : 1 ≤ b') (hLe : b' ≤ b) (hWin : PickerWinsWithin b ℱ k) :
    PickerWinsWithin b' ℱ k := by
  classical
  exact (pickerWinsWithin_def b' ℱ k).mpr
    (((pickerWinsWithin_def b ℱ k).mp hWin).anti_bias_state hℱ hb' hLe subset_rfl subset_rfl)

/-! ### Bounded-Round Determinacy and Equivalence with Infinite-Horizon Predicates -/

/-- **Bounded-round determinacy (arbitrary position)**: for any positive bias $b > 0$ and round
bound `m`, Chooser delays for `m` rounds from `(S, D)` if and only if Picker cannot win within
`m` rounds from `(S, D)`. -/
theorem chooserDelaysFrom_iff_not_pickerWinsWithinFrom [DecidableEq X] {b : ℕ} (hb : 0 < b)
    (ℱ : Set (Finset X)) (m : ℕ) (S D : Finset X) :
    ChooserDelaysFrom b ℱ m S D ↔ ¬ PickerWinsWithinFrom b ℱ m S D := by
  induction m generalizing S D with
  | zero =>
    rw [chooserDelaysFrom_zero_iff, pickerWinsWithinFrom_zero_iff]
    simp [hb]
  | succ m ih =>
    rw [chooserDelaysFrom_succ_iff, pickerWinsWithinFrom_succ_iff]
    simp only [hb, true_and]
    push Not
    refine and_congr_right fun _ ↦
      forall_congr' fun Q ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
        exists_congr fun q ↦ and_congr_right fun _ ↦ ih _ _

/-- **Bounded-round determinacy (initial board)**: for any positive bias $b > 0$ and round bound
`m`, Chooser delays for `m` rounds if and only if Picker cannot win within `m` rounds. -/
theorem chooserDelays_iff_not_pickerWinsWithin {b : ℕ} (hb : 0 < b)
    (ℱ : Set (Finset X)) (m : ℕ) :
    ChooserDelays b ℱ m ↔ ¬ PickerWinsWithin b ℱ m := by
  classical
  rw [chooserDelays_def, pickerWinsWithin_def]
  exact chooserDelaysFrom_iff_not_pickerWinsWithinFrom hb ℱ m ∅ ∅

/-- Dual form of bounded-round determinacy: for any positive bias $b > 0$ and round bound `m`,
Picker wins within `m` rounds if and only if Chooser cannot delay for `m` rounds. -/
theorem pickerWinsWithin_iff_not_chooserDelays {b : ℕ} (hb : 0 < b)
    (ℱ : Set (Finset X)) (m : ℕ) :
    PickerWinsWithin b ℱ m ↔ ¬ ChooserDelays b ℱ m := by
  rw [chooserDelays_iff_not_pickerWinsWithin hb, not_not]

/-- **Bias monotonicity for Chooser delay**: for an upper set $\mathcal{F}$ and $1 \le b \le b'$,
if Chooser delays for `m` rounds at bias $b$, then Chooser also delays for `m` rounds at bias
$b'$. -/
theorem ChooserDelays.mono_bias {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {b b' m : ℕ} (hb : 1 ≤ b) (hLe : b ≤ b') (hDelay : ChooserDelays b ℱ m) :
    ChooserDelays b' ℱ m := by
  rw [chooserDelays_iff_not_pickerWinsWithin (by omega)] at hDelay ⊢
  exact fun hP ↦ hDelay (hP.anti_bias hℱ hb hLe)

/-- Every bounded-round winning strategy for Picker on an upper set $\mathcal{F}$ induces an
unbounded winning strategy (`PickerWinsFrom`). Note that `IsUpperSet ℱ` is required because `done`
stops early as soon as `S ∈ ℱ`, whereas `PickerWinsFrom` may be forced to continue claiming
remaining elements until fewer than `b` remain. -/
theorem PickerWinsWithinFrom.to_pickerWinsFrom [DecidableEq X] {b : ℕ} {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {k : ℕ} {S D : Finset X} (h : PickerWinsWithinFrom b ℱ k S D) :
    PickerWinsFrom b ℱ S D := by
  induction h with
  | done hb hWin => exact PickerWinsFrom.of_mem hb hℱ hWin
  | step hb hSub hCard _ ih => exact PickerWinsFrom.step hb hSub hCard ih

/-- Every bounded-round winning strategy on an upper set $\mathcal{F}$ from the empty board yields
`PickerWins`. -/
theorem PickerWinsWithin.to_pickerWins {b : ℕ} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {k : ℕ} (h : PickerWinsWithin b ℱ k) : PickerWins b ℱ := by
  classical
  exact (pickerWins_def b ℱ).mpr (((pickerWinsWithin_def b ℱ k).mp h).to_pickerWinsFrom hℱ)

/-- Every winning strategy `PickerWinsFrom b ℱ S D` finishes within at most
`|(univ \ (S ∪ D))| / b` rounds, with no `IsUpperSet` assumption needed. -/
theorem PickerWinsFrom.pickerWinsWithinFrom_div [DecidableEq X] {b : ℕ} {ℱ : Set (Finset X)}
    {S D : Finset X} (h : PickerWinsFrom b ℱ S D) :
    PickerWinsWithinFrom b ℱ ((Finset.univ \ (S ∪ D)).card / b) S D := by
  induction h with
  | @terminal S D hEnd hWin =>
    have hb : 0 < b := by omega
    exact PickerWinsWithinFrom.done hb hWin
  | @step S D Q hb hSub hCard _ ih =>
    have hLe : b ≤ (Finset.univ \ (S ∪ D)).card := hCard ▸ Finset.card_le_card hSub
    have hDiv : (Finset.univ \ (S ∪ D)).card / b =
        ((Finset.univ \ (S ∪ D)).card - b) / b + 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel hLe]
      exact Nat.add_div_right _ hb
    rw [hDiv]
    refine PickerWinsWithinFrom.step hb hSub hCard fun q hq ↦ ?_
    have hCardEq : (Finset.univ \ (insert q S ∪ (D ∪ Q.erase q))).card =
        (Finset.univ \ (S ∪ D)).card - b := by
      have hStep := card_sdiff_step hSub hq
      rw [hCard] at hStep
      omega
    have hIh := ih q hq
    rwa [hCardEq] at hIh

/-- Every winning strategy `PickerWins b ℱ` finishes within at most `Fintype.card X / b` rounds,
with no `IsUpperSet` assumption needed. -/
theorem PickerWins.pickerWinsWithin_card_div {b : ℕ} {ℱ : Set (Finset X)}
    (h : PickerWins b ℱ) : PickerWinsWithin b ℱ (Fintype.card X / b) := by
  classical
  have hFrom := ((pickerWins_def b ℱ).mp h).pickerWinsWithinFrom_div
  have hCard : (Finset.univ \ ((∅ : Finset X) ∪ ∅)).card = Fintype.card X := by simp
  rw [hCard] at hFrom
  exact (pickerWinsWithin_def b ℱ (Fintype.card X / b)).mpr hFrom

/-- On an upper set $\mathcal{F}$, Picker has a bounded-round winning strategy from `(S, D)` for
some `k : ℕ` if and only if Picker wins from `(S, D)`. -/
theorem exists_pickerWinsWithinFrom_iff [DecidableEq X] {b : ℕ} {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) (S D : Finset X) :
    (∃ k : ℕ, PickerWinsWithinFrom b ℱ k S D) ↔ PickerWinsFrom b ℱ S D :=
  ⟨fun ⟨_, h⟩ ↦ h.to_pickerWinsFrom hℱ, fun h ↦ ⟨_, h.pickerWinsWithinFrom_div⟩⟩

/-- On an upper set $\mathcal{F}$, Picker has a bounded-round winning strategy from the empty board
for some `k : ℕ` if and only if `PickerWins b ℱ`. -/
theorem exists_pickerWinsWithin_iff {b : ℕ} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) :
    (∃ k : ℕ, PickerWinsWithin b ℱ k) ↔ PickerWins b ℱ :=
  ⟨fun ⟨_, h⟩ ↦ h.to_pickerWins hℱ, fun h ↦ ⟨_, h.pickerWinsWithin_card_div⟩⟩

/-- On an upper set $\mathcal{F}$, Picker wins at bias `b` if and only if Picker wins within
`Fintype.card X / b` rounds. -/
theorem pickerWins_iff_pickerWinsWithin_card_div {b : ℕ} {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) : PickerWins b ℱ ↔ PickerWinsWithin b ℱ (Fintype.card X / b) :=
  ⟨PickerWins.pickerWinsWithin_card_div, PickerWinsWithin.to_pickerWins hℱ⟩

/-! ### Optimal Game Duration (`pickerMinRounds`, `waiterClientMinRounds`) -/

/-- Minimum number of rounds required for Picker to force a set in $\mathcal{F}$ from position
`(S, D)` at bias `b` (`sInf {k | PickerWinsWithinFrom b ℱ k S D}`). Note that by Mathlib's
totalized `sInf ∅ = 0` on `ℕ`, this defaults to `0` when Picker cannot win within any number of
rounds; lower bounds therefore require an explicit existence or winning guard. -/
def pickerMinRoundsFrom [DecidableEq X] (b : ℕ) (ℱ : Set (Finset X)) (S D : Finset X) : ℕ :=
  sInf {k : ℕ | PickerWinsWithinFrom b ℱ k S D}

/-- Definitional unfolding of `Combinatorics.pickerMinRoundsFrom`. -/
lemma pickerMinRoundsFrom_def [DecidableEq X] (b : ℕ) (ℱ : Set (Finset X)) (S D : Finset X) :
    pickerMinRoundsFrom b ℱ S D = sInf {k : ℕ | PickerWinsWithinFrom b ℱ k S D} := rfl

/-- Minimum number of rounds required for Picker to force a set in $\mathcal{F}$ from the empty
board at bias `b` (`sInf {k | PickerWinsWithin b ℱ k}`). Returns the totalized default `0` when
Picker has no bounded-round winning strategy. -/
def pickerMinRounds (b : ℕ) (ℱ : Set (Finset X)) : ℕ :=
  sInf {k : ℕ | PickerWinsWithin b ℱ k}

/-- Definitional unfolding of `Combinatorics.pickerMinRounds`. -/
lemma pickerMinRounds_def (b : ℕ) (ℱ : Set (Finset X)) :
    pickerMinRounds b ℱ = sInf {k : ℕ | PickerWinsWithin b ℱ k} := rfl

/-- Relates `Combinatorics.pickerMinRounds` to `Combinatorics.pickerMinRoundsFrom` at `(∅, ∅)`. -/
lemma pickerMinRounds_eq_pickerMinRoundsFrom [DecidableEq X] (b : ℕ) (ℱ : Set (Finset X)) :
    pickerMinRounds b ℱ = pickerMinRoundsFrom b ℱ ∅ ∅ := by
  simp only [pickerMinRounds_def, pickerMinRoundsFrom_def, pickerWinsWithin_def]

/-- Minimum number of rounds for Waiter to force a set in $\mathcal{F}$ under Waiter–Client bias
`b` (where Waiter offers `b + 1` elements per round and Client takes one). -/
def waiterClientMinRounds (b : ℕ) (ℱ : Set (Finset X)) : ℕ :=
  pickerMinRounds (b + 1) ℱ

/-- Definitional unfolding of `Combinatorics.waiterClientMinRounds`. -/
lemma waiterClientMinRounds_def (b : ℕ) (ℱ : Set (Finset X)) :
    waiterClientMinRounds b ℱ = pickerMinRounds (b + 1) ℱ := rfl

/-- Normalizes `Combinatorics.waiterClientMinRounds` to `Combinatorics.pickerMinRounds (b + 1)`. -/
@[simp] lemma waiterClientMinRounds_eq_pickerMinRounds (b : ℕ) (ℱ : Set (Finset X)) :
    waiterClientMinRounds b ℱ = pickerMinRounds (b + 1) ℱ := rfl

/-- At bias `0`, the optimal round count from `(S, D)` defaults to `0` (`sInf ∅ = 0`). -/
@[simp] lemma pickerMinRoundsFrom_zero_bias [DecidableEq X] (ℱ : Set (Finset X))
    (S D : Finset X) : pickerMinRoundsFrom 0 ℱ S D = 0 := by
  simp [pickerMinRoundsFrom_def]

/-- At bias `0`, the optimal round count from `(∅, ∅)` defaults to `0` (`sInf ∅ = 0`). -/
@[simp] lemma pickerMinRounds_zero_bias (ℱ : Set (Finset X)) :
    pickerMinRounds 0 ℱ = 0 := by
  simp [pickerMinRounds_def]

/-- Any bounded-round winning witness from `(S, D)` upper-bounds `pickerMinRoundsFrom`. -/
lemma pickerMinRoundsFrom_le_of_pickerWinsWithinFrom [DecidableEq X] {b k : ℕ}
    {ℱ : Set (Finset X)} {S D : Finset X} (h : PickerWinsWithinFrom b ℱ k S D) :
    pickerMinRoundsFrom b ℱ S D ≤ k :=
  Nat.sInf_le h

/-- Any bounded-round winning witness from `(∅, ∅)` upper-bounds `pickerMinRounds`. -/
lemma pickerMinRounds_le_of_pickerWinsWithin {b k : ℕ} {ℱ : Set (Finset X)}
    (h : PickerWinsWithin b ℱ k) : pickerMinRounds b ℱ ≤ k :=
  Nat.sInf_le h

/-- Whenever Picker can win within some number of rounds from `(S, D)`, the minimum round count
`pickerMinRoundsFrom b ℱ S D` is itself an achievable round bound. -/
lemma pickerWinsWithinFrom_pickerMinRoundsFrom [DecidableEq X] {b : ℕ} {ℱ : Set (Finset X)}
    {S D : Finset X} (hEx : ∃ k : ℕ, PickerWinsWithinFrom b ℱ k S D) :
    PickerWinsWithinFrom b ℱ (pickerMinRoundsFrom b ℱ S D) S D :=
  Nat.sInf_mem (show ({k : ℕ | PickerWinsWithinFrom b ℱ k S D}).Nonempty from hEx)

/-- Whenever `PickerWinsFrom b ℱ S D` holds, Picker wins within `pickerMinRoundsFrom b ℱ S D`
rounds. -/
lemma PickerWinsFrom.pickerWinsWithinFrom_pickerMinRoundsFrom [DecidableEq X] {b : ℕ}
    {ℱ : Set (Finset X)} {S D : Finset X} (hWin : PickerWinsFrom b ℱ S D) :
    PickerWinsWithinFrom b ℱ (pickerMinRoundsFrom b ℱ S D) S D :=
  Combinatorics.pickerWinsWithinFrom_pickerMinRoundsFrom ⟨_, hWin.pickerWinsWithinFrom_div⟩

/-- Whenever Picker can win within some number of rounds from `(∅, ∅)`, the minimum round count
`pickerMinRounds b ℱ` is itself achievable. -/
lemma pickerWinsWithin_pickerMinRounds {b : ℕ} {ℱ : Set (Finset X)}
    (hEx : ∃ k : ℕ, PickerWinsWithin b ℱ k) :
    PickerWinsWithin b ℱ (pickerMinRounds b ℱ) :=
  Nat.sInf_mem (show ({k : ℕ | PickerWinsWithin b ℱ k}).Nonempty from hEx)

/-- Whenever `PickerWins b ℱ` holds, Picker wins within `pickerMinRounds b ℱ` rounds. -/
lemma PickerWins.pickerWinsWithin_pickerMinRounds {b : ℕ} {ℱ : Set (Finset X)}
    (hWin : PickerWins b ℱ) : PickerWinsWithin b ℱ (pickerMinRounds b ℱ) :=
  Combinatorics.pickerWinsWithin_pickerMinRounds ⟨_, hWin.pickerWinsWithin_card_div⟩

/-- Guarded by existence of a bounded-round win, any round budget `m ≥ pickerMinRounds b ℱ` is
winning for Picker. -/
lemma pickerWinsWithin_of_pickerMinRounds_le {b m : ℕ} {ℱ : Set (Finset X)}
    (hEx : ∃ k : ℕ, PickerWinsWithin b ℱ k) (hLe : pickerMinRounds b ℱ ≤ m) :
    PickerWinsWithin b ℱ m :=
  (pickerWinsWithin_pickerMinRounds hEx).mono_rounds hLe

/-- Guarded by `PickerWins b ℱ`, any round budget `m ≥ pickerMinRounds b ℱ` is winning for
Picker. -/
lemma PickerWins.pickerWinsWithin_of_pickerMinRounds_le {b m : ℕ} {ℱ : Set (Finset X)}
    (hWin : PickerWins b ℱ) (hLe : pickerMinRounds b ℱ ≤ m) :
    PickerWinsWithin b ℱ m :=
  hWin.pickerWinsWithin_pickerMinRounds.mono_rounds hLe

/-- Whenever Picker wins at bias `b`, the minimum duration is at most `Fintype.card X / b`. -/
theorem pickerMinRounds_le_div_card {b : ℕ} {ℱ : Set (Finset X)} (hWin : PickerWins b ℱ) :
    pickerMinRounds b ℱ ≤ Fintype.card X / b :=
  pickerMinRounds_le_of_pickerWinsWithin hWin.pickerWinsWithin_card_div

/-- **Duration lower bound from Chooser delay**: if Picker can win within some number of rounds and
Chooser delays for `m` rounds at bias `b`, then `m + 1 ≤ pickerMinRounds b ℱ`. The existence
guard rules out the vacuous `sInf ∅ = 0` default. -/
theorem le_pickerMinRounds_of_chooserDelays {b m : ℕ} {ℱ : Set (Finset X)}
    (hEx : ∃ k : ℕ, PickerWinsWithin b ℱ k) (hDelay : ChooserDelays b ℱ m) :
    m + 1 ≤ pickerMinRounds b ℱ := by
  by_contra hLt
  push Not at hLt
  have hLe : pickerMinRounds b ℱ ≤ m := Nat.le_of_lt_succ hLt
  have hWin := pickerWinsWithin_of_pickerMinRounds_le hEx hLe
  exact (chooserDelays_iff_not_pickerWinsWithin hDelay.bias_pos ℱ m).mp hDelay hWin

/-- **Duration lower bound from Chooser delay (from `PickerWins`)**: if Picker wins at bias `b`
and Chooser delays for `m` rounds, then `m + 1 ≤ pickerMinRounds b ℱ`. -/
theorem PickerWins.le_pickerMinRounds_of_chooserDelays {b m : ℕ} {ℱ : Set (Finset X)}
    (hWin : PickerWins b ℱ) (hDelay : ChooserDelays b ℱ m) :
    m + 1 ≤ pickerMinRounds b ℱ :=
  Combinatorics.le_pickerMinRounds_of_chooserDelays ⟨_, hWin.pickerWinsWithin_card_div⟩ hDelay

/-- Strictly below `pickerMinRounds b ℱ`, Chooser can delay for `m` rounds. Notice `m <
pickerMinRounds b ℱ` automatically excludes `b = 0` (since `pickerMinRounds 0 ℱ = 0`). -/
theorem chooserDelays_of_lt_pickerMinRounds {b m : ℕ} {ℱ : Set (Finset X)}
    (hLt : m < pickerMinRounds b ℱ) : ChooserDelays b ℱ m := by
  have hb : 0 < b := by
    by_contra hb0
    have hbEq : b = 0 := by omega
    subst hbEq
    rw [pickerMinRounds_zero_bias] at hLt
    omega
  refine (chooserDelays_iff_not_pickerWinsWithin hb ℱ m).mpr fun hWin ↦ ?_
  have hLe := pickerMinRounds_le_of_pickerWinsWithin hWin
  omega

/-- **Bias monotonicity of optimal duration**: for an upper set $\mathcal{F}$ and $1 \le b' \le b$,
if Picker wins at bias $b$, then smaller offers require no more rounds than larger offers:
`pickerMinRounds b' ℱ ≤ pickerMinRounds b ℱ`. The guard `PickerWins b ℱ` rules out the totalized
default `pickerMinRounds b ℱ = 0` when Picker loses at bias $b$. -/
theorem pickerMinRounds_mono_bias {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {b b' : ℕ} (hb' : 1 ≤ b') (hLe : b' ≤ b) (hWin : PickerWins b ℱ) :
    pickerMinRounds b' ℱ ≤ pickerMinRounds b ℱ :=
  pickerMinRounds_le_of_pickerWinsWithin
    (hWin.pickerWinsWithin_pickerMinRounds.anti_bias hℱ hb' hLe)

/-- **Family antitonicity of optimal duration** (guarded by bounded win existence): enlarging the
winning family can only decrease the minimum number of rounds required for Picker to win. -/
theorem pickerMinRounds_anti_family {b : ℕ} {ℱ₁ ℱ₂ : Set (Finset X)} (hSub : ℱ₁ ⊆ ℱ₂)
    (hEx : ∃ k : ℕ, PickerWinsWithin b ℱ₁ k) :
    pickerMinRounds b ℱ₂ ≤ pickerMinRounds b ℱ₁ :=
  pickerMinRounds_le_of_pickerWinsWithin ((pickerWinsWithin_pickerMinRounds hEx).mono_family hSub)

/-- **Family antitonicity of optimal duration** (guarded by `PickerWins`). -/
theorem PickerWins.pickerMinRounds_anti_family {b : ℕ} {ℱ₁ ℱ₂ : Set (Finset X)}
    (hSub : ℱ₁ ⊆ ℱ₂) (hWin : PickerWins b ℱ₁) :
    pickerMinRounds b ℱ₂ ≤ pickerMinRounds b ℱ₁ :=
  Combinatorics.pickerMinRounds_anti_family hSub ⟨_, hWin.pickerWinsWithin_card_div⟩

omit [Fintype X] in
private lemma map_symm_map {Y : Type*} (e : X ≃ Y) (A : Finset X) :
    (A.map e.toEmbedding).map e.symm.toEmbedding = A := by
  ext x
  simp

private lemma sdiff_map_eq {Y : Type*} [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (S D : Finset X) :
    Finset.univ \ (S.map e.toEmbedding ∪ D.map e.toEmbedding) =
      (Finset.univ \ (S ∪ D)).map e.toEmbedding := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_map,
    Equiv.coe_toEmbedding, true_and]
  constructor
  · intro hNot
    refine ⟨e.symm y, fun hSD ↦ hNot ?_, e.apply_symm_apply y⟩
    rcases hSD with hS | hD
    · exact Or.inl ⟨e.symm y, hS, e.apply_symm_apply y⟩
    · exact Or.inr ⟨e.symm y, hD, e.apply_symm_apply y⟩
  · rintro ⟨x, hxNot, rfl⟩ hU
    rcases hU with ⟨x', hx', hEq⟩ | ⟨x', hx', hEq⟩
    · exact hxNot (Or.inl (e.injective hEq ▸ hx'))
    · exact hxNot (Or.inr (e.injective hEq ▸ hx'))

omit [Fintype X] in
private lemma disc_map_eq {Y : Type*} [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (D Q : Finset X) (q : X) :
    D.map e.toEmbedding ∪ (Q.map e.toEmbedding).erase (e.toEmbedding q) =
      (D ∪ Q.erase q).map e.toEmbedding := by
  ext z
  simp only [Finset.mem_union, Finset.mem_map, Finset.mem_erase, Equiv.coe_toEmbedding]
  constructor
  · rintro (⟨x, hxD, rfl⟩ | ⟨hNe, x, hxQ, rfl⟩)
    · exact ⟨x, Or.inl hxD, rfl⟩
    · exact ⟨x, Or.inr ⟨fun hEq ↦ hNe (congrArg e hEq), hxQ⟩, rfl⟩
  · rintro ⟨x, hxD | ⟨hNe, hxQ⟩, rfl⟩
    · exact Or.inl ⟨x, hxD, rfl⟩
    · exact Or.inr ⟨fun hEq ↦ hNe (e.injective hEq), x, hxQ, rfl⟩

private lemma pickerWinsWithinFrom_mapFamily_aux {Y : Type*} [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) {b k : ℕ} {ℱ : Set (Finset X)}
    {S D : Finset X} (h : PickerWinsWithinFrom b ℱ k S D) :
    PickerWinsWithinFrom b (BooleanFunction.mapFamily e ℱ) k
      (S.map e.toEmbedding) (D.map e.toEmbedding) := by
  induction h with
  | @done k S D hb hWin =>
    have hWin' : S.map e.toEmbedding ∈ BooleanFunction.mapFamily e ℱ := by
      rwa [BooleanFunction.mem_mapFamily_iff, map_symm_map]
    exact PickerWinsWithinFrom.done hb hWin'
  | @step k S D Q hb hSub hCard _ ih =>
    have hSub' : Q.map e.toEmbedding ⊆
        Finset.univ \ (S.map e.toEmbedding ∪ D.map e.toEmbedding) := by
      rw [sdiff_map_eq e S D]
      exact Finset.map_subset_map.mpr hSub
    refine PickerWinsWithinFrom.step hb hSub' (by rw [Finset.card_map, hCard]) fun y hy ↦ ?_
    obtain ⟨q, hqQ, rfl⟩ := Finset.mem_map.mp hy
    have hIns :
        insert (e.toEmbedding q) (S.map e.toEmbedding) = (insert q S).map e.toEmbedding := by
      ext z
      simp
    rw [hIns, disc_map_eq]
    exact ih q hqQ

/-- Bounded-round winning for Picker is invariant under bijections of the ground type. -/
theorem pickerWinsWithin_mapFamily_iff {Y : Type*} [Fintype Y] (e : X ≃ Y)
    (b : ℕ) (ℱ : Set (Finset X)) (k : ℕ) :
    PickerWinsWithin b (BooleanFunction.mapFamily e ℱ) k ↔ PickerWinsWithin b ℱ k := by
  classical
  constructor
  · intro h
    have h' := pickerWinsWithinFrom_mapFamily_aux e.symm ((pickerWinsWithin_def b _ k).mp h)
    rw [BooleanFunction.mapFamily_symm_mapFamily, Finset.map_empty] at h'
    exact (pickerWinsWithin_def b ℱ k).mpr h'
  · intro h
    have h' := pickerWinsWithinFrom_mapFamily_aux e ((pickerWinsWithin_def b ℱ k).mp h)
    rw [Finset.map_empty] at h'
    exact (pickerWinsWithin_def b _ k).mpr h'

/-- The optimal round duration `pickerMinRounds` is invariant under bijections of the ground
type. -/
theorem pickerMinRounds_mapFamily {Y : Type*} [Fintype Y] (e : X ≃ Y) (b : ℕ)
    (ℱ : Set (Finset X)) :
    pickerMinRounds b (BooleanFunction.mapFamily e ℱ) = pickerMinRounds b ℱ := by
  simp only [pickerMinRounds_def, pickerWinsWithin_mapFamily_iff]

/-- The Waiter–Client optimal round duration `waiterClientMinRounds` is invariant under bijections
of the ground type. -/
theorem waiterClientMinRounds_mapFamily {Y : Type*} [Fintype Y] (e : X ≃ Y) (b : ℕ)
    (ℱ : Set (Finset X)) :
    waiterClientMinRounds b (BooleanFunction.mapFamily e ℱ) = waiterClientMinRounds b ℱ := by
  simp only [waiterClientMinRounds_eq_pickerMinRounds, pickerMinRounds_mapFamily]

/-! ### Strategy Combinators and Stateful Delay Invariants -/

/-- Picker can force a postcondition `P S' D'` on the state `(S', D')` within at most `k` rounds
starting from `(S, D)` at bias `b > 0`. -/
inductive PickerForcesWithin [DecidableEq X] (b : ℕ) (P : Finset X → Finset X → Prop) :
    ℕ → Finset X → Finset X → Prop where
  | done {k : ℕ} {S D : Finset X} (hb : 0 < b) (hP : P S D) :
      PickerForcesWithin b P k S D
  | step {k : ℕ} {S D Q : Finset X} (hb : 0 < b)
      (hSub : Q ⊆ Finset.univ \ (S ∪ D)) (hCard : Q.card = b)
      (hNext : ∀ q ∈ Q, PickerForcesWithin b P k (insert q S) (D ∪ Q.erase q)) :
      PickerForcesWithin b P (k + 1) S D

/-- Round monotonicity for `Combinatorics.PickerForcesWithin`. -/
lemma PickerForcesWithin.mono_rounds [DecidableEq X] {b : ℕ}
    {P : Finset X → Finset X → Prop} {k₁ k₂ : ℕ} (hLe : k₁ ≤ k₂) {S D : Finset X}
    (h : PickerForcesWithin b P k₁ S D) : PickerForcesWithin b P k₂ S D := by
  induction h generalizing k₂ with
  | done hb hP => exact PickerForcesWithin.done hb hP
  | step hb hSub hCard _ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂' => exact PickerForcesWithin.step hb hSub hCard fun q hq ↦ ih q hq (by omega)

/-- Postcondition monotonicity for `Combinatorics.PickerForcesWithin`. -/
lemma PickerForcesWithin.mono_post [DecidableEq X] {b : ℕ}
    {P R : Finset X → Finset X → Prop} (hPR : ∀ S' D', P S' D' → R S' D')
    {k : ℕ} {S D : Finset X} (h : PickerForcesWithin b P k S D) :
    PickerForcesWithin b R k S D := by
  induction h with
  | done hb hP => exact PickerForcesWithin.done hb (hPR _ _ hP)
  | step hb hSub hCard _ ih => exact PickerForcesWithin.step hb hSub hCard ih

/-- **Sequential composition (`bind`)** of bounded-round forcing strategies: forcing `P` within
`k₁` rounds and subsequently forcing `R` within `k₂` rounds from every `P`-state forces `R`
within `k₁ + k₂` rounds. -/
lemma PickerForcesWithin.bind [DecidableEq X] {b : ℕ}
    {P R : Finset X → Finset X → Prop} {k₁ k₂ : ℕ} {S D : Finset X}
    (h₁ : PickerForcesWithin b P k₁ S D)
    (h₂ : ∀ S' D', P S' D' → PickerForcesWithin b R k₂ S' D') :
    PickerForcesWithin b R (k₁ + k₂) S D := by
  induction h₁ with
  | done _ hP => exact (h₂ _ _ hP).mono_rounds (Nat.le_add_left k₂ _)
  | @step k₁ S D Q hb hSub hCard _ ih =>
    rw [Nat.succ_add]
    exact PickerForcesWithin.step hb hSub hCard ih

omit [Fintype X] in
private lemma union_pair_erase_left [DecidableEq X] (D : Finset X) {a c : X} (hac : a ≠ c) :
    D ∪ ({a, c} : Finset X).erase a = insert c D := by
  ext z
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (hzD | ⟨hza, rfl | rfl⟩)
    · exact Or.inr hzD
    · exact absurd rfl hza
    · exact Or.inl rfl
  · rintro (rfl | hzD)
    · exact Or.inr ⟨hac.symm, Or.inr rfl⟩
    · exact Or.inl hzD

/-- **One-round pairing combinator (`b = 2`)**: if `x ≠ y` are both unclaimed at `(S, D)`, Picker
offers `{x, y}` in one round and achieves `P` whether Chooser claims `x` (discarding `y`) or
claims `y` (discarding `x`). -/
lemma PickerForcesWithin.pair [DecidableEq X] {P : Finset X → Finset X → Prop}
    {S D : Finset X} {x y : X} (hx : x ∈ Finset.univ \ (S ∪ D))
    (hy : y ∈ Finset.univ \ (S ∪ D)) (hxy : x ≠ y)
    (hxWin : P (insert x S) (insert y D)) (hyWin : P (insert y S) (insert x D)) :
    PickerForcesWithin 2 P 1 S D := by
  have hSub : ({x, y} : Finset X) ⊆ Finset.univ \ (S ∪ D) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hx
    · rw [Finset.mem_singleton.mp hz']
      exact hy
  refine PickerForcesWithin.step (by omega) hSub (Finset.card_pair hxy) fun q hq ↦ ?_
  rcases Finset.mem_insert.mp hq with rfl | hqy
  · rw [union_pair_erase_left D hxy]
    exact PickerForcesWithin.done (by omega) hxWin
  · have hEq : q = y := Finset.mem_singleton.mp hqy
    subst hEq
    rw [Finset.pair_comm x q, union_pair_erase_left D hxy.symm]
    exact PickerForcesWithin.done (by omega) hyWin

/-- Translates `Combinatorics.PickerForcesWithin` into `Combinatorics.PickerWinsWithinFrom` when
every postcondition state lies in $\mathcal{F}$. -/
lemma PickerForcesWithin.to_pickerWinsWithinFrom [DecidableEq X] {b : ℕ}
    {P : Finset X → Finset X → Prop} {ℱ : Set (Finset X)}
    (hWin : ∀ S' D', P S' D' → S' ∈ ℱ) {k : ℕ} {S D : Finset X}
    (h : PickerForcesWithin b P k S D) : PickerWinsWithinFrom b ℱ k S D := by
  induction h with
  | done hb hP => exact PickerWinsWithinFrom.done hb (hWin _ _ hP)
  | step hb hSub hCard _ ih => exact PickerWinsWithinFrom.step hb hSub hCard ih

/-- A forcing strategy from `(∅, ∅)` whose postcondition implies `S ∈ ℱ` yields the upper bound
`pickerMinRounds b ℱ ≤ k`. -/
lemma pickerMinRounds_le_of_pickerForcesWithin [DecidableEq X] {b k : ℕ}
    {P : Finset X → Finset X → Prop} {ℱ : Set (Finset X)}
    (hWin : ∀ S D, P S D → S ∈ ℱ) (h : PickerForcesWithin b P k ∅ ∅) :
    pickerMinRounds b ℱ ≤ k :=
  pickerMinRounds_le_of_pickerWinsWithin
    ((pickerWinsWithin_def b ℱ k).mpr (h.to_pickerWinsWithinFrom hWin))

private lemma pickerForcesWithin_of_potential_aux [DecidableEq X] {b stepRounds : ℕ}
    (hb : 0 < b) {Inv P : Finset X → Finset X → Prop} (φ : Finset X → Finset X → ℕ)
    (hDone : ∀ S D, Inv S D → φ S D = 0 → P S D)
    (hStep : ∀ S D, Inv S D → ¬ P S D →
      PickerForcesWithin b (fun S' D' ↦ P S' D' ∨ (Inv S' D' ∧ φ S' D' < φ S D))
        stepRounds S D) :
    ∀ n : ℕ, ∀ S D : Finset X, Inv S D → φ S D ≤ n →
      PickerForcesWithin b P (n * stepRounds) S D := by
  intro n
  induction n with
  | zero =>
    intro S D hInv hLe
    exact PickerForcesWithin.done hb (hDone S D hInv (Nat.le_zero.mp hLe))
  | succ n ih =>
    intro S D hInv hLe
    by_cases hP : P S D
    · exact PickerForcesWithin.done hb hP
    · have hMacro := hStep S D hInv hP
      have hTail : ∀ S' D',
          (P S' D' ∨ (Inv S' D' ∧ φ S' D' < φ S D)) →
            PickerForcesWithin b P (n * stepRounds) S' D' := by
        rintro S' D' (hP' | ⟨hInv', hDec⟩)
        · exact PickerForcesWithin.done hb hP'
        · exact ih S' D' hInv' (by omega)
      have hBound := hMacro.bind hTail
      rwa [show stepRounds + n * stepRounds = (n + 1) * stepRounds by
        rw [Nat.succ_mul, Nat.add_comm]] at hBound

/-- **Potential-function strategy combinator**: if invariant `Inv` holds at `(S, D)`, vanishing
potential `φ S D = 0` ensures `P S D`, and whenever `Inv` holds and `¬ P` Picker can in
`stepRounds` rounds either achieve `P` or preserve `Inv` while strictly decreasing `φ` by at least
`1`, then Picker forces `P` from `(S, D)` within `φ S D * stepRounds` rounds. -/
theorem pickerForcesWithin_of_potential [DecidableEq X] {b stepRounds : ℕ} (hb : 0 < b)
    {Inv P : Finset X → Finset X → Prop} (φ : Finset X → Finset X → ℕ)
    (hDone : ∀ S D, Inv S D → φ S D = 0 → P S D)
    (hStep : ∀ S D, Inv S D → ¬ P S D →
      PickerForcesWithin b (fun S' D' ↦ P S' D' ∨ (Inv S' D' ∧ φ S' D' < φ S D))
        stepRounds S D)
    {S D : Finset X} (hInv : Inv S D) :
    PickerForcesWithin b P (φ S D * stepRounds) S D :=
  pickerForcesWithin_of_potential_aux hb φ hDone hStep (φ S D) S D hInv le_rfl

/-- **Stateful delay invariant (position form)**: if an auxiliary-state invariant
`Inv : σ → ℕ → Finset X → Finset X → Prop` ensures `N ≤ r` whenever `S ∈ ℱ` and allows Chooser to
preserve `Inv` across one round (`r ↦ r + 1`) against any valid $b$-element offer `Q` when
`S ∉ ℱ`, then every bounded-round win `PickerWinsWithinFrom b ℱ k S D` from a disjoint state
`(st, r, S, D)` satisfying `Inv` obeys `N ≤ r + k`. -/
theorem pickerWinsWithinFrom_lower_of_stateful_invariant [DecidableEq X] {σ : Type*}
    {b N : ℕ} {ℱ : Set (Finset X)} (Inv : σ → ℕ → Finset X → Finset X → Prop)
    (hGoal : ∀ st r S D, Inv st r S D → Disjoint S D → S ∈ ℱ → N ≤ r)
    (hStep : ∀ st r S D, Inv st r S D → Disjoint S D → S ∉ ℱ →
      ∀ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) → Q.card = b →
        ∃ q ∈ Q, ∃ st', Inv st' (r + 1) (insert q S) (D ∪ Q.erase q))
    {st : σ} {r k : ℕ} {S D : Finset X} (hInv : Inv st r S D) (hDisj : Disjoint S D)
    (hWin : PickerWinsWithinFrom b ℱ k S D) :
    N ≤ r + k := by
  induction hWin generalizing st r with
  | done _ hS => exact (hGoal st r _ _ hInv hDisj hS).trans (Nat.le_add_right r _)
  | @step k S D Q _ hSub hCard _ ih =>
    by_cases hS : S ∈ ℱ
    · exact (hGoal st r S D hInv hDisj hS).trans (Nat.le_add_right r _)
    · obtain ⟨q, hq, st', hInv'⟩ := hStep st r S D hInv hDisj hS Q hSub hCard
      have hSubBound := ih q hq hInv' (disjoint_step hDisj hSub hq)
      omega

/-- **Stateful delay invariant (initial-board round bound)**: starting from `Inv st₀ 0 ∅ ∅`, any
bounded-round win `PickerWinsWithin b ℱ k` requires `N ≤ k` rounds. -/
theorem pickerWinsWithin_lower_of_stateful_invariant [DecidableEq X] {σ : Type*}
    {b N : ℕ} {ℱ : Set (Finset X)} (Inv : σ → ℕ → Finset X → Finset X → Prop)
    {st₀ : σ} (hInv₀ : Inv st₀ 0 ∅ ∅)
    (hGoal : ∀ st r S D, Inv st r S D → Disjoint S D → S ∈ ℱ → N ≤ r)
    (hStep : ∀ st r S D, Inv st r S D → Disjoint S D → S ∉ ℱ →
      ∀ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) → Q.card = b →
        ∃ q ∈ Q, ∃ st', Inv st' (r + 1) (insert q S) (D ∪ Q.erase q))
    {k : ℕ} (hWin : PickerWinsWithin b ℱ k) :
    N ≤ k := by
  have hFrom := (pickerWinsWithin_def b ℱ k).mp hWin
  have hRes := pickerWinsWithinFrom_lower_of_stateful_invariant Inv hGoal hStep
    hInv₀ (Finset.disjoint_empty_left ∅) hFrom
  simpa using hRes

/-- **Stateful delay invariant for `pickerMinRounds`** (guarded by `∃ k, PickerWinsWithin b ℱ k`):
under a stateful delay invariant witnessing `N` rounds before winning,
`N ≤ pickerMinRounds b ℱ`. -/
theorem le_pickerMinRounds_of_stateful_invariant [DecidableEq X] {σ : Type*}
    {b N : ℕ} {ℱ : Set (Finset X)} (Inv : σ → ℕ → Finset X → Finset X → Prop)
    {st₀ : σ} (hInv₀ : Inv st₀ 0 ∅ ∅)
    (hGoal : ∀ st r S D, Inv st r S D → Disjoint S D → S ∈ ℱ → N ≤ r)
    (hStep : ∀ st r S D, Inv st r S D → Disjoint S D → S ∉ ℱ →
      ∀ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) → Q.card = b →
        ∃ q ∈ Q, ∃ st', Inv st' (r + 1) (insert q S) (D ∪ Q.erase q))
    (hEx : ∃ k : ℕ, PickerWinsWithin b ℱ k) :
    N ≤ pickerMinRounds b ℱ :=
  pickerWinsWithin_lower_of_stateful_invariant Inv hInv₀ hGoal hStep
    (pickerWinsWithin_pickerMinRounds hEx)

/-- **Stateful delay invariant for `pickerMinRounds`** (guarded by `PickerWins b ℱ`). -/
theorem le_pickerMinRounds_of_stateful_invariant_of_pickerWins [DecidableEq X] {σ : Type*}
    {b N : ℕ} {ℱ : Set (Finset X)} (Inv : σ → ℕ → Finset X → Finset X → Prop)
    {st₀ : σ} (hInv₀ : Inv st₀ 0 ∅ ∅)
    (hGoal : ∀ st r S D, Inv st r S D → Disjoint S D → S ∈ ℱ → N ≤ r)
    (hStep : ∀ st r S D, Inv st r S D → Disjoint S D → S ∉ ℱ →
      ∀ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) → Q.card = b →
        ∃ q ∈ Q, ∃ st', Inv st' (r + 1) (insert q S) (D ∪ Q.erase q))
    (hWin : PickerWins b ℱ) :
    N ≤ pickerMinRounds b ℱ :=
  le_pickerMinRounds_of_stateful_invariant Inv hInv₀ hGoal hStep
    ⟨_, hWin.pickerWinsWithin_card_div⟩

/-- **Stateful delay invariant for `waiterClientMinRounds`** (Waiter–Client bias `b`, i.e., offer
size `b + 1`, guarded by `∃ k, PickerWinsWithin (b + 1) ℱ k`). -/
theorem le_waiterClientMinRounds_of_stateful_invariant [DecidableEq X] {σ : Type*}
    {b N : ℕ} {ℱ : Set (Finset X)} (Inv : σ → ℕ → Finset X → Finset X → Prop)
    {st₀ : σ} (hInv₀ : Inv st₀ 0 ∅ ∅)
    (hGoal : ∀ st r S D, Inv st r S D → Disjoint S D → S ∈ ℱ → N ≤ r)
    (hStep : ∀ st r S D, Inv st r S D → Disjoint S D → S ∉ ℱ →
      ∀ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) → Q.card = b + 1 →
        ∃ q ∈ Q, ∃ st', Inv st' (r + 1) (insert q S) (D ∪ Q.erase q))
    (hEx : ∃ k : ℕ, PickerWinsWithin (b + 1) ℱ k) :
    N ≤ waiterClientMinRounds b ℱ :=
  le_pickerMinRounds_of_stateful_invariant Inv hInv₀ hGoal hStep hEx

/-- **Stateful delay invariant for `waiterClientMinRounds`** (Waiter–Client bias `b`, guarded by
`PickerWins (b + 1) ℱ`). -/
theorem le_waiterClientMinRounds_of_stateful_invariant_of_pickerWins [DecidableEq X] {σ : Type*}
    {b N : ℕ} {ℱ : Set (Finset X)} (Inv : σ → ℕ → Finset X → Finset X → Prop)
    {st₀ : σ} (hInv₀ : Inv st₀ 0 ∅ ∅)
    (hGoal : ∀ st r S D, Inv st r S D → Disjoint S D → S ∈ ℱ → N ≤ r)
    (hStep : ∀ st r S D, Inv st r S D → Disjoint S D → S ∉ ℱ →
      ∀ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) → Q.card = b + 1 →
        ∃ q ∈ Q, ∃ st', Inv st' (r + 1) (insert q S) (D ∪ Q.erase q))
    (hWin : PickerWins (b + 1) ℱ) :
    N ≤ waiterClientMinRounds b ℱ :=
  le_waiterClientMinRounds_of_stateful_invariant Inv hInv₀ hGoal hStep
    ⟨_, hWin.pickerWinsWithin_card_div⟩

/-- **Stateless delay invariant for `pickerMinRounds`** (guarded by
`∃ k, PickerWinsWithin b ℱ k`). -/
theorem le_pickerMinRounds_of_invariant [DecidableEq X]
    {b N : ℕ} {ℱ : Set (Finset X)} (Inv : ℕ → Finset X → Finset X → Prop)
    (hInv₀ : Inv 0 ∅ ∅)
    (hGoal : ∀ r S D, Inv r S D → Disjoint S D → S ∈ ℱ → N ≤ r)
    (hStep : ∀ r S D, Inv r S D → Disjoint S D → S ∉ ℱ →
      ∀ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) → Q.card = b →
        ∃ q ∈ Q, Inv (r + 1) (insert q S) (D ∪ Q.erase q))
    (hEx : ∃ k : ℕ, PickerWinsWithin b ℱ k) :
    N ≤ pickerMinRounds b ℱ :=
  le_pickerMinRounds_of_stateful_invariant (σ := Unit) (fun _ ↦ Inv) (st₀ := ()) hInv₀
    (fun _ r S D hI ↦ hGoal r S D hI)
    (fun _ r S D hI hDisj hS Q hSub hCard ↦
      let ⟨q, hq, hNext⟩ := hStep r S D hI hDisj hS Q hSub hCard
      ⟨q, hq, (), hNext⟩)
    hEx

/-- **Stateless delay invariant for `pickerMinRounds`** (guarded by `PickerWins b ℱ`). -/
theorem le_pickerMinRounds_of_invariant_of_pickerWins [DecidableEq X]
    {b N : ℕ} {ℱ : Set (Finset X)} (Inv : ℕ → Finset X → Finset X → Prop)
    (hInv₀ : Inv 0 ∅ ∅)
    (hGoal : ∀ r S D, Inv r S D → Disjoint S D → S ∈ ℱ → N ≤ r)
    (hStep : ∀ r S D, Inv r S D → Disjoint S D → S ∉ ℱ →
      ∀ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) → Q.card = b →
        ∃ q ∈ Q, Inv (r + 1) (insert q S) (D ∪ Q.erase q))
    (hWin : PickerWins b ℱ) :
    N ≤ pickerMinRounds b ℱ :=
  le_pickerMinRounds_of_invariant Inv hInv₀ hGoal hStep ⟨_, hWin.pickerWinsWithin_card_div⟩

/-! ### Exact Evaluations and Concrete Witnesses on `Fin 3` -/

/-- Exact round duration for a hitting family $\mathcal{H}_T$: whenever $1 \le b \le |T|$ (so in
particular $T$ is nonempty), Picker forces a win in exactly `1` round. -/
theorem pickerMinRounds_hittingFamily {b : ℕ} {T : Finset X} (hb1 : 1 ≤ b) (hbLe : b ≤ T.card) :
    pickerMinRounds b (BooleanFunction.hittingFamily T) = 1 := by
  classical
  obtain ⟨Q, hQSub, hQCard⟩ := Finset.exists_subset_card_eq hbLe
  have hWin1 : PickerWinsWithin b (BooleanFunction.hittingFamily T) 1 := by
    rw [pickerWinsWithin_def]
    refine PickerWinsWithinFrom.step (by omega) (by simp) hQCard fun q hq ↦ ?_
    refine PickerWinsWithinFrom.done (by omega) ?_
    rw [BooleanFunction.mem_hittingFamily_iff]
    exact ⟨q, hQSub hq, Finset.mem_insert_self q ∅⟩
  have hDelay0 : ChooserDelays b (BooleanFunction.hittingFamily T) 0 := by
    rw [chooserDelays_def, chooserDelaysFrom_zero_iff]
    refine ⟨by omega, ?_⟩
    rw [BooleanFunction.mem_hittingFamily_iff]
    simp
  have hUpper : pickerMinRounds b (BooleanFunction.hittingFamily T) ≤ 1 :=
    pickerMinRounds_le_of_pickerWinsWithin hWin1
  have hLower : 1 ≤ pickerMinRounds b (BooleanFunction.hittingFamily T) :=
    le_pickerMinRounds_of_chooserDelays ⟨1, hWin1⟩ hDelay0
  omega

/-- Exact round duration for a nonempty hitting family $\mathcal{H}_T$ at bias $b = |T|$. -/
theorem pickerMinRounds_hittingFamily_self {T : Finset X} (hT : T.Nonempty) :
    pickerMinRounds T.card (BooleanFunction.hittingFamily T) = 1 :=
  pickerMinRounds_hittingFamily hT.card_pos le_rfl

/-- Exact Waiter–Client round duration for a hitting family $\mathcal{H}_T$: whenever
$b + 1 \le |T|$, Waiter forces a win in exactly `1` round. -/
theorem waiterClientMinRounds_hittingFamily {b : ℕ} {T : Finset X} (hLe : b + 1 ≤ T.card) :
    waiterClientMinRounds b (BooleanFunction.hittingFamily T) = 1 := by
  rw [waiterClientMinRounds_eq_pickerMinRounds]
  exact pickerMinRounds_hittingFamily (Nat.succ_pos b) hLe

/-- Exact round duration for a principal upper set $\mathcal{U}_S$ at bias $b = 1$: Picker needs
and uses exactly `S.card` rounds (in particular, `S.card ≥ 1` whenever `S.Nonempty`). -/
theorem pickerMinRounds_principalUpper (S : Finset X) :
    pickerMinRounds 1 (BooleanFunction.principalUpper S) = S.card := by
  classical
  have hPot := pickerForcesWithin_of_potential (b := 1) (stepRounds := 1) one_pos
    (Inv := fun _ D ↦ Disjoint S D) (P := fun A _ ↦ S ⊆ A)
    (φ := fun A _ ↦ (S \ A).card)
    (fun A _ _ hCard ↦ Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hCard))
    (fun A D hDisj hNotSub ↦ by
      obtain ⟨q, hqSA⟩ := Finset.not_subset.mp hNotSub
      have hqS : q ∈ S := hqSA.1
      have hqA : q ∉ A := hqSA.2
      have hqD : q ∉ D := Finset.disjoint_left.mp hDisj hqS
      have hSub : ({q} : Finset X) ⊆ Finset.univ \ (A ∪ D) := by
        refine Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, ?_⟩)
        simp [hqA, hqD]
      refine PickerForcesWithin.step one_pos hSub (Finset.card_singleton q) fun q' hq' ↦ ?_
      have hEq : q' = q := Finset.mem_singleton.mp hq'
      subst hEq
      have hErase : D ∪ ({q'} : Finset X).erase q' = D := by simp
      refine PickerForcesWithin.done one_pos (Or.inr ⟨?_, ?_⟩)
      · rwa [hErase]
      · have hqSdiff : q' ∈ S \ A := Finset.mem_sdiff.mpr ⟨hqS, hqA⟩
        have hSdiffIns : S \ insert q' A = (S \ A).erase q' := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
          tauto
        rw [hSdiffIns]
        exact Finset.card_erase_lt_of_mem hqSdiff)
    (S := ∅) (D := ∅) (Finset.disjoint_empty_right S)
  rw [Finset.sdiff_empty, mul_one] at hPot
  have hWin : PickerWinsWithin 1 (BooleanFunction.principalUpper S) S.card := by
    rw [pickerWinsWithin_def]
    refine hPot.to_pickerWinsWithinFrom fun A _ hSA ↦ ?_
    rwa [BooleanFunction.mem_principalUpper_iff]
  have hUpper : pickerMinRounds 1 (BooleanFunction.principalUpper S) ≤ S.card :=
    pickerMinRounds_le_of_pickerWinsWithin hWin
  have hLower : S.card ≤ pickerMinRounds 1 (BooleanFunction.principalUpper S) := by
    refine le_pickerMinRounds_of_invariant (b := 1) (N := S.card)
      (Inv := fun r A _ ↦ A.card ≤ r) (by simp) ?_ ?_ ⟨S.card, hWin⟩
    · intro r A _ hCard _ hA
      rw [BooleanFunction.mem_principalUpper_iff] at hA
      exact (Finset.card_le_card hA).trans hCard
    · intro r A _ hCard _ _ Q _ hQCard
      obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hQCard
      exact ⟨q, Finset.mem_singleton_self q, (Finset.card_insert_le q A).trans (by omega)⟩
  omega

/-- Exact round duration for a dictator family $\{A \mid x \in A\}$ at bias $b = 1$. -/
theorem pickerMinRounds_dictator (x : X) :
    pickerMinRounds 1 (BooleanFunction.principalUpper ({x} : Finset X)) = 1 := by
  simpa using pickerMinRounds_principalUpper ({x} : Finset X)

/-- Concrete non-vacuity witness on `Fin 3` for `Combinatorics.PickerWinsWithin`: Picker wins the
`2`-biased game on the hitting family of `{0, 1}` in `1` round. -/
lemma exists_pickerWinsWithin_fin_three :
    ∃ ℱ : Set (Finset (Fin 3)),
      BooleanFunction.IsNontrivialUpperSet ℱ ∧ PickerWinsWithin 2 ℱ 1 := by
  let T : Finset (Fin 3) := {0, 1}
  have hT : T.Nonempty := ⟨0, by simp [T]⟩
  have hNontriv : BooleanFunction.IsNontrivialUpperSet (BooleanFunction.hittingFamily T) :=
    BooleanFunction.isNontrivialUpperSet_hittingFamily hT
  have hEq : pickerMinRounds 2 (BooleanFunction.hittingFamily T) = 1 :=
    pickerMinRounds_hittingFamily (by omega) (by decide)
  have hWin : PickerWins 2 (BooleanFunction.hittingFamily T) := by
    rw [pickerWins_iff_le_pickerBiasThreshold hNontriv (by omega),
      pickerBiasThreshold_hittingFamily hT]
    decide
  refine ⟨BooleanFunction.hittingFamily T, hNontriv, ?_⟩
  simpa [hEq] using hWin.pickerWinsWithin_pickerMinRounds

/-- Concrete non-vacuity witness on `Fin 3` for `Combinatorics.ChooserDelays`: on the principal
upper set of `Finset.univ`, Chooser delays Picker for `2` rounds at bias `1`. -/
lemma exists_chooserDelays_fin_three :
    ∃ ℱ : Set (Finset (Fin 3)),
      BooleanFunction.IsNontrivialUpperSet ℱ ∧ ChooserDelays 1 ℱ 2 := by
  have hNontriv :
      BooleanFunction.IsNontrivialUpperSet
        (BooleanFunction.principalUpper (Finset.univ : Finset (Fin 3))) :=
    BooleanFunction.isNontrivialUpperSet_principalUpper Finset.univ_nonempty
  have hEq :
      pickerMinRounds 1 (BooleanFunction.principalUpper (Finset.univ : Finset (Fin 3))) = 3 := by
    simpa using pickerMinRounds_principalUpper (Finset.univ : Finset (Fin 3))
  exact ⟨BooleanFunction.principalUpper (Finset.univ : Finset (Fin 3)), hNontriv,
    chooserDelays_of_lt_pickerMinRounds (by omega)⟩

/-- Exact evaluation witness on `Fin 3` for a proper principal upper set `{0, 1}`. -/
lemma pickerMinRounds_principalUpper_fin_three :
    pickerMinRounds 1 (BooleanFunction.principalUpper ({(0 : Fin 3), 1} : Finset (Fin 3))) = 2 := by
  simpa using pickerMinRounds_principalUpper ({(0 : Fin 3), 1} : Finset (Fin 3))

/-- Exact evaluation witness on `Fin 3` for the unbiased Waiter–Client game (`b_WC = 1`, i.e.,
offer size `b = 2`) on the hitting family of `{0, 1}`. -/
lemma waiterClientMinRounds_hittingFamily_fin_three :
    waiterClientMinRounds 1
      (BooleanFunction.hittingFamily ({(0 : Fin 3), 1} : Finset (Fin 3))) = 1 :=
  waiterClientMinRounds_hittingFamily (by decide)

end BoundedGamePredicates

end Combinatorics
