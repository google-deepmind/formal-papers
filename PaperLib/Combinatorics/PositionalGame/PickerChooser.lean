module

public import PaperLib.Combinatorics.BooleanFunction.SpreadThreshold

/-!
# Picker–Chooser (Waiter–Client) Positional Games

Biased Picker–Chooser (also known as Waiter–Client) positional games played on a finite ground
type `X` with winning family $\mathcal{F} \subseteq \mathcal{P}(X)$ and integer bias $b \ge 1$.
In each round, Picker offers a subset $Q$ of $b$ unclaimed elements; Chooser claims one element
$q \in Q$ and discards the remaining $b - 1$ elements $Q \setminus \{q\}$. Play terminates once
fewer than $b$ unclaimed elements remain, and Picker wins if and only if Chooser's claimed set
belongs to $\mathcal{F}$.

## Main declarations

- `Combinatorics.PickerWinsFrom`, `Combinatorics.ChooserWinsFrom`, `Combinatorics.PickerWins`,
  `Combinatorics.ChooserWins`, `Combinatorics.pickerWins_def`, `Combinatorics.chooserWins_def`,
  `Combinatorics.ChooserWinsFrom.of_forall_exists`, `Combinatorics.pickerWinsFrom_terminal_iff`,
  `Combinatorics.pickerWinsFrom_step_iff`, `Combinatorics.chooserWinsFrom_terminal_iff`,
  `Combinatorics.chooserWinsFrom_step_iff`, `Combinatorics.not_pickerWinsFrom_zero`,
  `Combinatorics.not_chooserWinsFrom_zero`, `Combinatorics.not_pickerWins_zero`,
  `Combinatorics.not_chooserWins_zero`
- `Combinatorics.chooserWinsFrom_iff_not_pickerWinsFrom`,
  `Combinatorics.chooserWins_iff_not_pickerWins`, `Combinatorics.pickerWins_iff_not_chooserWins`
- `Combinatorics.PickerWinsFrom.of_mem`, `Combinatorics.PickerWinsFrom.mono_family`,
  `Combinatorics.PickerWins.mono_family`, `Combinatorics.ChooserWinsFrom.anti_family`,
  `Combinatorics.ChooserWins.anti_family`, `Combinatorics.PickerWinsFrom.anti_bias_state`,
  `Combinatorics.PickerWins.anti_bias`, `Combinatorics.ChooserWins.mono_bias`,
  `Combinatorics.pickerWins_one_iff`, `Combinatorics.pickerWins_one_of_isNontrivialUpperSet`,
  `Combinatorics.pickerWins_iff_empty_mem_of_card_lt`, `Combinatorics.not_pickerWins_of_card_lt`
- `Combinatorics.pickerBiasThreshold`, `Combinatorics.pickerBiasThreshold_def`,
  `Combinatorics.pickerBiasThreshold_le_card`, `Combinatorics.le_pickerBiasThreshold_of_pickerWins`,
  `Combinatorics.pickerWins_pickerBiasThreshold`, `Combinatorics.one_le_pickerBiasThreshold`,
  `Combinatorics.pickerWins_iff_le_pickerBiasThreshold`,
  `Combinatorics.chooserWins_iff_pickerBiasThreshold_lt`, `Combinatorics.pickerBiasThreshold_mono`,
  `Combinatorics.pickerWins_mapFamily_iff`, `Combinatorics.chooserWins_mapFamily_iff`,
  `Combinatorics.pickerBiasThreshold_mapFamily`
- `Combinatorics.pickerWinsFrom_of_invariant`, `Combinatorics.pickerWins_of_invariant`,
  `Combinatorics.chooserWinsFrom_of_invariant`, `Combinatorics.chooserWins_of_invariant`
- `Combinatorics.chooserWins_of_cover_sum_lt_one`,
  `Combinatorics.not_pickerWins_of_cover_sum_lt_one`,
  `Combinatorics.pickerBiasThreshold_lt_inv_expectationThreshold`
- `Combinatorics.pickerBiasThreshold_hittingFamily`,
  `Combinatorics.pickerBiasThreshold_hittingFamily_univ`,
  `Combinatorics.pickerBiasThreshold_principalUpper`, `Combinatorics.pickerBiasThreshold_dictator`,
  `Combinatorics.exists_pickerWins_fin_two`, `Combinatorics.exists_not_pickerWins_fin_two`,
  `Combinatorics.exists_chooserWins_fin_two`, `Combinatorics.exists_not_chooserWins_fin_two`

## References

* Rajko Nenadov, *Probabilistic and game thresholds*, arXiv:2610.30730 (2026) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

namespace Combinatorics

/-! ### Game Positions and Winning Predicates -/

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

end BoardHelpers

section GameMechanics
variable {X : Type*} [Fintype X]

/-- Picker has a winning strategy in the $b$-biased Picker–Chooser game on $\mathcal{F}$ starting
from Chooser's claimed set `S` and discarded set `D`. At each round Picker offers a $b$-element
subset `Q` of unclaimed elements `Finset.univ \ (S ∪ D)`, and Chooser claims one `q ∈ Q` while
discarding `Q.erase q`; play ends once fewer than $b$ unclaimed elements remain. -/
inductive PickerWinsFrom [DecidableEq X] (b : ℕ) (ℱ : Set (Finset X)) :
    Finset X → Finset X → Prop where
  | terminal {S D : Finset X} (hEnd : (Finset.univ \ (S ∪ D)).card < b) (hWin : S ∈ ℱ) :
      PickerWinsFrom b ℱ S D
  | step {S D Q : Finset X} (hb : 0 < b) (hSub : Q ⊆ Finset.univ \ (S ∪ D)) (hCard : Q.card = b)
      (hNext : ∀ q ∈ Q, PickerWinsFrom b ℱ (insert q S) (D ∪ Q.erase q)) :
      PickerWinsFrom b ℱ S D

/-- Chooser has a winning strategy in the $b$-biased Picker–Chooser game on $\mathcal{F}$ starting
from Chooser's claimed set `S` and discarded set `D`. In the step constructor, `resp` chooses a
winning response `resp Q ∈ Q.1` for every legal $b$-element offer `Q`. -/
inductive ChooserWinsFrom [DecidableEq X] (b : ℕ) (ℱ : Set (Finset X)) :
    Finset X → Finset X → Prop where
  | terminal {S D : Finset X} (hEnd : (Finset.univ \ (S ∪ D)).card < b) (hLose : S ∉ ℱ) :
      ChooserWinsFrom b ℱ S D
  | step {S D : Finset X} (hb : 0 < b) (hAvail : b ≤ (Finset.univ \ (S ∪ D)).card)
      (resp : {Q : Finset X // Q ⊆ Finset.univ \ (S ∪ D) ∧ Q.card = b} → X)
      (hMem : ∀ Q, resp Q ∈ Q.val)
      (hNext : ∀ Q, ChooserWinsFrom b ℱ (insert (resp Q) S) (D ∪ Q.val.erase (resp Q))) :
      ChooserWinsFrom b ℱ S D

/-- Step introduction rule for `Combinatorics.ChooserWinsFrom` using an existential response to
every legal $b$-element offer. -/
lemma ChooserWinsFrom.of_forall_exists [DecidableEq X] {b : ℕ} (hb : 0 < b) {ℱ : Set (Finset X)}
    {S D : Finset X} (hAvail : b ≤ (Finset.univ \ (S ∪ D)).card)
    (hResp : ∀ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) → Q.card = b →
      ∃ q ∈ Q, ChooserWinsFrom b ℱ (insert q S) (D ∪ Q.erase q)) :
    ChooserWinsFrom b ℱ S D := by
  have hEx : ∀ Q : {Q : Finset X // Q ⊆ Finset.univ \ (S ∪ D) ∧ Q.card = b},
      ∃ q ∈ Q.val, ChooserWinsFrom b ℱ (insert q S) (D ∪ Q.val.erase q) :=
    fun Q ↦ hResp Q.val Q.property.1 Q.property.2
  exact ChooserWinsFrom.step hb hAvail (fun Q ↦ (hEx Q).choose)
    (fun Q ↦ (hEx Q).choose_spec.1) (fun Q ↦ (hEx Q).choose_spec.2)

/-- Picker has a winning strategy in the $b$-biased Picker–Chooser game on $\mathcal{F}$ from the
empty initial board. -/
@[expose] def PickerWins (b : ℕ) (ℱ : Set (Finset X)) : Prop :=
  by classical exact PickerWinsFrom b ℱ ∅ ∅

/-- Chooser has a winning strategy in the $b$-biased Picker–Chooser game on $\mathcal{F}$ from the
empty initial board. -/
@[expose] def ChooserWins (b : ℕ) (ℱ : Set (Finset X)) : Prop :=
  by classical exact ChooserWinsFrom b ℱ ∅ ∅

/-- Definitional unfolding of `Combinatorics.PickerWins` for any `DecidableEq` instance. -/
lemma pickerWins_def [DecidableEq X] (b : ℕ) (ℱ : Set (Finset X)) :
    PickerWins b ℱ ↔ PickerWinsFrom b ℱ ∅ ∅ := by
  simp only [PickerWins]; convert Iff.rfl

/-- Definitional unfolding of `Combinatorics.ChooserWins` for any `DecidableEq` instance. -/
lemma chooserWins_def [DecidableEq X] (b : ℕ) (ℱ : Set (Finset X)) :
    ChooserWins b ℱ ↔ ChooserWinsFrom b ℱ ∅ ∅ := by
  simp only [ChooserWins]; convert Iff.rfl

/-- At a terminal position (`|univ \ (S ∪ D)| < b`), Picker wins iff `S ∈ ℱ`. -/
lemma pickerWinsFrom_terminal_iff [DecidableEq X] {b : ℕ} {ℱ : Set (Finset X)} {S D : Finset X}
    (hEnd : (Finset.univ \ (S ∪ D)).card < b) : PickerWinsFrom b ℱ S D ↔ S ∈ ℱ := by
  constructor
  · intro h
    cases h with
    | terminal _ hWin => exact hWin
    | step _ hSub hCard _ => have := Finset.card_le_card hSub; omega
  · exact PickerWinsFrom.terminal hEnd

/-- At a non-terminal position (`0 < b ≤ |univ \ (S ∪ D)|`), Picker wins iff there is a valid
$b$-element offer `Q` winning against every response `q ∈ Q`. -/
lemma pickerWinsFrom_step_iff [DecidableEq X] {b : ℕ} (hb : 0 < b) {ℱ : Set (Finset X)}
    {S D : Finset X} (hAvail : b ≤ (Finset.univ \ (S ∪ D)).card) :
    PickerWinsFrom b ℱ S D ↔
      ∃ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) ∧ Q.card = b ∧
        ∀ q ∈ Q, PickerWinsFrom b ℱ (insert q S) (D ∪ Q.erase q) := by
  constructor
  · intro h
    cases h with
    | terminal hEnd _ => omega
    | step _ hSub hCard hNext => exact ⟨_, hSub, hCard, hNext⟩
  · rintro ⟨Q, hSub, hCard, hNext⟩
    exact PickerWinsFrom.step hb hSub hCard hNext

/-- At a terminal position (`|univ \ (S ∪ D)| < b`), Chooser wins iff `S ∉ ℱ`. -/
lemma chooserWinsFrom_terminal_iff [DecidableEq X] {b : ℕ} {ℱ : Set (Finset X)} {S D : Finset X}
    (hEnd : (Finset.univ \ (S ∪ D)).card < b) : ChooserWinsFrom b ℱ S D ↔ S ∉ ℱ := by
  constructor
  · intro h
    cases h with
    | terminal _ hLose => exact hLose
    | step _ hAvail _ _ _ => omega
  · exact ChooserWinsFrom.terminal hEnd

/-- At a non-terminal position (`0 < b ≤ |univ \ (S ∪ D)|`), Chooser wins iff every valid
$b$-element offer `Q` admits a winning response `q ∈ Q`. -/
lemma chooserWinsFrom_step_iff [DecidableEq X] {b : ℕ} (hb : 0 < b) {ℱ : Set (Finset X)}
    {S D : Finset X} (hAvail : b ≤ (Finset.univ \ (S ∪ D)).card) :
    ChooserWinsFrom b ℱ S D ↔
      ∀ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) → Q.card = b →
        ∃ q ∈ Q, ChooserWinsFrom b ℱ (insert q S) (D ∪ Q.erase q) := by
  constructor
  · intro h Q hSub hCard
    cases h with
    | terminal hEnd _ => omega
    | step _ _ resp hMem hNext =>
      exact ⟨resp ⟨Q, hSub, hCard⟩, hMem ⟨Q, hSub, hCard⟩, hNext ⟨Q, hSub, hCard⟩⟩
  · exact ChooserWinsFrom.of_forall_exists hb hAvail

/-- Neither a terminal nor a step rule applies at bias $0$, so Picker cannot win at bias $0$. -/
@[simp] lemma not_pickerWinsFrom_zero [DecidableEq X] (ℱ : Set (Finset X)) (S D : Finset X) :
    ¬ PickerWinsFrom 0 ℱ S D := by
  intro h; cases h with
  | terminal hEnd _ => omega
  | step hb _ _ _ => omega

/-- Neither a terminal nor a step rule applies at bias $0$, so Chooser cannot win at bias $0$. -/
@[simp] lemma not_chooserWinsFrom_zero [DecidableEq X] (ℱ : Set (Finset X)) (S D : Finset X) :
    ¬ ChooserWinsFrom 0 ℱ S D := by
  intro h; cases h with
  | terminal hEnd _ => omega
  | step hb _ _ _ _ => omega

/-- Picker cannot win the Picker–Chooser game at bias $0$. -/
@[simp] lemma not_pickerWins_zero (ℱ : Set (Finset X)) : ¬ PickerWins 0 ℱ := by
  classical exact (pickerWins_def 0 ℱ).not.mpr (not_pickerWinsFrom_zero ℱ ∅ ∅)

/-- Chooser cannot win the Picker–Chooser game at bias $0$. -/
@[simp] lemma not_chooserWins_zero (ℱ : Set (Finset X)) : ¬ ChooserWins 0 ℱ := by
  classical exact (chooserWins_def 0 ℱ).not.mpr (not_chooserWinsFrom_zero ℱ ∅ ∅)

private lemma sdiff_step_eq [DecidableEq X] {S D Q : Finset X} {q : X} (hq : q ∈ Q) :
    Finset.univ \ (insert q S ∪ (D ∪ Q.erase q)) = (Finset.univ \ (S ∪ D)) \ Q := by
  rw [union_step_eq hq]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or]

private lemma card_sdiff_step [DecidableEq X] {S D Q : Finset X} {q : X}
    (hSub : Q ⊆ Finset.univ \ (S ∪ D)) (hq : q ∈ Q) :
    (Finset.univ \ (insert q S ∪ (D ∪ Q.erase q))).card + Q.card =
      (Finset.univ \ (S ∪ D)).card := by
  rw [sdiff_step_eq hq]
  exact Finset.card_sdiff_add_card_eq_card hSub

private lemma card_sdiff_step_lt [DecidableEq X] {S D Q : Finset X} {q : X}
    (hSub : Q ⊆ Finset.univ \ (S ∪ D)) (hq : q ∈ Q) :
    (Finset.univ \ (insert q S ∪ (D ∪ Q.erase q))).card < (Finset.univ \ (S ∪ D)).card := by
  have hEq := card_sdiff_step hSub hq
  have hPos : 0 < Q.card := Finset.card_pos.mpr ⟨q, hq⟩
  omega

private lemma disjoint_step [DecidableEq X] {S D Q : Finset X} {q : X}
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

/-! ### Determinacy -/

private lemma chooserWinsFrom_iff_not_pickerWinsFrom_aux [DecidableEq X] {b : ℕ} (hb : 0 < b)
    (ℱ : Set (Finset X)) :
    ∀ n : ℕ, ∀ S D : Finset X, (Finset.univ \ (S ∪ D)).card = n →
      (ChooserWinsFrom b ℱ S D ↔ ¬ PickerWinsFrom b ℱ S D) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S D hCard
    by_cases hLt : (Finset.univ \ (S ∪ D)).card < b
    · rw [chooserWinsFrom_terminal_iff hLt, pickerWinsFrom_terminal_iff hLt]
    · have hGe : b ≤ (Finset.univ \ (S ∪ D)).card := Nat.le_of_not_lt hLt
      rw [chooserWinsFrom_step_iff hb hGe, pickerWinsFrom_step_iff hb hGe]
      push Not
      refine forall_congr' fun Q ↦ imp_congr_right fun hSub ↦ imp_congr_right fun _ ↦ ?_
      refine exists_congr fun q ↦ and_congr_right fun hq ↦ ?_
      have hLt' : (Finset.univ \ (insert q S ∪ (D ∪ Q.erase q))).card < n := by
        rw [← hCard]; exact card_sdiff_step_lt hSub hq
      exact ih _ hLt' _ _ rfl

/-- **Determinacy** (arbitrary position): for every positive bias $b > 0$, either Picker or Chooser
has a winning strategy from `(S, D)`, and not both. -/
theorem chooserWinsFrom_iff_not_pickerWinsFrom [DecidableEq X] {b : ℕ} (hb : 0 < b)
    (ℱ : Set (Finset X)) (S D : Finset X) :
    ChooserWinsFrom b ℱ S D ↔ ¬ PickerWinsFrom b ℱ S D :=
  chooserWinsFrom_iff_not_pickerWinsFrom_aux hb ℱ _ S D rfl

/-- **Determinacy** (initial board): for every positive bias $b > 0$, Chooser wins if and only if
Picker does not win. -/
theorem chooserWins_iff_not_pickerWins {b : ℕ} (hb : 0 < b) (ℱ : Set (Finset X)) :
    ChooserWins b ℱ ↔ ¬ PickerWins b ℱ := by
  classical
  rw [chooserWins_def, pickerWins_def]
  exact chooserWinsFrom_iff_not_pickerWinsFrom hb ℱ ∅ ∅

/-- Equivalently, for every positive bias $b > 0$, Picker wins if and only if Chooser does not
win. -/
theorem pickerWins_iff_not_chooserWins {b : ℕ} (hb : 0 < b) (ℱ : Set (Finset X)) :
    PickerWins b ℱ ↔ ¬ ChooserWins b ℱ := by
  rw [chooserWins_iff_not_pickerWins hb, not_not]

/-! ### Monotonicity, Early Win, and Boundary Bias Behavior -/

private lemma pickerWinsFrom_of_mem_aux [DecidableEq X] {b : ℕ} (hb : 0 < b) {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) :
    ∀ n : ℕ, ∀ S D : Finset X, (Finset.univ \ (S ∪ D)).card = n → S ∈ ℱ →
      PickerWinsFrom b ℱ S D := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S D hCard hS
    by_cases hLt : (Finset.univ \ (S ∪ D)).card < b
    · exact PickerWinsFrom.terminal hLt hS
    · have hGe : b ≤ (Finset.univ \ (S ∪ D)).card := Nat.le_of_not_lt hLt
      obtain ⟨Q, hSub, hQCard⟩ := Finset.exists_subset_card_eq hGe
      refine PickerWinsFrom.step hb hSub hQCard fun q hq ↦ ?_
      have hLt' : (Finset.univ \ (insert q S ∪ (D ∪ Q.erase q))).card < n := by
        rw [← hCard]; exact card_sdiff_step_lt hSub hq
      exact ih _ hLt' _ _ rfl (hℱ (Finset.subset_insert q S) hS)

/-- **Early-win property**: for an upper set $\mathcal{F}$ and positive bias $b > 0$, once
Chooser's claimed set `S` already lies in $\mathcal{F}$, Picker wins from `(S, D)`. -/
theorem PickerWinsFrom.of_mem [DecidableEq X] {b : ℕ} (hb : 0 < b) {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {S D : Finset X} (hS : S ∈ ℱ) : PickerWinsFrom b ℱ S D :=
  pickerWinsFrom_of_mem_aux hb hℱ _ S D rfl hS

/-- Enlarging the winning family preserves a winning strategy for Picker from `(S, D)`. -/
lemma PickerWinsFrom.mono_family [DecidableEq X] {b : ℕ} {ℱ₁ ℱ₂ : Set (Finset X)}
    (hSub : ℱ₁ ⊆ ℱ₂) {S D : Finset X} (h : PickerWinsFrom b ℱ₁ S D) :
    PickerWinsFrom b ℱ₂ S D := by
  induction h with
  | terminal hEnd hWin => exact PickerWinsFrom.terminal hEnd (hSub hWin)
  | step hb hQSub hQCard _ ih => exact PickerWinsFrom.step hb hQSub hQCard ih

/-- Enlarging the winning family preserves a winning strategy for Picker from the initial board. -/
theorem PickerWins.mono_family {b : ℕ} {ℱ₁ ℱ₂ : Set (Finset X)} (hSub : ℱ₁ ⊆ ℱ₂)
    (h : PickerWins b ℱ₁) : PickerWins b ℱ₂ := by
  classical
  exact (pickerWins_def b ℱ₂).mpr (((pickerWins_def b ℱ₁).mp h).mono_family hSub)

/-- Shrinking the winning family preserves a winning strategy for Chooser from `(S, D)`. -/
lemma ChooserWinsFrom.anti_family [DecidableEq X] {b : ℕ} {ℱ₁ ℱ₂ : Set (Finset X)}
    (hSub : ℱ₁ ⊆ ℱ₂) {S D : Finset X} (h : ChooserWinsFrom b ℱ₂ S D) :
    ChooserWinsFrom b ℱ₁ S D := by
  induction h with
  | terminal hEnd hLose => exact ChooserWinsFrom.terminal hEnd (fun hMem ↦ hLose (hSub hMem))
  | step hb hAvail resp hMem _ ih => exact ChooserWinsFrom.step hb hAvail resp hMem ih

/-- Shrinking the winning family preserves a winning strategy for Chooser from the initial board. -/
theorem ChooserWins.anti_family {b : ℕ} {ℱ₁ ℱ₂ : Set (Finset X)} (hSub : ℱ₁ ⊆ ℱ₂)
    (h : ChooserWins b ℱ₂) : ChooserWins b ℱ₁ := by
  classical
  exact (chooserWins_def b ℱ₁).mpr (((chooserWins_def b ℱ₂).mp h).anti_family hSub)

/-- **Bias monotonicity (state form)**: for an upper set $\mathcal{F}$ and $1 \le b' \le b$, if
Picker wins at bias $b$ from `(S₁, D₁)`, then Picker wins at bias $b'$ from any more favorable
position `(S₂, D₂)` with `S₁ ⊆ S₂` and `S₂ ∪ D₂ ⊆ S₁ ∪ D₁`. -/
theorem PickerWinsFrom.anti_bias_state [DecidableEq X] {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    {b b' : ℕ} (hb' : 1 ≤ b') (hLe : b' ≤ b) {S₁ D₁ : Finset X}
    (hWin : PickerWinsFrom b ℱ S₁ D₁) :
    ∀ {S₂ D₂ : Finset X}, S₁ ⊆ S₂ → S₂ ∪ D₂ ⊆ S₁ ∪ D₁ → PickerWinsFrom b' ℱ S₂ D₂ := by
  induction hWin with
  | @terminal S₁ D₁ hEnd hMem =>
    intro S₂ D₂ hS _
    exact PickerWinsFrom.of_mem (by omega) hℱ (hℱ hS hMem)
  | @step S₁ D₁ Q hb hQSub hQCard hNext ih =>
    intro S₂ D₂ hS hUD
    have hQSub₂ : Q ⊆ Finset.univ \ (S₂ ∪ D₂) :=
      hQSub.trans (Finset.sdiff_subset_sdiff subset_rfl hUD)
    obtain ⟨Q', hQ'SubQ, hQ'Card⟩ := Finset.exists_subset_card_eq (s := Q) (hQCard ▸ hLe)
    refine PickerWinsFrom.step (by omega) (hQ'SubQ.trans hQSub₂) hQ'Card fun q hq' ↦ ?_
    have hq : q ∈ Q := hQ'SubQ hq'
    refine ih q hq (Finset.insert_subset_insert q hS) ?_
    rw [union_step_eq hq, union_step_eq hq']
    exact Finset.union_subset_union hUD hQ'SubQ

/-- **Bias monotonicity**: for an upper set $\mathcal{F}$ and $1 \le b' \le b$, if Picker wins at
bias $b$, then Picker also wins at bias $b'$. -/
theorem PickerWins.anti_bias {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) {b b' : ℕ}
    (hb' : 1 ≤ b') (hLe : b' ≤ b) (hWin : PickerWins b ℱ) : PickerWins b' ℱ := by
  classical
  exact (pickerWins_def b' ℱ).mpr
    (((pickerWins_def b ℱ).mp hWin).anti_bias_state hℱ hb' hLe subset_rfl subset_rfl)

/-- **Bias monotonicity for Chooser**: for an upper set $\mathcal{F}$ and $1 \le b \le b'$, if
Chooser wins at bias $b$, then Chooser also wins at bias $b'$. -/
theorem ChooserWins.mono_bias {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) {b b' : ℕ}
    (hb : 1 ≤ b) (hLe : b ≤ b') (hWin : ChooserWins b ℱ) : ChooserWins b' ℱ := by
  rw [chooserWins_iff_not_pickerWins (by omega)] at hWin ⊢
  exact fun hP ↦ hWin (hP.anti_bias hℱ hb hLe)

private lemma singleton_step_union_sdiff [DecidableEq X] {S D : Finset X} {q : X}
    (hqMem : q ∈ Finset.univ \ (S ∪ D)) :
    insert q S ∪ (Finset.univ \ (insert q S ∪ (D ∪ ({q} : Finset X).erase q))) =
      S ∪ (Finset.univ \ (S ∪ D)) := by
  rw [sdiff_step_eq (Finset.mem_singleton_self q)]
  have hNotSD : q ∉ S ∧ q ∉ D := by
    simpa [Finset.mem_sdiff, Finset.mem_union] using hqMem
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton,
    Finset.mem_univ, true_and, not_or]
  by_cases hxq : x = q
  · subst hxq; simp [hNotSD]
  · simp [hxq]

private lemma pickerWinsFrom_one_iff [DecidableEq X] (ℱ : Set (Finset X)) :
    ∀ n : ℕ, ∀ S D : Finset X, (Finset.univ \ (S ∪ D)).card = n →
      (PickerWinsFrom 1 ℱ S D ↔ S ∪ (Finset.univ \ (S ∪ D)) ∈ ℱ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S D hCard
    by_cases hEmpty : Finset.univ \ (S ∪ D) = ∅
    · have hLt : (Finset.univ \ (S ∪ D)).card < 1 := by simp [hEmpty]
      rw [hEmpty, Finset.union_empty, pickerWinsFrom_terminal_iff hLt]
    · have hPos : 1 ≤ (Finset.univ \ (S ∪ D)).card :=
        Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hEmpty)
      rw [pickerWinsFrom_step_iff one_pos hPos]
      constructor
      · rintro ⟨Q, hSub, hQCard, hNext⟩
        obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hQCard
        have hq : q ∈ ({q} : Finset X) := Finset.mem_singleton_self q
        have hqMem : q ∈ Finset.univ \ (S ∪ D) := hSub hq
        have hLt' : (Finset.univ \ (insert q S ∪ (D ∪ ({q} : Finset X).erase q))).card < n := by
          rw [← hCard]; exact card_sdiff_step_lt hSub hq
        have hNextMem := (ih _ hLt' _ _ rfl).mp (hNext q hq)
        rwa [singleton_step_union_sdiff hqMem] at hNextMem
      · intro hMem
        obtain ⟨q, hqMem⟩ := Finset.ne_empty_iff_nonempty.mp hEmpty
        have hSub : ({q} : Finset X) ⊆ Finset.univ \ (S ∪ D) :=
          Finset.singleton_subset_iff.mpr hqMem
        refine ⟨{q}, hSub, Finset.card_singleton q, fun q' hq' ↦ ?_⟩
        have hEq : q' = q := Finset.mem_singleton.mp hq'
        subst hEq
        have hLt' : (Finset.univ \ (insert q' S ∪ (D ∪ ({q'} : Finset X).erase q'))).card < n := by
          rw [← hCard]; exact card_sdiff_step_lt hSub (Finset.mem_singleton_self q')
        refine (ih _ hLt' _ _ rfl).mpr ?_
        rwa [singleton_step_union_sdiff hqMem]

/-- At bias $b = 1$, Chooser is forced to claim every element of `X`, so Picker wins if and only if
`Finset.univ ∈ ℱ`. -/
theorem pickerWins_one_iff (ℱ : Set (Finset X)) :
    PickerWins 1 ℱ ↔ Finset.univ ∈ ℱ := by
  classical
  rw [pickerWins_def, pickerWinsFrom_one_iff ℱ _ ∅ ∅ rfl]
  simp

/-- At bias $b = 1$, Picker wins on every nontrivial upper set $\mathcal{F}$. -/
theorem pickerWins_one_of_isNontrivialUpperSet {ℱ : Set (Finset X)}
    (hℱ : BooleanFunction.IsNontrivialUpperSet ℱ) : PickerWins 1 ℱ :=
  (pickerWins_one_iff ℱ).mpr hℱ.univ_mem

/-- When $b > |X|$, no move can be made from the initial board, so Picker wins if and only if
$\emptyset \in \mathcal{F}$. -/
theorem pickerWins_iff_empty_mem_of_card_lt {b : ℕ} (hb : Fintype.card X < b)
    (ℱ : Set (Finset X)) : PickerWins b ℱ ↔ ∅ ∈ ℱ := by
  classical
  rw [pickerWins_def]
  have hEnd : (Finset.univ \ ((∅ : Finset X) ∪ ∅)).card < b := by simpa using hb
  exact pickerWinsFrom_terminal_iff hEnd

/-- If $\emptyset \notin \mathcal{F}$ and $b > |X|$, then Picker cannot win at bias $b$. -/
theorem not_pickerWins_of_card_lt {b : ℕ} {ℱ : Set (Finset X)} (hEmpty : ∅ ∉ ℱ)
    (hb : Fintype.card X < b) : ¬ PickerWins b ℱ := by
  rwa [pickerWins_iff_empty_mem_of_card_lt hb]

/-! ### Threshold Bias `pickerBiasThreshold` and Bijection Equivariance -/

/-- The threshold bias $b(\mathcal{F}) := \sup \{b \in \mathbb{N} \mid \text{Picker wins }
(\mathcal{F}, b)\}$ of the Picker–Chooser game on $\mathcal{F}$. For every family with
$\emptyset \notin \mathcal{F}$ (in particular, every nontrivial upper set), the set of winning
biases is bounded above by $|X|$ and the supremum is attained as a maximum. -/
@[expose] def pickerBiasThreshold (ℱ : Set (Finset X)) : ℕ := sSup {b : ℕ | PickerWins b ℱ}

/-- Definitional unfolding of `Combinatorics.pickerBiasThreshold`. -/
lemma pickerBiasThreshold_def (ℱ : Set (Finset X)) :
    pickerBiasThreshold ℱ = sSup {b : ℕ | PickerWins b ℱ} := rfl

private lemma bddAbove_pickerWins {ℱ : Set (Finset X)} (hEmpty : ∅ ∉ ℱ) :
    BddAbove {b : ℕ | PickerWins b ℱ} :=
  ⟨Fintype.card X, fun _ hb ↦ Nat.le_of_not_lt fun hLt ↦ not_pickerWins_of_card_lt hEmpty hLt hb⟩

/-- When $\emptyset \notin \mathcal{F}$, the threshold bias is at most $|X|$. -/
theorem pickerBiasThreshold_le_card {ℱ : Set (Finset X)} (hEmpty : ∅ ∉ ℱ) :
    pickerBiasThreshold ℱ ≤ Fintype.card X :=
  csSup_le' fun _ hb ↦ Nat.le_of_not_lt fun hLt ↦ not_pickerWins_of_card_lt hEmpty hLt hb

/-- When $\emptyset \notin \mathcal{F}$, any winning bias for Picker is at most
`pickerBiasThreshold ℱ`. -/
theorem le_pickerBiasThreshold_of_pickerWins {ℱ : Set (Finset X)} (hEmpty : ∅ ∉ ℱ) {b : ℕ}
    (hb : PickerWins b ℱ) : b ≤ pickerBiasThreshold ℱ :=
  le_csSup (bddAbove_pickerWins hEmpty) hb

/-- For every nontrivial upper set $\mathcal{F}$, Picker wins at the threshold bias
$b(\mathcal{F})$. -/
theorem pickerWins_pickerBiasThreshold {ℱ : Set (Finset X)}
    (hℱ : BooleanFunction.IsNontrivialUpperSet ℱ) :
    PickerWins (pickerBiasThreshold ℱ) ℱ := by
  have hNe : ({b : ℕ | PickerWins b ℱ}).Nonempty :=
    ⟨1, pickerWins_one_of_isNontrivialUpperSet hℱ⟩
  exact Nat.sSup_mem hNe (bddAbove_pickerWins hℱ.empty_notMem)

/-- For every nontrivial upper set $\mathcal{F}$, the threshold bias is at least $1$. -/
theorem one_le_pickerBiasThreshold {ℱ : Set (Finset X)}
    (hℱ : BooleanFunction.IsNontrivialUpperSet ℱ) : 1 ≤ pickerBiasThreshold ℱ :=
  le_pickerBiasThreshold_of_pickerWins hℱ.empty_notMem (pickerWins_one_of_isNontrivialUpperSet hℱ)

/-- Threshold characterization for Picker: on a nontrivial upper set $\mathcal{F}$ and positive
bias $b \ge 1$, Picker wins at bias $b$ if and only if $b \le b(\mathcal{F})$. -/
theorem pickerWins_iff_le_pickerBiasThreshold {ℱ : Set (Finset X)}
    (hℱ : BooleanFunction.IsNontrivialUpperSet ℱ) {b : ℕ} (hb : 1 ≤ b) :
    PickerWins b ℱ ↔ b ≤ pickerBiasThreshold ℱ :=
  ⟨le_pickerBiasThreshold_of_pickerWins hℱ.empty_notMem,
    fun hLe ↦ (pickerWins_pickerBiasThreshold hℱ).anti_bias hℱ.isUpperSet hb hLe⟩

/-- Threshold characterization for Chooser: on a nontrivial upper set $\mathcal{F}$ and positive
bias $b \ge 1$, Chooser wins at bias $b$ if and only if $b(\mathcal{F}) < b$. -/
theorem chooserWins_iff_pickerBiasThreshold_lt {ℱ : Set (Finset X)}
    (hℱ : BooleanFunction.IsNontrivialUpperSet ℱ) {b : ℕ} (hb : 1 ≤ b) :
    ChooserWins b ℱ ↔ pickerBiasThreshold ℱ < b := by
  rw [chooserWins_iff_not_pickerWins (by omega),
    pickerWins_iff_le_pickerBiasThreshold hℱ hb, not_le]

/-- Monotonicity of the threshold bias in the winning family $\mathcal{F}$. -/
theorem pickerBiasThreshold_mono {ℱ₁ ℱ₂ : Set (Finset X)}
    (h₁ : BooleanFunction.IsNontrivialUpperSet ℱ₁)
    (h₂ : BooleanFunction.IsNontrivialUpperSet ℱ₂) (hSub : ℱ₁ ⊆ ℱ₂) :
    pickerBiasThreshold ℱ₁ ≤ pickerBiasThreshold ℱ₂ :=
  le_pickerBiasThreshold_of_pickerWins h₂.empty_notMem
    ((pickerWins_pickerBiasThreshold h₁).mono_family hSub)

private lemma pickerWinsFrom_mapFamily_aux {Y : Type*} [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) {b : ℕ} {ℱ : Set (Finset X)} {S D : Finset X}
    (h : PickerWinsFrom b ℱ S D) :
    PickerWinsFrom b (BooleanFunction.mapFamily e ℱ)
      (S.map e.toEmbedding) (D.map e.toEmbedding) := by
  induction h with
  | @terminal S D hEnd hWin =>
    have hMapSdiff : Finset.univ \ (S.map e.toEmbedding ∪ D.map e.toEmbedding) =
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
    have hEnd' : (Finset.univ \ (S.map e.toEmbedding ∪ D.map e.toEmbedding)).card < b := by
      rw [hMapSdiff, Finset.card_map]; exact hEnd
    have hWin' : S.map e.toEmbedding ∈ BooleanFunction.mapFamily e ℱ := by
      rw [BooleanFunction.mem_mapFamily_iff]
      convert hWin using 1
      ext x; simp
    exact PickerWinsFrom.terminal hEnd' hWin'
  | @step S D Q hb hSub hCard _ ih =>
    have hSub' :
        Q.map e.toEmbedding ⊆ Finset.univ \ (S.map e.toEmbedding ∪ D.map e.toEmbedding) := by
      intro y hy
      obtain ⟨x, hxQ, rfl⟩ := Finset.mem_map.mp hy
      have hx := Finset.mem_sdiff.mp (hSub hxQ)
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_map,
        Equiv.coe_toEmbedding, true_and]
      rintro (⟨x', hx', hEq⟩ | ⟨x', hx', hEq⟩)
      · exact hx.2 (Finset.mem_union_left D (e.injective hEq ▸ hx'))
      · exact hx.2 (Finset.mem_union_right S (e.injective hEq ▸ hx'))
    refine PickerWinsFrom.step hb hSub' (by rw [Finset.card_map, hCard]) fun y hy ↦ ?_
    obtain ⟨q, hqQ, rfl⟩ := Finset.mem_map.mp hy
    have hIns : insert (e.toEmbedding q) (S.map e.toEmbedding) =
        (insert q S).map e.toEmbedding := by
      ext z; simp
    have hDisc : D.map e.toEmbedding ∪ (Q.map e.toEmbedding).erase (e.toEmbedding q) =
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
    rw [hIns, hDisc]
    exact ih q hqQ

/-- Picker's winning predicate is invariant under bijections of the ground type. -/
theorem pickerWins_mapFamily_iff {Y : Type*} [Fintype Y] (e : X ≃ Y) (b : ℕ)
    (ℱ : Set (Finset X)) : PickerWins b (BooleanFunction.mapFamily e ℱ) ↔ PickerWins b ℱ := by
  classical
  constructor
  · intro h
    have h' := pickerWinsFrom_mapFamily_aux e.symm ((pickerWins_def b _).mp h)
    rw [BooleanFunction.mapFamily_symm_mapFamily, Finset.map_empty] at h'
    exact (pickerWins_def b ℱ).mpr h'
  · intro h
    have h' := pickerWinsFrom_mapFamily_aux e ((pickerWins_def b ℱ).mp h)
    rw [Finset.map_empty] at h'
    exact (pickerWins_def b _).mpr h'

/-- Chooser's winning predicate is invariant under bijections of the ground type. -/
theorem chooserWins_mapFamily_iff {Y : Type*} [Fintype Y] (e : X ≃ Y) (b : ℕ)
    (ℱ : Set (Finset X)) : ChooserWins b (BooleanFunction.mapFamily e ℱ) ↔ ChooserWins b ℱ := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [chooserWins_iff_not_pickerWins hb, chooserWins_iff_not_pickerWins hb,
      pickerWins_mapFamily_iff]

/-- The threshold bias is invariant under bijections of the ground type. -/
theorem pickerBiasThreshold_mapFamily {Y : Type*} [Fintype Y] (e : X ≃ Y) (ℱ : Set (Finset X)) :
    pickerBiasThreshold (BooleanFunction.mapFamily e ℱ) = pickerBiasThreshold ℱ := by
  simp only [pickerBiasThreshold_def, pickerWins_mapFamily_iff]

/-! ### Strategy Invariant Principles -/

private lemma pickerWinsFrom_of_invariant_aux [DecidableEq X] {b : ℕ} (hb : 0 < b)
    {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) (Inv : Finset X → Finset X → Prop)
    (hStep : ∀ S D : Finset X, Inv S D → Disjoint S D → S ∉ ℱ →
      ∃ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) ∧ Q.card = b ∧
        ∀ q ∈ Q, Inv (insert q S) (D ∪ Q.erase q)) :
    ∀ n : ℕ, ∀ S D : Finset X, (Finset.univ \ (S ∪ D)).card = n →
      Inv S D → Disjoint S D → PickerWinsFrom b ℱ S D := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S D hCard hInv hDisj
    by_cases hMem : S ∈ ℱ
    · exact PickerWinsFrom.of_mem hb hℱ hMem
    · obtain ⟨Q, hSub, hQCard, hInvNext⟩ := hStep S D hInv hDisj hMem
      refine PickerWinsFrom.step hb hSub hQCard fun q hq ↦ ?_
      have hLt : (Finset.univ \ (insert q S ∪ (D ∪ Q.erase q))).card < n := by
        rw [← hCard]; exact card_sdiff_step_lt hSub hq
      exact ih _ hLt _ _ rfl (hInvNext q hq) (disjoint_step hDisj hSub hq)

/-- **Strategy invariant principle for Picker** (from position `(S₀, D₀)`): if an invariant `Inv`
holds at a disjoint position `(S₀, D₀)` and whenever `Inv S D`, `Disjoint S D`, and `S ∉ ℱ` Picker
can offer a valid $b$-set `Q` preserving `Inv` for every response `q ∈ Q`, then Picker wins on the
upper set $\mathcal{F}$ from `(S₀, D₀)`. -/
theorem pickerWinsFrom_of_invariant [DecidableEq X] {b : ℕ} (hb : 0 < b)
    {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) (Inv : Finset X → Finset X → Prop)
    {S₀ D₀ : Finset X} (hInv₀ : Inv S₀ D₀) (hDisj₀ : Disjoint S₀ D₀)
    (hStep : ∀ S D : Finset X, Inv S D → Disjoint S D → S ∉ ℱ →
      ∃ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) ∧ Q.card = b ∧
        ∀ q ∈ Q, Inv (insert q S) (D ∪ Q.erase q)) :
    PickerWinsFrom b ℱ S₀ D₀ :=
  pickerWinsFrom_of_invariant_aux hb hℱ Inv hStep _ S₀ D₀ rfl hInv₀ hDisj₀

/-- **Strategy invariant principle for Picker** (from the initial empty board). -/
theorem pickerWins_of_invariant [DecidableEq X] {b : ℕ} (hb : 0 < b)
    {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) (Inv : Finset X → Finset X → Prop)
    (hInv₀ : Inv ∅ ∅)
    (hStep : ∀ S D : Finset X, Inv S D → Disjoint S D → S ∉ ℱ →
      ∃ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) ∧ Q.card = b ∧
        ∀ q ∈ Q, Inv (insert q S) (D ∪ Q.erase q)) :
    PickerWins b ℱ :=
  (pickerWins_def b ℱ).mpr
    (pickerWinsFrom_of_invariant hb hℱ Inv hInv₀ (Finset.disjoint_empty_left ∅) hStep)

private lemma chooserWinsFrom_of_invariant_aux [DecidableEq X] {b : ℕ} (hb : 0 < b)
    {ℱ : Set (Finset X)} (Inv : Finset X → Finset X → Prop)
    (hSafe : ∀ S D : Finset X, Inv S D → Disjoint S D → S ∉ ℱ)
    (hStep : ∀ S D : Finset X, Inv S D → Disjoint S D →
      ∀ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) → Q.card = b →
        ∃ q ∈ Q, Inv (insert q S) (D ∪ Q.erase q)) :
    ∀ n : ℕ, ∀ S D : Finset X, (Finset.univ \ (S ∪ D)).card = n →
      Inv S D → Disjoint S D → ChooserWinsFrom b ℱ S D := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S D hCard hInv hDisj
    by_cases hLt : (Finset.univ \ (S ∪ D)).card < b
    · exact ChooserWinsFrom.terminal hLt (hSafe S D hInv hDisj)
    · refine ChooserWinsFrom.of_forall_exists hb (Nat.le_of_not_lt hLt) fun Q hSub hQCard ↦ ?_
      obtain ⟨q, hq, hInvNext⟩ := hStep S D hInv hDisj Q hSub hQCard
      have hLt' : (Finset.univ \ (insert q S ∪ (D ∪ Q.erase q))).card < n := by
        rw [← hCard]; exact card_sdiff_step_lt hSub hq
      exact ⟨q, hq, ih _ hLt' _ _ rfl hInvNext (disjoint_step hDisj hSub hq)⟩

/-- **Strategy invariant principle for Chooser** (from position `(S₀, D₀)`): if `Inv` excludes
winning sets `S ∈ ℱ` and Chooser can maintain `Inv` against every valid $b$-element offer `Q`,
then Chooser wins from `(S₀, D₀)`. -/
theorem chooserWinsFrom_of_invariant [DecidableEq X] {b : ℕ} (hb : 0 < b)
    {ℱ : Set (Finset X)} (Inv : Finset X → Finset X → Prop)
    {S₀ D₀ : Finset X} (hInv₀ : Inv S₀ D₀) (hDisj₀ : Disjoint S₀ D₀)
    (hSafe : ∀ S D : Finset X, Inv S D → Disjoint S D → S ∉ ℱ)
    (hStep : ∀ S D : Finset X, Inv S D → Disjoint S D →
      ∀ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) → Q.card = b →
        ∃ q ∈ Q, Inv (insert q S) (D ∪ Q.erase q)) :
    ChooserWinsFrom b ℱ S₀ D₀ :=
  chooserWinsFrom_of_invariant_aux hb Inv hSafe hStep _ S₀ D₀ rfl hInv₀ hDisj₀

/-- **Strategy invariant principle for Chooser** (from the initial empty board). -/
theorem chooserWins_of_invariant [DecidableEq X] {b : ℕ} (hb : 0 < b)
    {ℱ : Set (Finset X)} (Inv : Finset X → Finset X → Prop) (hInv₀ : Inv ∅ ∅)
    (hSafe : ∀ S D : Finset X, Inv S D → Disjoint S D → S ∉ ℱ)
    (hStep : ∀ S D : Finset X, Inv S D → Disjoint S D →
      ∀ Q : Finset X, Q ⊆ Finset.univ \ (S ∪ D) → Q.card = b →
        ∃ q ∈ Q, Inv (insert q S) (D ∪ Q.erase q)) :
    ChooserWins b ℱ :=
  (chooserWins_def b ℱ).mpr
    (chooserWinsFrom_of_invariant hb Inv hInv₀ (Finset.disjoint_empty_left ∅) hSafe hStep)

/-! ### Erdős–Selfridge Potential Method and Expectation-Threshold Bound -/

private def erdosSelfridgePotential [DecidableEq X] (b : ℕ) (𝒢 : Finset (Finset X))
    (S D : Finset X) : ℝ :=
  ∑ T ∈ 𝒢, if Disjoint T D then ((b : ℝ)⁻¹) ^ (T \ S).card else 0

private lemma erdosSelfridgePotential_term_sum_le [DecidableEq X] {b : ℕ} (hb : 1 ≤ b)
    {S D Q T : Finset X} (hSub : Q ⊆ Finset.univ \ (S ∪ D)) (hQCard : Q.card = b) :
    (∑ q ∈ Q, if Disjoint T (D ∪ Q.erase q) then ((b : ℝ)⁻¹) ^ (T \ insert q S).card else 0) ≤
      (b : ℝ) * (if Disjoint T D then ((b : ℝ)⁻¹) ^ (T \ S).card else 0) := by
  have hbPos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hInvNonneg : (0 : ℝ) ≤ (b : ℝ)⁻¹ := inv_nonneg.mpr hbPos.le
  by_cases hDisjD : Disjoint T D
  · simp only [hDisjD, ↓reduceIte]
    have hInterCard : (T ∩ Q).card = 0 ∨ (T ∩ Q).card = 1 ∨ 2 ≤ (T ∩ Q).card := by omega
    rcases hInterCard with h0 | h1 | h2
    · have hTQDisj : Disjoint T Q := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.card_eq_zero.mp h0)
      have hTerm : ∀ q ∈ Q,
          (if Disjoint T (D ∪ Q.erase q) then ((b : ℝ)⁻¹) ^ (T \ insert q S).card else 0) =
            ((b : ℝ)⁻¹) ^ (T \ S).card := fun q hq ↦ by
        have hD' : Disjoint T (D ∪ Q.erase q) :=
          Finset.disjoint_union_right.mpr ⟨hDisjD, hTQDisj.mono_right (Finset.erase_subset q Q)⟩
        have hqNotT : q ∉ T := Finset.disjoint_right.mp hTQDisj hq
        have hSdiff : T \ insert q S = T \ S := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
          exact ⟨fun ⟨hxT, _, hxS⟩ ↦ ⟨hxT, hxS⟩,
            fun ⟨hxT, hxS⟩ ↦ ⟨hxT, fun hEq ↦ hqNotT (hEq ▸ hxT), hxS⟩⟩
        simp [hD', hSdiff]
      rw [Finset.sum_congr rfl hTerm, Finset.sum_const, hQCard, nsmul_eq_mul]
    · obtain ⟨q₀, hq₀Eq⟩ := Finset.card_eq_one.mp h1
      have hq₀Mem : q₀ ∈ T ∩ Q := hq₀Eq ▸ Finset.mem_singleton_self q₀
      have hq₀T : q₀ ∈ T := (Finset.mem_inter.mp hq₀Mem).1
      have hq₀Q : q₀ ∈ Q := (Finset.mem_inter.mp hq₀Mem).2
      have hq₀NotS : q₀ ∉ S := by
        have hM := (Finset.mem_sdiff.mp (hSub hq₀Q)).2
        exact fun hIn ↦ hM (Finset.mem_union_left D hIn)
      have hZeroOther : ∀ q ∈ Q, q ≠ q₀ →
          (if Disjoint T (D ∪ Q.erase q) then ((b : ℝ)⁻¹) ^ (T \ insert q S).card else 0) = 0 := by
        intro q _ hNe
        have hNotDisj : ¬ Disjoint T (D ∪ Q.erase q) := fun hDisj ↦
          Finset.disjoint_left.mp hDisj hq₀T
            (Finset.mem_union_right D (Finset.mem_erase.mpr ⟨hNe.symm, hq₀Q⟩))
        simp [hNotDisj]
      rw [Finset.sum_eq_single q₀ hZeroOther (fun hAbs ↦ absurd hq₀Q hAbs)]
      have hDisjQ₀ : Disjoint T (D ∪ Q.erase q₀) := by
        refine Finset.disjoint_union_right.mpr
          ⟨hDisjD, Finset.disjoint_left.mpr fun x hxT hxEr ↦ ?_⟩
        obtain ⟨hNe, hxQ⟩ := Finset.mem_erase.mp hxEr
        have hxMem : x ∈ T ∩ Q := Finset.mem_inter.mpr ⟨hxT, hxQ⟩
        rw [hq₀Eq, Finset.mem_singleton] at hxMem
        exact hNe hxMem
      have hSdiff : T \ insert q₀ S = (T \ S).erase q₀ := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        tauto
      have hq₀Sdiff : q₀ ∈ T \ S := Finset.mem_sdiff.mpr ⟨hq₀T, hq₀NotS⟩
      have hCardStep : (T \ S).card = (T \ insert q₀ S).card + 1 := by
        rw [hSdiff, Finset.card_erase_add_one hq₀Sdiff]
      simp only [hDisjQ₀, ↓reduceIte]
      rw [hCardStep, pow_succ', ← mul_assoc, mul_inv_cancel₀ hbPos.ne', one_mul]
    · have hAllZero : ∀ q ∈ Q,
          (if Disjoint T (D ∪ Q.erase q) then ((b : ℝ)⁻¹) ^ (T \ insert q S).card else 0) = 0 := by
        intro q _
        have hNotDisj : ¬ Disjoint T (D ∪ Q.erase q) := by
          obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.mp (by omega : 1 < (T ∩ Q).card)
          intro hDisj
          by_cases haq : a = q
          · have hcq : c ≠ q := fun hEq ↦ hac (haq.trans hEq.symm)
            exact Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp hc).1
              (Finset.mem_union_right D (Finset.mem_erase.mpr ⟨hcq, (Finset.mem_inter.mp hc).2⟩))
          · exact Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp ha).1
              (Finset.mem_union_right D (Finset.mem_erase.mpr ⟨haq, (Finset.mem_inter.mp ha).2⟩))
        simp [hNotDisj]
      rw [Finset.sum_eq_zero hAllZero]
      exact mul_nonneg hbPos.le (pow_nonneg hInvNonneg _)
  · simp only [hDisjD, ↓reduceIte, mul_zero]
    rw [Finset.sum_eq_zero]
    intro q _
    have hNotDisj : ¬ Disjoint T (D ∪ Q.erase q) := fun h ↦
      hDisjD (h.mono_right Finset.subset_union_left)
    simp [hNotDisj]

/-- **Erdős–Selfridge criterion for Picker–Chooser games**: if $b \ge 1$ and $\mathcal{F}$ is
covered by $\langle \mathcal{G} \rangle$ with $\sum_{T \in \mathcal{G}} b^{-|T|} < 1$, then Chooser
has a winning strategy in the $b$-biased Picker–Chooser game on $\mathcal{F}$. -/
theorem chooserWins_of_cover_sum_lt_one {b : ℕ} (hb : 1 ≤ b) {ℱ : Set (Finset X)}
    {𝒢 : Finset (Finset X)} (hCov : ℱ ⊆ BooleanFunction.upperClosureFamily 𝒢)
    (hSum : (∑ T ∈ 𝒢, ((b : ℝ)⁻¹) ^ T.card) < 1) : ChooserWins b ℱ := by
  classical
  have hbPos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hInvNonneg : (0 : ℝ) ≤ (b : ℝ)⁻¹ := inv_nonneg.mpr hbPos.le
  refine chooserWins_of_invariant (by omega)
    (fun S D ↦ erdosSelfridgePotential b 𝒢 S D < 1) ?_ ?_ ?_
  · simpa [erdosSelfridgePotential] using hSum
  · intro S D hPot hDisj hS
    obtain ⟨T, hT𝒢, hTS⟩ := hCov hS
    have hTDisj : Disjoint T D := hDisj.mono_left hTS
    have hTSdiff : T \ S = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hTS
    have hOneLe : (1 : ℝ) ≤ erdosSelfridgePotential b 𝒢 S D := by
      rw [erdosSelfridgePotential]
      have hTerm : (if Disjoint T D then ((b : ℝ)⁻¹) ^ (T \ S).card else 0) = 1 := by
        simp [hTDisj, hTSdiff]
      rw [← hTerm]
      refine Finset.single_le_sum (f := fun U : Finset X ↦
        if Disjoint U D then ((b : ℝ)⁻¹) ^ (U \ S).card else 0) (fun U _ ↦ ?_) hT𝒢
      split_ifs
      · exact pow_nonneg hInvNonneg _
      · exact le_rfl
    linarith
  · intro S D hPot _ Q hSub hQCard
    have hSumPot : ∑ q ∈ Q, erdosSelfridgePotential b 𝒢 (insert q S) (D ∪ Q.erase q) ≤
        (b : ℝ) * erdosSelfridgePotential b 𝒢 S D := by
      simp only [erdosSelfridgePotential]
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_le_sum fun T _ ↦ erdosSelfridgePotential_term_sum_le hb hSub hQCard
    have hSumLt : ∑ q ∈ Q, erdosSelfridgePotential b 𝒢 (insert q S) (D ∪ Q.erase q) < (b : ℝ) :=
      hSumPot.trans_lt (by nlinarith)
    by_contra hAll
    push Not at hAll
    have hGe : (b : ℝ) ≤ ∑ q ∈ Q, erdosSelfridgePotential b 𝒢 (insert q S) (D ∪ Q.erase q) := by
      calc (b : ℝ) = ∑ _q ∈ Q, (1 : ℝ) := by simp [hQCard]
        _ ≤ ∑ q ∈ Q, erdosSelfridgePotential b 𝒢 (insert q S) (D ∪ Q.erase q) :=
          Finset.sum_le_sum hAll
    linarith

/-- Contrapositive of the Erdős–Selfridge criterion: if $\mathcal{F} \subseteq \langle \mathcal{G}
\rangle$ and $\sum_{T \in \mathcal{G}} b^{-|T|} < 1$ with $b \ge 1$, then Picker cannot win at
bias $b$. -/
theorem not_pickerWins_of_cover_sum_lt_one {b : ℕ} (hb : 1 ≤ b) {ℱ : Set (Finset X)}
    {𝒢 : Finset (Finset X)} (hCov : ℱ ⊆ BooleanFunction.upperClosureFamily 𝒢)
    (hSum : (∑ T ∈ 𝒢, ((b : ℝ)⁻¹) ^ T.card) < 1) : ¬ PickerWins b ℱ :=
  (chooserWins_iff_not_pickerWins (by omega) ℱ).mp
    (chooserWins_of_cover_sum_lt_one hb hCov hSum)

/-- **Expectation-threshold upper bound**: for every nontrivial upper set $\mathcal{F}$, the
Picker–Chooser threshold bias is strictly smaller than the reciprocal of the integral expectation
threshold, $b(\mathcal{F}) < q(\mathcal{F})^{-1}$. -/
theorem pickerBiasThreshold_lt_inv_expectationThreshold {ℱ : Set (Finset X)}
    (hℱ : BooleanFunction.IsNontrivialUpperSet ℱ) :
    (pickerBiasThreshold ℱ : ℝ) < (BooleanFunction.expectationThreshold ℱ)⁻¹ := by
  have hqPos : 0 < BooleanFunction.expectationThreshold ℱ :=
    BooleanFunction.expectationThreshold_pos hℱ
  have hbGe : 1 ≤ pickerBiasThreshold ℱ := one_le_pickerBiasThreshold hℱ
  have hbPos : (0 : ℝ) < (pickerBiasThreshold ℱ : ℝ) := by exact_mod_cast hbGe
  by_contra hNot
  push Not at hNot
  have hInvLe : ((pickerBiasThreshold ℱ : ℝ))⁻¹ ≤ BooleanFunction.expectationThreshold ℱ := by
    have h := inv_anti₀ (inv_pos.mpr hqPos) hNot
    rwa [inv_inv] at h
  have hInvIcc : ((pickerBiasThreshold ℱ : ℝ))⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr hbPos.le, inv_le_one_of_one_le₀ (by exact_mod_cast hbGe)⟩
  have hPSmall : BooleanFunction.IsPSmall ((pickerBiasThreshold ℱ : ℝ))⁻¹ ℱ :=
    (BooleanFunction.isPSmall_iff_le_expectationThreshold hℱ hInvIcc).mpr hInvLe
  obtain ⟨𝒢, hCov, hSum⟩ := hPSmall
  have hSumLt : (∑ T ∈ 𝒢, ((pickerBiasThreshold ℱ : ℝ)⁻¹) ^ T.card) < 1 := by linarith
  exact not_pickerWins_of_cover_sum_lt_one hbGe hCov hSumLt (pickerWins_pickerBiasThreshold hℱ)

/-! ### Exact Evaluations and Nontriviality Witnesses -/

/-- Exact threshold bias of a nonempty hitting family $\mathcal{H}_T$:
$b(\mathcal{H}_T) = |T|$. -/
theorem pickerBiasThreshold_hittingFamily {T : Finset X} (hT : T.Nonempty) :
    pickerBiasThreshold (BooleanFunction.hittingFamily T) = T.card := by
  classical
  have hNontriv : BooleanFunction.IsNontrivialUpperSet (BooleanFunction.hittingFamily T) :=
    BooleanFunction.isNontrivialUpperSet_hittingFamily hT
  have hWin : PickerWins T.card (BooleanFunction.hittingFamily T) := by
    rw [pickerWins_def]
    refine PickerWinsFrom.step hT.card_pos (by simp) rfl fun q hq ↦ ?_
    exact PickerWinsFrom.of_mem hT.card_pos (BooleanFunction.isUpperSet_hittingFamily T)
      ⟨q, hq, Finset.mem_insert_self q ∅⟩
  refine le_antisymm ?_ (le_pickerBiasThreshold_of_pickerWins hNontriv.empty_notMem hWin)
  by_contra hGt
  push Not at hGt
  have hWinSucc : PickerWins (T.card + 1) (BooleanFunction.hittingFamily T) :=
    (pickerWins_iff_le_pickerBiasThreshold hNontriv (by omega)).mpr (by omega)
  refine not_pickerWins_of_cover_sum_lt_one (b := T.card + 1) (by omega)
    (𝒢 := T.image (fun t ↦ ({t} : Finset X))) ?_ ?_ hWinSucc
  · intro A ⟨t, htT, htA⟩
    exact ⟨{t}, Finset.mem_image_of_mem _ htT, Finset.singleton_subset_iff.mpr htA⟩
  · rw [Finset.sum_image (fun _ _ _ _ hEq ↦ Finset.singleton_injective hEq)]
    simp only [Finset.card_singleton, pow_one, Finset.sum_const, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    have hPos : (0 : ℝ) < (T.card : ℝ) + 1 := by positivity
    rw [← div_eq_mul_inv, div_lt_one hPos]
    linarith

/-- Exact threshold bias of the full hitting family $\mathcal{H}_X$ on a nonempty ground type:
$b(\mathcal{H}_X) = |X|$. -/
theorem pickerBiasThreshold_hittingFamily_univ [Nonempty X] :
    pickerBiasThreshold (BooleanFunction.hittingFamily (Finset.univ : Finset X)) =
      Fintype.card X := by
  simpa using pickerBiasThreshold_hittingFamily (T := (Finset.univ : Finset X)) Finset.univ_nonempty

/-- Exact threshold bias of a nonempty principal upper set $\mathcal{U}_S$:
$b(\mathcal{U}_S) = 1$. -/
theorem pickerBiasThreshold_principalUpper {S : Finset X} (hS : S.Nonempty) :
    pickerBiasThreshold (BooleanFunction.principalUpper S) = 1 := by
  have hNontriv : BooleanFunction.IsNontrivialUpperSet (BooleanFunction.principalUpper S) :=
    BooleanFunction.isNontrivialUpperSet_principalUpper hS
  refine le_antisymm ?_ (one_le_pickerBiasThreshold hNontriv)
  by_contra hGt
  push Not at hGt
  have hWin2 : PickerWins 2 (BooleanFunction.principalUpper S) :=
    (pickerWins_iff_le_pickerBiasThreshold hNontriv (by omega)).mpr (by omega)
  refine not_pickerWins_of_cover_sum_lt_one (b := 2) (by omega) (𝒢 := {S}) ?_ ?_ hWin2
  · intro A hA; exact ⟨S, Finset.mem_singleton_self S, hA⟩
  · rw [Finset.sum_singleton]
    have hLe : ((2 : ℝ)⁻¹) ^ S.card ≤ ((2 : ℝ)⁻¹) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hS.card_pos
    norm_num at hLe ⊢
    linarith

/-- Exact threshold bias of a dictator family $\{A \mid x \in A\}$: $b(\mathcal{U}_{\{x\}}) = 1$. -/
theorem pickerBiasThreshold_dictator (x : X) :
    pickerBiasThreshold (BooleanFunction.principalUpper ({x} : Finset X)) = 1 :=
  pickerBiasThreshold_principalUpper (Finset.singleton_nonempty x)

/-- Positive non-vacuity witness for `Combinatorics.PickerWins` on `Fin 2`. -/
lemma exists_pickerWins_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)),
      BooleanFunction.IsNontrivialUpperSet ℱ ∧ PickerWins 2 ℱ := by
  refine ⟨BooleanFunction.hittingFamily (Finset.univ : Finset (Fin 2)),
    BooleanFunction.isNontrivialUpperSet_hittingFamily Finset.univ_nonempty, ?_⟩
  have hTh := pickerBiasThreshold_hittingFamily_univ (X := Fin 2)
  rw [Fintype.card_fin] at hTh
  exact (pickerWins_iff_le_pickerBiasThreshold
    (BooleanFunction.isNontrivialUpperSet_hittingFamily Finset.univ_nonempty) (by omega)).mpr
    hTh.ge

/-- Negative separation witness for `Combinatorics.PickerWins` on `Fin 2`. -/
lemma exists_not_pickerWins_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)),
      BooleanFunction.IsNontrivialUpperSet ℱ ∧ ¬ PickerWins 2 ℱ := by
  refine ⟨BooleanFunction.principalUpper ({(0 : Fin 2)} : Finset (Fin 2)),
    BooleanFunction.isNontrivialUpperSet_principalUpper (Finset.singleton_nonempty 0), ?_⟩
  rw [pickerWins_iff_le_pickerBiasThreshold
    (BooleanFunction.isNontrivialUpperSet_principalUpper (Finset.singleton_nonempty 0)) (by omega),
    pickerBiasThreshold_dictator]
  omega

/-- Positive non-vacuity witness for `Combinatorics.ChooserWins` on `Fin 2`. -/
lemma exists_chooserWins_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)),
      BooleanFunction.IsNontrivialUpperSet ℱ ∧ ChooserWins 2 ℱ := by
  obtain ⟨ℱ, hℱ, hNotP⟩ := exists_not_pickerWins_fin_two
  exact ⟨ℱ, hℱ, (chooserWins_iff_not_pickerWins (by omega) ℱ).mpr hNotP⟩

/-- Negative separation witness for `Combinatorics.ChooserWins` on `Fin 2`. -/
lemma exists_not_chooserWins_fin_two :
    ∃ ℱ : Set (Finset (Fin 2)),
      BooleanFunction.IsNontrivialUpperSet ℱ ∧ ¬ ChooserWins 2 ℱ := by
  obtain ⟨ℱ, hℱ, hP⟩ := exists_pickerWins_fin_two
  exact ⟨ℱ, hℱ, (pickerWins_iff_not_chooserWins (by omega) ℱ).mp hP⟩

end GameMechanics

end Combinatorics
