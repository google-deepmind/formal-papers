module

public import PaperLib.Analysis.Convex.Majorization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sequential ABCD Stratification and Remainder Threshold Rescaling

Combinatorial and order-theoretic foundations for four-tier priority stratification (`A`, `B`, `C`,
`D`) by cumulative weight shares and two-stage remainder threshold rescaling under boundary
straddling:

1. **Four-tier priority order (`Optimization.AbcdTier`)**: inductive four-element tier label
   `tierA < tierB < tierC < tierD` equipped with `DecidableEq`, `Repr`, `Fintype`, and
   `LinearOrder` pulled back along `AbcdTier.rank : AbcdTier → Fin 4`.
2. **Cumulative prefix weight shares (`Optimization.prefixShare`)**: normalized partial sums
   `TauCeti.prefixSum k w / ∑ i, w i` (evaluating to `0` when total weight vanishes), with
   boundary, `[0, 1]`-range, monotonicity, and strict-increment API lemmas.
3. **Sequential priority classification (`Optimization.abcdClassify`)**: threshold cascade handling
   exact threshold ties, zero-weight ties, and multi-threshold jumps; exact interval
   characterizations; initial-item membership; index monotonicity; realized Tier-A share bound
   `Optimization.tierA_share_ge`; and equivalence with unguarded interval and inclusive-share
   piecewise rules on tie-free and non-straddling weights.
4. **Two-stage remainder threshold rescaling (`Optimization.rescaledThreshold`,
   `Optimization.remainderShare`)**: rescaled cutoff `(t - ta) / (1 - ta)`, exact agreement when
   `prefixShare w k = ta`, exact discrepancy identity `Optimization.rescaledThreshold_sub_realized`,
   general remainder-share shift equivalence `Optimization.remainderShare_le_iff_rescaled_shift`,
   and borderline `B`/`C` classification shifts induced by boundary straddling.

## Main declarations

- **Four-tier labels and order**: `Optimization.AbcdTier`, `Optimization.AbcdTier.rank`,
  `Optimization.AbcdTier.rank_def`, `Optimization.AbcdTier.rank_tierA`,
  `Optimization.AbcdTier.rank_tierB`, `Optimization.AbcdTier.rank_tierC`,
  `Optimization.AbcdTier.rank_tierD`, `Optimization.AbcdTier.ofRank`,
  `Optimization.AbcdTier.ofRank_def`, `Optimization.AbcdTier.ofRank_zero`,
  `Optimization.AbcdTier.ofRank_one`, `Optimization.AbcdTier.ofRank_two`,
  `Optimization.AbcdTier.ofRank_three`, `Optimization.AbcdTier.ofRank_rank`,
  `Optimization.AbcdTier.rank_ofRank`, `Optimization.AbcdTier.rank_injective`,
  `Optimization.AbcdTier.equivFinFour`, `Optimization.AbcdTier.equivFinFour_def`,
  `Optimization.AbcdTier.equivFinFour_apply`, `Optimization.AbcdTier.equivFinFour_symm_apply`,
  `Optimization.AbcdTier.instFintype`, `Optimization.AbcdTier.card_abcdTier`,
  `Optimization.AbcdTier.instLinearOrder`, `Optimization.AbcdTier.le_iff_rank_le`,
  `Optimization.AbcdTier.lt_iff_rank_lt`, `Optimization.AbcdTier.tierA_lt_tierB`,
  `Optimization.AbcdTier.tierB_lt_tierC`, `Optimization.AbcdTier.tierC_lt_tierD`,
  `Optimization.AbcdTier.tierA_lt_tierC`, `Optimization.AbcdTier.tierA_lt_tierD`,
  `Optimization.AbcdTier.tierB_lt_tierD`, `Optimization.AbcdTier.tierA_le`,
  `Optimization.AbcdTier.le_tierD`.
- **Cumulative prefix shares**: `Optimization.prefixShare`, `Optimization.prefixShare_def`,
  `Optimization.prefixShare_zero`, `Optimization.prefixShare_of_sum_eq_zero`,
  `Optimization.prefixShare_of_le`, `Optimization.prefixShare_nonneg`,
  `Optimization.prefixShare_le_one`, `Optimization.prefixShare_mono`,
  `Optimization.prefixShare_lt_succ_of_pos`, `Optimization.prefixShare_succ`,
  `Optimization.prefixShare_min`, `Optimization.prefixShare_le_iff_prefixSum_le`,
  `Optimization.prefixShare_lt_iff_prefixSum_lt`.
- **Sequential priority classification**: `Optimization.abcdClassify`,
  `Optimization.abcdClassify_def`, `Optimization.abcdClassify_eq_tierA_iff`,
  `Optimization.abcdClassify_eq_tierB_iff`, `Optimization.abcdClassify_eq_tierC_iff_max`,
  `Optimization.abcdClassify_eq_tierC_iff`, `Optimization.abcdClassify_eq_tierD_iff_max`,
  `Optimization.abcdClassify_eq_tierD_iff`, `Optimization.abcdClassify_eq_tierA_of_val_zero`,
  `Optimization.abcdClassify_zero_eq_tierA`, `Optimization.abcdClassify_mono`,
  `Optimization.tierA_filter_eq_filter_lt`, `Optimization.sum_tierA_eq_prefixSum`,
  `Optimization.tierA_share_eq_prefixShare`, `Optimization.tierA_share_ge_of_cutoff`,
  `Optimization.tierA_share_ge`, `Optimization.sum_tierA_div_sum_ge`,
  `Optimization.abcdClassify_eq_unguarded_intervals`,
  `Optimization.abcdClassify_eq_open_intervals_of_tieFree`,
  `Optimization.abcdClassify_eq_inclusive_of_no_straddle`.
- **Remainder threshold rescaling and straddling**: `Optimization.rescaledThreshold`,
  `Optimization.rescaledThreshold_def`, `Optimization.rescaledThreshold_zero`,
  `Optimization.rescaledThreshold_self`, `Optimization.rescaledThreshold_one`,
  `Optimization.rescaledThreshold_mono`, `Optimization.rescaledThreshold_strictMono`,
  `Optimization.rescaledThreshold_mem_Icc`, `Optimization.remainderShare`,
  `Optimization.remainderShare_def`, `Optimization.remainderShare_eq_div_sub`,
  `Optimization.prefixRemainderShare_eq_rescaledThreshold`,
  `Optimization.prefixRemainderShare_eq_of_prefixShare_eq`,
  `Optimization.rescaledThreshold_sub_realized`, `Optimization.rescaledThreshold_realized_lt_of_lt`,
  `Optimization.remainderShare_le_iff_rescaled_shift`,
  `Optimization.remainderShare_lt_iff_rescaled_shift`,
  `Optimization.borderline_tierB_shift_of_straddle`,
  `Optimization.exists_straddle_borderline_shift`.

## Formalization notes

None.

## References

* Vikram Govindan, Wei Xie, *On the Stratification of Product Portfolios*, arXiv:2106.02917
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Optimization

/-! ### 1. Four-tier priority labels (`AbcdTier`) -/

/-- Four-tier Pareto / ABCD stratification label ordered from highest priority (`tierA`) to lowest
priority (`tierD`). -/
inductive AbcdTier : Type
  /-- Highest priority tier (`A`). -/
  | tierA : AbcdTier
  /-- Second priority tier (`B`). -/
  | tierB : AbcdTier
  /-- Third priority tier (`C`). -/
  | tierC : AbcdTier
  /-- Lowest priority tier (`D`). -/
  | tierD : AbcdTier
  deriving DecidableEq, Repr

namespace AbcdTier

/-- Canonical rank `0, 1, 2, 3` of an `AbcdTier` in `Fin 4`. -/
def rank : AbcdTier → Fin 4
  | .tierA => 0
  | .tierB => 1
  | .tierC => 2
  | .tierD => 3

/-- Definitional formula for `AbcdTier.rank`. -/
theorem rank_def (t : AbcdTier) :
    t.rank = match t with
      | .tierA => 0 | .tierB => 1 | .tierC => 2 | .tierD => 3 := by
  cases t <;> rfl

@[simp] theorem rank_tierA : tierA.rank = 0 := by rfl

@[simp] theorem rank_tierB : tierB.rank = 1 := by rfl

@[simp] theorem rank_tierC : tierC.rank = 2 := by rfl

@[simp] theorem rank_tierD : tierD.rank = 3 := by rfl

/-- Inverse map from `Fin 4` to `AbcdTier`. -/
def ofRank : Fin 4 → AbcdTier
  | ⟨0, _⟩ => .tierA
  | ⟨1, _⟩ => .tierB
  | ⟨2, _⟩ => .tierC
  | ⟨3, _⟩ => .tierD

/-- Definitional formula for `AbcdTier.ofRank`. -/
theorem ofRank_def (i : Fin 4) :
    ofRank i = match i with
      | ⟨0, _⟩ => .tierA | ⟨1, _⟩ => .tierB | ⟨2, _⟩ => .tierC | ⟨3, _⟩ => .tierD := by
  fin_cases i <;> rfl

@[simp] theorem ofRank_zero : ofRank 0 = .tierA := by rfl

@[simp] theorem ofRank_one : ofRank 1 = .tierB := by rfl

@[simp] theorem ofRank_two : ofRank 2 = .tierC := by rfl

@[simp] theorem ofRank_three : ofRank 3 = .tierD := by rfl

@[simp] theorem ofRank_rank (t : AbcdTier) : ofRank t.rank = t := by cases t <;> rfl

@[simp] theorem rank_ofRank (i : Fin 4) : (ofRank i).rank = i := by fin_cases i <;> rfl

/-- `AbcdTier.rank` is injective. -/
theorem rank_injective : Function.Injective rank :=
  fun _ _ h ↦ by simpa using congrArg ofRank h

/-- Canonical equivalence between `AbcdTier` and `Fin 4`. -/
def equivFinFour : AbcdTier ≃ Fin 4 where
  toFun := rank
  invFun := ofRank
  left_inv := ofRank_rank
  right_inv := rank_ofRank

theorem equivFinFour_def :
    equivFinFour = ⟨rank, ofRank, ofRank_rank, rank_ofRank⟩ := by rfl

@[simp] theorem equivFinFour_apply (t : AbcdTier) : equivFinFour t = t.rank := by rfl

@[simp] theorem equivFinFour_symm_apply (i : Fin 4) : equivFinFour.symm i = ofRank i := by rfl

/-- Finite enumeration of the four ABCD tiers. -/
instance instFintype : Fintype AbcdTier :=
  Fintype.ofEquiv (Fin 4) equivFinFour.symm

@[simp] theorem card_abcdTier : Fintype.card AbcdTier = 4 :=
  Fintype.ofEquiv_card equivFinFour.symm

/-- Linear order on `AbcdTier` pulled back along `AbcdTier.rank : AbcdTier → Fin 4`, ordering
`tierA < tierB < tierC < tierD`. -/
noncomputable instance instLinearOrder : LinearOrder AbcdTier :=
  LinearOrder.lift' rank rank_injective

/-- Order characterization on `AbcdTier` via `AbcdTier.rank`. -/
theorem le_iff_rank_le (a b : AbcdTier) : a ≤ b ↔ a.rank ≤ b.rank := by rfl

/-- Strict order characterization on `AbcdTier` via `AbcdTier.rank`. -/
theorem lt_iff_rank_lt (a b : AbcdTier) : a < b ↔ a.rank < b.rank := by rfl

@[simp] theorem tierA_lt_tierB : tierA < tierB := by decide

@[simp] theorem tierB_lt_tierC : tierB < tierC := by decide

@[simp] theorem tierC_lt_tierD : tierC < tierD := by decide

@[simp] theorem tierA_lt_tierC : tierA < tierC := by decide

@[simp] theorem tierA_lt_tierD : tierA < tierD := by decide

@[simp] theorem tierB_lt_tierD : tierB < tierD := by decide

@[simp] theorem tierA_le (t : AbcdTier) : tierA ≤ t :=
  (le_iff_rank_le tierA t).mpr (Fin.zero_le t.rank)

@[simp] theorem le_tierD (t : AbcdTier) : t ≤ tierD :=
  (le_iff_rank_le t tierD).mpr (Fin.le_last t.rank)

end AbcdTier

/-! ### 2. Cumulative prefix weight shares (`prefixShare`) -/

section PrefixShare

/-- Cumulative weight share `TauCeti.prefixSum k w / ∑ i, w i` of the first `k` coordinates of
`w : Fin n → ℝ` relative to the total weight `∑ i, w i` (`0` when total weight is `0`). -/
noncomputable def prefixShare {n : ℕ} (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  TauCeti.prefixSum k w / ∑ i, w i

/-- Definitional formula for `Optimization.prefixShare`. -/
theorem prefixShare_def {n : ℕ} (w : Fin n → ℝ) (k : ℕ) :
    prefixShare w k = TauCeti.prefixSum k w / ∑ i, w i := by rfl

@[simp]
theorem prefixShare_zero {n : ℕ} (w : Fin n → ℝ) : prefixShare w 0 = 0 := by
  simp [prefixShare_def]

@[simp]
theorem prefixShare_of_sum_eq_zero {n : ℕ} {w : Fin n → ℝ} (hsum : ∑ i, w i = 0) (k : ℕ) :
    prefixShare w k = 0 := by
  simp [prefixShare_def, hsum]

@[simp]
theorem prefixShare_of_le {n : ℕ} {w : Fin n → ℝ} {k : ℕ} (hk : n ≤ k)
    (hsum : ∑ i, w i ≠ 0) : prefixShare w k = 1 := by
  rw [prefixShare_def, TauCeti.prefixSum_of_le hk, div_self hsum]

@[simp]
theorem prefixShare_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (k : ℕ) :
    0 ≤ prefixShare w k := by
  rw [prefixShare_def, TauCeti.prefixSum_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ hw i) (Finset.sum_nonneg fun i _ ↦ hw i)

@[simp]
theorem prefixShare_le_one {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (k : ℕ) :
    prefixShare w k ≤ 1 := by
  rw [prefixShare_def, TauCeti.prefixSum_def]
  exact div_le_one_of_le₀
    (Finset.sum_le_univ_sum_of_nonneg hw) (Finset.sum_nonneg fun i _ ↦ hw i)

@[simp]
theorem prefixShare_mono {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Monotone (prefixShare w) := by
  intro k₁ k₂ hle
  rw [prefixShare_def, prefixShare_def]
  exact div_le_div_of_nonneg_right (TauCeti.monotone_prefixSum hw hle)
    (Finset.sum_nonneg fun i _ ↦ hw i)

@[simp]
theorem prefixShare_lt_succ_of_pos {n : ℕ} {w : Fin n → ℝ} {k : ℕ} (hk : k < n)
    (hw : ∀ i, 0 ≤ w i) (hwk : 0 < w ⟨k, hk⟩) :
    prefixShare w k < prefixShare w (k + 1) := by
  rw [prefixShare_def, prefixShare_def, TauCeti.prefixSum_succ hk]
  have hsum : 0 < ∑ i, w i :=
    lt_of_lt_of_le hwk (Finset.single_le_sum (fun i _ ↦ hw i) (Finset.mem_univ (⟨k, hk⟩ : Fin n)))
  exact div_lt_div_of_pos_right (lt_add_of_pos_right _ hwk) hsum

/-- One-step increment formula for `Optimization.prefixShare`. -/
theorem prefixShare_succ {n : ℕ} {w : Fin n → ℝ} {k : ℕ} (hk : k < n) :
    prefixShare w (k + 1) = prefixShare w k + w ⟨k, hk⟩ / ∑ i, w i := by
  rw [prefixShare_def, prefixShare_def, TauCeti.prefixSum_succ hk, add_div]

/-- Capping the prefix length at `n` leaves `Optimization.prefixShare` unchanged. -/
@[simp]
theorem prefixShare_min {n : ℕ} (w : Fin n → ℝ) (k : ℕ) :
    prefixShare w (min k n) = prefixShare w k := by
  rw [prefixShare_def, prefixShare_def, TauCeti.prefixSum_min]

/-- Comparison `prefixShare w k ≤ t` expressed via `TauCeti.prefixSum` when total weight is
positive. -/
theorem prefixShare_le_iff_prefixSum_le {n : ℕ} {w : Fin n → ℝ} (hsum : 0 < ∑ i, w i)
    (k : ℕ) (t : ℝ) :
    prefixShare w k ≤ t ↔ TauCeti.prefixSum k w ≤ t * ∑ i, w i := by
  rw [prefixShare_def, div_le_iff₀ hsum]

/-- Strict comparison `prefixShare w k < t` expressed via `TauCeti.prefixSum` when total weight is
positive. -/
theorem prefixShare_lt_iff_prefixSum_lt {n : ℕ} {w : Fin n → ℝ} (hsum : 0 < ∑ i, w i)
    (k : ℕ) (t : ℝ) :
    prefixShare w k < t ↔ TauCeti.prefixSum k w < t * ∑ i, w i := by
  rw [prefixShare_def, div_lt_iff₀ hsum]

end PrefixShare

/-! ### 3. Sequential priority ABCD classification (`abcdClassify`) -/

section AbcdClassify

/-- Sequential priority ABCD classification of item `i : Fin n` under weight vector
`w : Fin n → ℝ` and cumulative share cutoffs `ta, tb, tc : ℝ`. Assigns the earliest tier whose
threshold strictly exceeds the preceding cumulative share `prefixShare w i`. -/
noncomputable def abcdClassify {n : ℕ} (w : Fin n → ℝ) (ta tb tc : ℝ) (i : Fin n) : AbcdTier :=
  if prefixShare w i < ta then .tierA
  else if prefixShare w i < tb then .tierB
  else if prefixShare w i < tc then .tierC
  else .tierD

/-- Definitional formula for `Optimization.abcdClassify`. -/
theorem abcdClassify_def {n : ℕ} (w : Fin n → ℝ) (ta tb tc : ℝ) (i : Fin n) :
    abcdClassify w ta tb tc i =
      if prefixShare w i < ta then .tierA
      else if prefixShare w i < tb then .tierB
      else if prefixShare w i < tc then .tierC
      else .tierD := by rfl

/-- Characterization of `AbcdTier.tierA` assignment in `Optimization.abcdClassify`. -/
@[simp]
theorem abcdClassify_eq_tierA_iff {n : ℕ} (w : Fin n → ℝ) (ta tb tc : ℝ) (i : Fin n) :
    abcdClassify w ta tb tc i = .tierA ↔ prefixShare w i < ta := by
  rw [abcdClassify_def]
  split_ifs with h1 h2 h3 <;> simp [*]

/-- Characterization of `AbcdTier.tierB` assignment in `Optimization.abcdClassify`. -/
@[simp]
theorem abcdClassify_eq_tierB_iff {n : ℕ} (w : Fin n → ℝ) (ta tb tc : ℝ) (i : Fin n) :
    abcdClassify w ta tb tc i = .tierB ↔ ta ≤ prefixShare w i ∧ prefixShare w i < tb := by
  rw [abcdClassify_def]
  split_ifs with h1 h2 h3 <;> simp [*, not_lt.mp]

/-- General threshold-order-free characterization of `AbcdTier.tierC` assignment in
`Optimization.abcdClassify`. -/
theorem abcdClassify_eq_tierC_iff_max {n : ℕ} (w : Fin n → ℝ) (ta tb tc : ℝ) (i : Fin n) :
    abcdClassify w ta tb tc i = .tierC ↔ max ta tb ≤ prefixShare w i ∧ prefixShare w i < tc := by
  rw [abcdClassify_def, max_le_iff]
  split_ifs with h1 h2 h3
  · exact ⟨fun h ↦ (nomatch h), fun ⟨⟨hta, _⟩, _⟩ ↦ absurd hta (not_le_of_gt h1)⟩
  · exact ⟨fun h ↦ (nomatch h), fun ⟨⟨_, htb⟩, _⟩ ↦ absurd htb (not_le_of_gt h2)⟩
  · simp [not_lt.mp h1, not_lt.mp h2, h3]
  · simp [h3]

/-- Interval characterization of `AbcdTier.tierC` assignment when `ta ≤ tb`. -/
theorem abcdClassify_eq_tierC_iff {n : ℕ} (w : Fin n → ℝ) {ta tb : ℝ} (htab : ta ≤ tb)
    (tc : ℝ) (i : Fin n) :
    abcdClassify w ta tb tc i = .tierC ↔ tb ≤ prefixShare w i ∧ prefixShare w i < tc := by
  rw [abcdClassify_eq_tierC_iff_max, max_eq_right htab]

/-- General threshold-order-free characterization of `AbcdTier.tierD` assignment in
`Optimization.abcdClassify`. -/
theorem abcdClassify_eq_tierD_iff_max {n : ℕ} (w : Fin n → ℝ) (ta tb tc : ℝ) (i : Fin n) :
    abcdClassify w ta tb tc i = .tierD ↔ max (max ta tb) tc ≤ prefixShare w i := by
  rw [abcdClassify_def, max_le_iff, max_le_iff]
  split_ifs with h1 h2 h3
  · exact ⟨fun h ↦ (nomatch h), fun ⟨⟨hta, _⟩, _⟩ ↦ absurd hta (not_le_of_gt h1)⟩
  · exact ⟨fun h ↦ (nomatch h), fun ⟨⟨_, htb⟩, _⟩ ↦ absurd htb (not_le_of_gt h2)⟩
  · exact ⟨fun h ↦ (nomatch h), fun ⟨_, htc⟩ ↦ absurd htc (not_le_of_gt h3)⟩
  · simp [not_lt.mp h1, not_lt.mp h2, not_lt.mp h3]

/-- Tail characterization of `AbcdTier.tierD` assignment when `ta ≤ tb ≤ tc`. -/
theorem abcdClassify_eq_tierD_iff {n : ℕ} (w : Fin n → ℝ) {ta tb tc : ℝ}
    (htab : ta ≤ tb) (htbc : tb ≤ tc) (i : Fin n) :
    abcdClassify w ta tb tc i = .tierD ↔ tc ≤ prefixShare w i := by
  rw [abcdClassify_eq_tierD_iff_max, max_eq_right htab, max_eq_right htbc]

/-- Any index `i : Fin n` with `(i : ℕ) = 0` is placed in `AbcdTier.tierA` whenever `0 < ta`. -/
theorem abcdClassify_eq_tierA_of_val_zero {n : ℕ} (w : Fin n → ℝ) {ta : ℝ} (hta : 0 < ta)
    (tb tc : ℝ) {i : Fin n} (hi : (i : ℕ) = 0) :
    abcdClassify w ta tb tc i = .tierA := by
  rw [abcdClassify_eq_tierA_iff, hi, prefixShare_zero]
  exact hta

/-- On a nonempty finite domain (`[NeZero n]`), item `0` is always classified into `AbcdTier.tierA`
whenever `0 < ta`, regardless of how large `w 0` is. -/
@[simp]
theorem abcdClassify_zero_eq_tierA {n : ℕ} [NeZero n] (w : Fin n → ℝ) {ta : ℝ}
    (hta : 0 < ta) (tb tc : ℝ) :
    abcdClassify w ta tb tc 0 = .tierA :=
  abcdClassify_eq_tierA_of_val_zero w hta tb tc (by simp)

/-- Sequential ABCD classification is monotone in the item index `i : Fin n` for any nonnegative
weight vector `w` and arbitrary thresholds `ta, tb, tc`. -/
theorem abcdClassify_mono {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (ta tb tc : ℝ) :
    Monotone (abcdClassify w ta tb tc) := by
  intro i j hij
  have hs : prefixShare w i ≤ prefixShare w j := prefixShare_mono hw (Fin.le_def.mp hij)
  rw [abcdClassify_def, abcdClassify_def]
  split_ifs <;> first
    | exact le_rfl
    | exact AbcdTier.tierA_le _
    | exact AbcdTier.le_tierD _
    | exact (AbcdTier.le_iff_rank_le _ _).mpr (by decide)
    | linarith

private lemma card_fin_filter_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k).card = k := by
  have hmap : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hmap, Finset.card_map, Finset.card_fin]

/-- The set of `AbcdTier.tierA` items forms a downward-closed prefix `{i : Fin n | i < k}` of
length `k = #{i | abcdClassify w ta tb tc i = .tierA}`. -/
theorem tierA_filter_eq_filter_lt {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ta tb tc : ℝ) :
    Finset.univ.filter (fun i : Fin n ↦ abcdClassify w ta tb tc i = .tierA) =
      Finset.univ.filter (fun i : Fin n ↦
        (i : ℕ) < (Finset.univ.filter (fun j : Fin n ↦
          abcdClassify w ta tb tc j = .tierA)).card) := by
  set A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ abcdClassify w ta tb tc i = .tierA
  set k : ℕ := A.card
  have hk_le : k ≤ n := by simpa [k] using Finset.card_le_univ A
  have hsub : A ⊆ Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    by_contra hnot
    have hkj : k ≤ (j : ℕ) := Nat.not_lt.mp hnot
    have hk_lt : k < n := hkj.trans_lt j.isLt
    have hsub1 : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k + 1) ⊆ A := by
      intro i hi
      have hik : (i : ℕ) < k + 1 := (Finset.mem_filter.mp hi).2
      have hmono := abcdClassify_mono hw ta tb tc (Fin.le_def.mpr (by omega : (i : ℕ) ≤ j))
      rw [(Finset.mem_filter.mp hj).2] at hmono
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_antisymm hmono (AbcdTier.tierA_le _)⟩
    have hcard1 := (card_fin_filter_lt (n := n) (k := k + 1) hk_lt).symm.trans_le
      (Finset.card_le_card hsub1)
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_fin_filter_lt hk_le])

/-- The total weight of `AbcdTier.tierA` items equals `TauCeti.prefixSum k w` where `k` is the
number of `AbcdTier.tierA` items. -/
theorem sum_tierA_eq_prefixSum {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (ta tb tc : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ abcdClassify w ta tb tc i = .tierA), w i =
      TauCeti.prefixSum
        (Finset.univ.filter (fun i : Fin n ↦ abcdClassify w ta tb tc i = .tierA)).card w := by
  have hfilt := tierA_filter_eq_filter_lt hw ta tb tc
  conv_lhs => rw [hfilt]
  rw [TauCeti.prefixSum_def]

/-- The realized weight share of `AbcdTier.tierA` items equals `prefixShare w k` where `k` is the
number of `AbcdTier.tierA` items. -/
theorem tierA_share_eq_prefixShare {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ta tb tc : ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ abcdClassify w ta tb tc i = .tierA), w i) /
        ∑ i, w i =
      prefixShare w
        (Finset.univ.filter (fun i : Fin n ↦ abcdClassify w ta tb tc i = .tierA)).card := by
  rw [sum_tierA_eq_prefixSum hw ta tb tc, prefixShare_def]

/-- Realized Tier-A cumulative share guarantee for an arbitrary prefix cutoff `k`: if
`i < k ↔ abcdClassify w ta tb tc i = .tierA`, `ta ≤ 1`, and `0 < ∑ i, w i`, then
`ta ≤ prefixShare w k`. -/
theorem tierA_share_ge_of_cutoff {n : ℕ} (w : Fin n → ℝ) {ta : ℝ} (tb tc : ℝ) {k : ℕ}
    (hsum : 0 < ∑ i, w i) (hta : ta ≤ 1)
    (hk : ∀ i : Fin n, (i : ℕ) < k ↔ abcdClassify w ta tb tc i = .tierA) :
    ta ≤ prefixShare w k := by
  rcases le_or_gt n k with hnk | hkn
  · rw [prefixShare_of_le hnk hsum.ne']; exact hta
  · have hnot : ¬ (abcdClassify w ta tb tc ⟨k, hkn⟩ = .tierA) := by
      rw [← hk ⟨k, hkn⟩]; exact Nat.lt_irrefl k
    rw [abcdClassify_eq_tierA_iff] at hnot
    exact not_lt.mp hnot

/-- **Realized Tier-A cumulative share bound**: for any nonnegative weight tuple `w` with positive
total weight `0 < ∑ i, w i` and threshold `ta ≤ 1` (in particular `0 < ta ≤ 1`, where item `0`
ensures `k ≥ 1`), the realized Tier-A cumulative weight share `prefixShare w k` is at least `ta`.
-/
theorem tierA_share_ge {n : ℕ} (w : Fin n → ℝ) {ta : ℝ} (tb tc : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : 0 < ∑ i, w i) (hta : ta ≤ 1) :
    ta ≤ prefixShare w
      (Finset.univ.filter (fun i : Fin n ↦ abcdClassify w ta tb tc i = .tierA)).card := by
  refine tierA_share_ge_of_cutoff w tb tc hsum hta fun i ↦ ?_
  have hmem := Finset.ext_iff.mp (tierA_filter_eq_filter_lt hw ta tb tc) i
  simpa [Finset.mem_filter, Finset.mem_univ, true_and, iff_comm] using hmem

/-- The realized weight share of the filtered Tier-A item set is at least `ta`. -/
theorem sum_tierA_div_sum_ge {n : ℕ} (w : Fin n → ℝ) {ta : ℝ} (tb tc : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : 0 < ∑ i, w i) (hta : ta ≤ 1) :
    ta ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ abcdClassify w ta tb tc i = .tierA), w i) /
      ∑ i, w i := by
  rw [tierA_share_eq_prefixShare hw ta tb tc]
  exact tierA_share_ge w tb tc hw hsum hta

/-- Equivalence between `Optimization.abcdClassify` and unguarded half-open interval membership
`[0, ta)`, `[ta, tb)`, `[tb, tc)`, `[tc, ∞)` when weights are nonnegative and `ta ≤ tb ≤ tc`. -/
theorem abcdClassify_eq_unguarded_intervals {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j)
    {ta tb tc : ℝ} (htab : ta ≤ tb) (htbc : tb ≤ tc) (i : Fin n) :
    (abcdClassify w ta tb tc i = .tierA ↔ prefixShare w i ∈ Set.Ico 0 ta) ∧
    (abcdClassify w ta tb tc i = .tierB ↔ prefixShare w i ∈ Set.Ico ta tb) ∧
    (abcdClassify w ta tb tc i = .tierC ↔ prefixShare w i ∈ Set.Ico tb tc) ∧
    (abcdClassify w ta tb tc i = .tierD ↔ prefixShare w i ∈ Set.Ici tc) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abcdClassify_eq_tierA_iff, Set.mem_Ico]
    exact ⟨fun h ↦ ⟨prefixShare_nonneg hw i, h⟩, fun h ↦ h.2⟩
  · rw [abcdClassify_eq_tierB_iff, Set.mem_Ico]
  · rw [abcdClassify_eq_tierC_iff w htab, Set.mem_Ico]
  · rw [abcdClassify_eq_tierD_iff w htab htbc, Set.mem_Ici]

/-- On tie-free weights where no cumulative share lands on `ta`, `tb`, or `tc`,
`Optimization.abcdClassify` is characterized by mutually disjoint strict open-interval conditions.
-/
theorem abcdClassify_eq_open_intervals_of_tieFree {n : ℕ} (w : Fin n → ℝ)
    {ta tb tc : ℝ} (htab : ta ≤ tb) (htbc : tb ≤ tc) {i : Fin n}
    (htieA : prefixShare w i ≠ ta) (htieB : prefixShare w i ≠ tb)
    (htieC : prefixShare w i ≠ tc) :
    (abcdClassify w ta tb tc i = .tierA ↔ prefixShare w i < ta) ∧
    (abcdClassify w ta tb tc i = .tierB ↔ ta < prefixShare w i ∧ prefixShare w i < tb) ∧
    (abcdClassify w ta tb tc i = .tierC ↔ tb < prefixShare w i ∧ prefixShare w i < tc) ∧
    (abcdClassify w ta tb tc i = .tierD ↔ tc < prefixShare w i) := by
  have hA : ta ≤ prefixShare w i ↔ ta < prefixShare w i :=
    ⟨fun h ↦ lt_of_le_of_ne h htieA.symm, le_of_lt⟩
  have hB : tb ≤ prefixShare w i ↔ tb < prefixShare w i :=
    ⟨fun h ↦ lt_of_le_of_ne h htieB.symm, le_of_lt⟩
  have hC : tc ≤ prefixShare w i ↔ tc < prefixShare w i :=
    ⟨fun h ↦ lt_of_le_of_ne h htieC.symm, le_of_lt⟩
  exact ⟨abcdClassify_eq_tierA_iff w ta tb tc i, by rw [abcdClassify_eq_tierB_iff, hA],
    by rw [abcdClassify_eq_tierC_iff w htab, hB], by rw [abcdClassify_eq_tierD_iff w htab htbc, hC]⟩

/-- On positive weights where item `i` does not straddle any threshold (`¬ (prefixShare w i < t ∧
t < prefixShare w (i + 1))` for `t ∈ {ta, tb, tc}`), sequential priority classification agrees
with the inclusive-share piecewise intervals `(-∞, ta]`, `(ta, tb]`, `(tb, tc]`, `(tc, ∞)`. -/
theorem abcdClassify_eq_inclusive_of_no_straddle {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ j, 0 ≤ w j) {ta tb tc : ℝ} (htab : ta ≤ tb) (htbc : tb ≤ tc)
    (i : Fin n) (hwi : 0 < w i)
    (hns : ∀ t ∈ ({ta, tb, tc} : Finset ℝ),
      ¬ (prefixShare w i < t ∧ t < prefixShare w (i + 1))) :
    (abcdClassify w ta tb tc i = .tierA ↔ prefixShare w (i + 1) ≤ ta) ∧
    (abcdClassify w ta tb tc i = .tierB ↔
      ta < prefixShare w (i + 1) ∧ prefixShare w (i + 1) ≤ tb) ∧
    (abcdClassify w ta tb tc i = .tierC ↔
      tb < prefixShare w (i + 1) ∧ prefixShare w (i + 1) ≤ tc) ∧
    (abcdClassify w ta tb tc i = .tierD ↔ tc < prefixShare w (i + 1)) := by
  have hlt : prefixShare w i < prefixShare w (i + 1) :=
    prefixShare_lt_succ_of_pos i.isLt hw hwi
  have hbridge : ∀ t ∈ ({ta, tb, tc} : Finset ℝ),
      prefixShare w i < t ↔ prefixShare w (i + 1) ≤ t := fun t ht ↦
    ⟨fun h1 ↦ not_lt.mp fun h2 ↦ hns t ht ⟨h1, h2⟩, fun h1 ↦ hlt.trans_le h1⟩
  have hA := hbridge ta (by simp)
  have hB := hbridge tb (by simp)
  have hC := hbridge tc (by simp)
  exact ⟨by rw [abcdClassify_eq_tierA_iff, hA],
    by rw [abcdClassify_eq_tierB_iff, ← not_lt, hA, not_le, hB],
    by rw [abcdClassify_eq_tierC_iff w htab, ← not_lt, hB, not_le, hC],
    by rw [abcdClassify_eq_tierD_iff w htab htbc, ← not_lt, hC, not_le]⟩

end AbcdClassify

/-! ### 4. Two-stage remainder threshold rescaling and boundary straddling -/

section RemainderRescaling

/-- Rescaled remainder threshold `(t - ta) / (1 - ta)` for second-stage classification after
removing a Tier-A share `ta`. -/
noncomputable def rescaledThreshold (ta t : ℝ) : ℝ :=
  (t - ta) / (1 - ta)

/-- Definitional formula for `Optimization.rescaledThreshold`. -/
theorem rescaledThreshold_def (ta t : ℝ) :
    rescaledThreshold ta t = (t - ta) / (1 - ta) := by rfl

@[simp]
theorem rescaledThreshold_zero (t : ℝ) : rescaledThreshold 0 t = t := by
  simp [rescaledThreshold_def]

@[simp]
theorem rescaledThreshold_self (ta : ℝ) : rescaledThreshold ta ta = 0 := by
  simp [rescaledThreshold_def]

@[simp]
theorem rescaledThreshold_one {ta : ℝ} (hta : ta ≠ 1) : rescaledThreshold ta 1 = 1 := by
  rw [rescaledThreshold_def, div_self (sub_ne_zero.mpr hta.symm)]

/-- `rescaledThreshold ta` is monotone whenever `ta < 1`. -/
theorem rescaledThreshold_mono {ta : ℝ} (hta : ta < 1) : Monotone (rescaledThreshold ta) := by
  intro t₁ t₂ hle
  rw [rescaledThreshold_def, rescaledThreshold_def]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hle ta) (sub_nonneg.mpr hta.le)

/-- `rescaledThreshold ta` is strictly monotone whenever `ta < 1`. -/
theorem rescaledThreshold_strictMono {ta : ℝ} (hta : ta < 1) :
    StrictMono (rescaledThreshold ta) := by
  intro t₁ t₂ hlt
  rw [rescaledThreshold_def, rescaledThreshold_def]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hlt ta) (sub_pos.mpr hta)

/-- When `ta < 1` and `ta ≤ t ≤ 1`, `rescaledThreshold ta t` lies in `[0, 1]`. -/
theorem rescaledThreshold_mem_Icc {ta t : ℝ} (hta : ta < 1) (ht1 : ta ≤ t) (ht2 : t ≤ 1) :
    rescaledThreshold ta t ∈ Set.Icc 0 1 := by
  refine ⟨?_, ?_⟩
  · simpa only [rescaledThreshold_self ta] using rescaledThreshold_mono hta ht1
  · simpa only [rescaledThreshold_one hta.ne] using rescaledThreshold_mono hta ht2

/-- Weight share `(∑ i ∈ R, w i) / ∑ i ∈ Finset.univ \ A, w i` of a remainder subset `R`
relative to the non-Tier-A complement `Finset.univ \ A`. -/
noncomputable def remainderShare {n : ℕ} (w : Fin n → ℝ) (A R : Finset (Fin n)) : ℝ :=
  (∑ i ∈ R, w i) / ∑ i ∈ Finset.univ \ A, w i

/-- Definitional formula for `Optimization.remainderShare`. -/
theorem remainderShare_def {n : ℕ} (w : Fin n → ℝ) (A R : Finset (Fin n)) :
    remainderShare w A R = (∑ i ∈ R, w i) / ∑ i ∈ Finset.univ \ A, w i := by rfl

/-- Remainder share expressed via `∑ i, w i - ∑ i ∈ A, w i`. -/
theorem remainderShare_eq_div_sub {n : ℕ} (w : Fin n → ℝ) (A R : Finset (Fin n)) :
    remainderShare w A R = (∑ i ∈ R, w i) / (∑ i, w i - ∑ i ∈ A, w i) := by
  rw [remainderShare_def, Finset.sum_sdiff_eq_sub (Finset.subset_univ A)]

/-- Exact rescaled-threshold identity on a prefix cutoff `A = {i : Fin n | i < k}` and subsequent
segment `R = {i : Fin n | k ≤ i ∧ i < k + r}`: the remainder share equals
`rescaledThreshold (prefixShare w k) (prefixShare w (k + r))`. -/
theorem prefixRemainderShare_eq_rescaledThreshold {n : ℕ} (w : Fin n → ℝ) (k r : ℕ)
    (hsum : ∑ i, w i ≠ 0) :
    remainderShare w
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k)
        (Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ) ∧ (i : ℕ) < k + r) =
      rescaledThreshold (prefixShare w k) (prefixShare w (k + r)) := by
  set A := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k
  set R := Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ) ∧ (i : ℕ) < k + r
  have hdisj : Disjoint A R := Finset.disjoint_left.mpr fun i hiA hiR ↦ by
    have h1 := (Finset.mem_filter.mp hiA).2
    have h2 := (Finset.mem_filter.mp hiR).2.1
    omega
  have hunion : A ∪ R = Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k + r := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, R]; omega
  have hsumA : ∑ i ∈ A, w i = TauCeti.prefixSum k w := by rw [TauCeti.prefixSum_def]
  have hsumAR : ∑ i ∈ A, w i + ∑ i ∈ R, w i = TauCeti.prefixSum (k + r) w := by
    rw [← Finset.sum_union hdisj, hunion, TauCeti.prefixSum_def]
  have hsumR : ∑ i ∈ R, w i = TauCeti.prefixSum (k + r) w - TauCeti.prefixSum k w := by linarith
  rw [remainderShare_eq_div_sub, hsumA, hsumR, rescaledThreshold_def, prefixShare_def,
    prefixShare_def]
  field_simp

/-- **Exact boundary agreement**: when `prefixShare w k = ta` (with `∑ i, w i ≠ 0`), two-stage
remainder classification against `rescaledThreshold ta t` agrees identically with global prefix
classification against `t`. -/
theorem prefixRemainderShare_eq_of_prefixShare_eq {n : ℕ} (w : Fin n → ℝ) {k : ℕ} {ta : ℝ}
    (r : ℕ) (hsum : ∑ i, w i ≠ 0) (hk : prefixShare w k = ta) :
    remainderShare w
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k)
        (Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ) ∧ (i : ℕ) < k + r) =
      rescaledThreshold ta (prefixShare w (k + r)) := by
  rw [prefixRemainderShare_eq_rescaledThreshold w k r hsum, hk]

/-- **Exact rescaled threshold discrepancy identity**: for any nominal Tier-A threshold `ta ≠ 1`,
realized Tier-A share `sa ≠ 1`, and target threshold `t`,
`rescaledThreshold ta t - rescaledThreshold sa t = (sa - ta) * (1 - t) / ((1 - ta) * (1 - sa))`.
-/
theorem rescaledThreshold_sub_realized (ta sa t : ℝ) (hta : ta ≠ 1) (hsa : sa ≠ 1) :
    rescaledThreshold ta t - rescaledThreshold sa t =
      (sa - ta) * (1 - t) / ((1 - ta) * (1 - sa)) := by
  rw [rescaledThreshold_def, rescaledThreshold_def]
  have h1 : 1 - ta ≠ 0 := sub_ne_zero.mpr hta.symm
  have h2 : 1 - sa ≠ 0 := sub_ne_zero.mpr hsa.symm
  field_simp
  ring

/-- When realized Tier-A share `sa` strictly exceeds nominal `ta` (`ta < sa < 1`) and `t < 1`,
the realized rescaled threshold `rescaledThreshold sa t` is strictly smaller than the nominal
rescaled threshold `rescaledThreshold ta t`. -/
theorem rescaledThreshold_realized_lt_of_lt {ta sa t : ℝ} (htasa : ta < sa) (hsa : sa < 1)
    (ht : t < 1) :
    rescaledThreshold sa t < rescaledThreshold ta t := by
  rw [← sub_pos, rescaledThreshold_sub_realized ta sa t (htasa.trans hsa).ne hsa.ne]
  exact div_pos (mul_pos (sub_pos.mpr htasa) (sub_pos.mpr ht))
    (mul_pos (sub_pos.mpr (htasa.trans hsa)) (sub_pos.mpr hsa))

/-- **General remainder-share shift equivalence (`≤`)**: for any Tier-A set `A` with realized
weight share `sa = (∑ i ∈ A, w i) / ∑ i, w i < 1`, positive total weight `0 < ∑ i, w i`, and
nominal threshold `ta < 1`, comparing the remainder share of `R` against `rescaledThreshold ta t`
is equivalent to comparing the combined global share `(∑ i ∈ A, w i + ∑ i ∈ R, w i) / ∑ i, w i`
against the shifted threshold `t + (sa - ta) * (1 - t) / (1 - ta)`. -/
theorem remainderShare_le_iff_rescaled_shift {n : ℕ} (w : Fin n → ℝ)
    (A R : Finset (Fin n)) (ta t : ℝ)
    (hsum : 0 < ∑ i, w i) (hrem : ∑ i ∈ A, w i < ∑ i, w i) (hta : ta < 1) :
    let sa := (∑ i ∈ A, w i) / ∑ i, w i
    remainderShare w A R ≤ rescaledThreshold ta t ↔
      (∑ i ∈ A, w i + ∑ i ∈ R, w i) / ∑ i, w i ≤
        t + (sa - ta) * (1 - t) / (1 - ta) := by
  intro sa
  set W : ℝ := ∑ i, w i
  set WA : ℝ := ∑ i ∈ A, w i
  set WR : ℝ := ∑ i ∈ R, w i
  have hden1 : 0 < W - WA := sub_pos.mpr hrem
  have hden2 : 0 < 1 - ta := sub_pos.mpr hta
  have hid : (t + (WA / W - ta) * (1 - t) / (1 - ta)) * W * (1 - ta) =
      (t - ta) * (W - WA) + WA * (1 - ta) := by
    have hW : W ≠ 0 := hsum.ne'
    have hta' : 1 - ta ≠ 0 := hden2.ne'
    field_simp
    ring
  rw [remainderShare_eq_div_sub, rescaledThreshold_def, div_le_div_iff₀ hden1 hden2,
    div_le_iff₀ hsum, ← add_le_add_iff_right (WA * (1 - ta)), ← add_mul, add_comm WR WA,
    ← hid, mul_le_mul_iff_left₀ hden2]

/-- **General remainder-share shift equivalence (`<`)**: strict inequality counterpart of
`Optimization.remainderShare_le_iff_rescaled_shift`. -/
theorem remainderShare_lt_iff_rescaled_shift {n : ℕ} (w : Fin n → ℝ)
    (A R : Finset (Fin n)) (ta t : ℝ)
    (hsum : 0 < ∑ i, w i) (hrem : ∑ i ∈ A, w i < ∑ i, w i) (hta : ta < 1) :
    let sa := (∑ i ∈ A, w i) / ∑ i, w i
    remainderShare w A R < rescaledThreshold ta t ↔
      (∑ i ∈ A, w i + ∑ i ∈ R, w i) / ∑ i, w i <
        t + (sa - ta) * (1 - t) / (1 - ta) := by
  intro sa
  set W : ℝ := ∑ i, w i
  set WA : ℝ := ∑ i ∈ A, w i
  set WR : ℝ := ∑ i ∈ R, w i
  have hden1 : 0 < W - WA := sub_pos.mpr hrem
  have hden2 : 0 < 1 - ta := sub_pos.mpr hta
  have hid : (t + (WA / W - ta) * (1 - t) / (1 - ta)) * W * (1 - ta) =
      (t - ta) * (W - WA) + WA * (1 - ta) := by
    have hW : W ≠ 0 := hsum.ne'
    have hta' : 1 - ta ≠ 0 := hden2.ne'
    field_simp
    ring
  rw [remainderShare_eq_div_sub, rescaledThreshold_def, div_lt_div_iff₀ hden1 hden2,
    div_lt_iff₀ hsum, ← add_lt_add_iff_right (WA * (1 - ta)), ← add_mul, add_comm WR WA,
    ← hid, mul_lt_mul_iff_left₀ hden2]

/-- **Borderline `B`/`C` classification shift theorem**: when realized Tier-A share `sa` strictly
exceeds nominal `ta` (`ta < sa < 1`, e.g., from an item straddling `ta`) and `tb < 1`, the shift
window `[tb, tb + (sa - ta) * (1 - tb) / (1 - ta))` has strictly positive width, and any item
with cumulative share `s = (∑ i ∈ A, w i + ∑ i ∈ R, w i) / ∑ i, w i` inside this window is
classified as Tier `C` (or `D`) globally (`tb ≤ s`), yet as Tier `B` under nominal remainder
rescaling (`remainderShare w A R < rescaledThreshold ta tb`). -/
theorem borderline_tierB_shift_of_straddle {n : ℕ} (w : Fin n → ℝ)
    (A R : Finset (Fin n)) {ta tb : ℝ}
    (hsum : 0 < ∑ i, w i) (hrem : ∑ i ∈ A, w i < ∑ i, w i)
    (htasa : ta < (∑ i ∈ A, w i) / ∑ i, w i) (htb : tb < 1)
    (hlo : tb ≤ (∑ i ∈ A, w i + ∑ i ∈ R, w i) / ∑ i, w i)
    (hhi : (∑ i ∈ A, w i + ∑ i ∈ R, w i) / ∑ i, w i <
      tb + ((∑ i ∈ A, w i) / ∑ i, w i - ta) * (1 - tb) / (1 - ta)) :
    let sa := (∑ i ∈ A, w i) / ∑ i, w i
    0 < (sa - ta) * (1 - tb) / (1 - ta) ∧
      ¬ ((∑ i ∈ A, w i + ∑ i ∈ R, w i) / ∑ i, w i < tb) ∧
      remainderShare w A R < rescaledThreshold ta tb := by
  intro sa
  have hsa1 : sa < 1 := (div_lt_one hsum).mpr hrem
  have hta1 : ta < 1 := htasa.trans hsa1
  refine ⟨div_pos (mul_pos (sub_pos.mpr htasa) (sub_pos.mpr htb)) (sub_pos.mpr hta1),
    not_lt.mpr hlo, ?_⟩
  exact (remainderShare_lt_iff_rescaled_shift w A R ta tb hsum hrem hta1).mpr hhi

/-- Concrete `Fin 3` witness exhibiting a borderline `B`/`C` classification shift caused by
straddling the Tier-A cutoff `ta = 1 / 2`: for `w = ![6, 3, 1]`, `tb = 9 / 10`, `tc = 19 / 20`,
item `0` straddles `ta` (`sa = 3 / 5 > 1 / 2`), and item `2` has global classification
`AbcdTier.tierC`, whereas two-stage nominal rescaling on the remainder `{1, 2}` assigns
`remainderShare w {0} {1} = 3 / 4 < 4 / 5 = rescaledThreshold ta tb`. -/
theorem exists_straddle_borderline_shift :
    ∃ (w : Fin 3 → ℝ) (ta tb tc : ℝ),
      Antitone w ∧ (∀ i, 0 < w i) ∧ 0 < ta ∧ ta < tb ∧ tb < tc ∧ tc < 1 ∧
      abcdClassify w ta tb tc 2 = .tierC ∧
      remainderShare w {0} {1} < rescaledThreshold ta tb := by
  refine ⟨![6, 3, 1], 1 / 2, 9 / 10, 19 / 20, ?_, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all ; norm_num
  · intro i
    fin_cases i <;> norm_num
  · rw [abcdClassify_eq_tierC_iff _ (by norm_num)]
    have hps2 : prefixShare (![6, 3, 1] : Fin 3 → ℝ) (2 : Fin 3).val = 9 / 10 := by
      rw [prefixShare_def, Fin.val_two, TauCeti.prefixSum_succ (by decide),
        TauCeti.prefixSum_succ (by decide), TauCeti.prefixSum_zero, Fin.sum_univ_three]
      norm_num
    rw [hps2]
    norm_num
  · rw [remainderShare_eq_div_sub, rescaledThreshold_def, Fin.sum_univ_three]
    norm_num

end RemainderRescaling

end Optimization

end
