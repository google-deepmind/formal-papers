module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Single-Item Sealed-Bid Auctions, Tie-Breaking, and Zero-Payment Non-Truthfulness

This module develops the foundational structure of sealed-bid single-item auctions over a finite
nonempty linearly ordered bidder set $\iota$. All results are proved under standard Lean axioms.

- **Deterministic tie-broken winner and rival threshold**: maximum bid (`maxBid`), smallest-index
  tie-broken winner (`highestBidder`), highest rival bid (`maxOtherBid`) guarded on $|\iota| \ge 2$,
  strict-margin winner and loser criteria, and invariance under positive bid rescaling
  (`maxBid_div_gamma`, `highestBidder_div_gamma`, `maxOtherBid_div_gamma`).
- **Single-item quasilinear utility and weak dominance**: `zeroSingleItemPay`,
  `singleItemUtility`, constrained and unconstrained weakly dominant bids (`IsDominantBidOn`,
  `IsDominantBid`), and single-item dominant-strategy incentive compatibility
  (`IsSingleItemDSICOn`, `IsSingleItemDSIC`).
- **Zero-payment highest-bid non-truthfulness and outcome embedding**: for $|\iota| \ge 2$, the
  zero-payment highest-bid auction fails single-item DSIC on $[0, \infty)$ and on $\mathbb{R}$
  (`not_isSingleItemDSICOn_zeroPay_Ici`, `not_isSingleItemDSIC_zeroPay`) and admits no finite
  weakly dominant bid for any strictly positive valuation (`not_exists_isDominantBidOn_zeroPay`,
  `not_exists_isDominantBid_zeroPay`), together with the direct-revelation outcome embedding
  (`singleItemVal`, `singleItemProfile`).

## Main declarations

- `MechanismDesign.maxBid`, `MechanismDesign.highestBidder`,
  `MechanismDesign.bid_highestBidder_eq_maxBid`, `MechanismDesign.le_bid_highestBidder`,
  `MechanismDesign.highestBidder_le_of_bid_ge`, `MechanismDesign.highestBidder_eq_of_gt`,
  `MechanismDesign.highestBidder_ne_of_lt`, `MechanismDesign.highestBidder_div_gamma`.
- `MechanismDesign.maxOtherBid`, `MechanismDesign.maxOtherBid_update_self`,
  `MechanismDesign.le_maxOtherBid`, `MechanismDesign.exists_ne_bid_eq_maxOtherBid`,
  `MechanismDesign.maxOtherBid_div_gamma`, `MechanismDesign.maxOtherBid_le_of_highestBidder`,
  `MechanismDesign.highestBidder_eq_self_of_gt_maxOtherBid`,
  `MechanismDesign.highestBidder_ne_self_of_lt_maxOtherBid`.
- `MechanismDesign.zeroSingleItemPay`, `MechanismDesign.singleItemUtility`,
  `MechanismDesign.IsDominantBidOn`, `MechanismDesign.IsDominantBid`,
  `MechanismDesign.IsSingleItemDSICOn`, `MechanismDesign.IsSingleItemDSIC`.
- `MechanismDesign.not_exists_isDominantBidOn_zeroPay`,
  `MechanismDesign.not_exists_isDominantBid_zeroPay`,
  `MechanismDesign.not_isSingleItemDSICOn_zeroPay_Ici`,
  `MechanismDesign.not_isSingleItemDSIC_zeroPay`, `MechanismDesign.singleItemVal`,
  `MechanismDesign.singleItemProfile`.

## References

* Xiaotong Guo, Ao Qu, Hongmou Zhang, Peyman Noursalehi, Jinhua Zhao, *Dissolving the
  Segmentation of a Shared Mobility Market: A Framework and Four Market Structure Designs*,
  arXiv:2204.03616 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace MechanismDesign

/-! ### Maximum bid and deterministic tie-broken winner -/

section MaxBid

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum bid $\max_{j \in \iota} b_j$ across a finite nonempty bidder set $\iota$. -/
noncomputable def maxBid (b : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty b

theorem maxBid_def (b : ι → ℝ) : maxBid b = Finset.univ.sup' Finset.univ_nonempty b := by rfl

/-- Every bidder's bid is bounded above by `maxBid b`. -/
theorem le_maxBid (b : ι → ℝ) (i : ι) : b i ≤ maxBid b := Finset.le_sup' b (Finset.mem_univ i)

@[simp, grind =]
theorem maxBid_le_iff {b : ι → ℝ} {c : ℝ} : maxBid b ≤ c ↔ ∀ i, b i ≤ c := by
  simp only [maxBid, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- Some bidder attains `maxBid b`. -/
theorem exists_bid_eq_maxBid (b : ι → ℝ) : ∃ i : ι, b i = maxBid b := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty b
  exact ⟨i, hi.symm⟩

/-- Positive rescaling commutes with `maxBid`: $\max_j (v_j / \gamma) = (\max_j v_j) / \gamma$ for
$\gamma > 0$. -/
theorem maxBid_div_gamma {γ : ℝ} (hγ : 0 < γ) (v : ι → ℝ) :
    maxBid (fun j ↦ v j / γ) = maxBid v / γ := by
  apply le_antisymm
  · rw [maxBid_le_iff]
    exact fun j ↦ div_le_div_of_nonneg_right (le_maxBid v j) hγ.le
  · obtain ⟨i, hi⟩ := exists_bid_eq_maxBid v
    rw [← hi]
    exact le_maxBid (fun j ↦ v j / γ) i

end MaxBid

section HighestBidder

variable {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]

/-- Deterministic tie-broken single-item winner: the smallest bidder index in $\iota$ attaining
`maxBid b`. -/
noncomputable def highestBidder (b : ι → ℝ) : ι :=
  (Finset.univ.filter (fun j ↦ b j = maxBid b)).min'
    (let ⟨i, hi⟩ := exists_bid_eq_maxBid b; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

theorem highestBidder_def (b : ι → ℝ) :
    highestBidder b = (Finset.univ.filter (fun j ↦ b j = maxBid b)).min'
      (let ⟨i, hi⟩ := exists_bid_eq_maxBid b
       ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) := by
  rfl

/-- The winning bidder `highestBidder b` attains `maxBid b`. -/
theorem bid_highestBidder_eq_maxBid (b : ι → ℝ) : b (highestBidder b) = maxBid b := by
  have hmem : highestBidder b ∈ Finset.univ.filter (fun j ↦ b j = maxBid b) :=
    Finset.min'_mem (Finset.univ.filter (fun j ↦ b j = maxBid b)) _
  exact (Finset.mem_filter.mp hmem).2

/-- Every bidder's bid is at most the winning bid `b (highestBidder b)`. -/
theorem le_bid_highestBidder (b : ι → ℝ) (i : ι) : b i ≤ b (highestBidder b) := by
  rw [bid_highestBidder_eq_maxBid b]; exact le_maxBid b i

/-- Smallest-index tie-breaking: if $b_i$ is at least the winning bid, then
`highestBidder b ≤ i`. -/
theorem highestBidder_le_of_bid_ge {b : ι → ℝ} {i : ι} (h : b (highestBidder b) ≤ b i) :
    highestBidder b ≤ i := by
  have heq : b i = maxBid b :=
    le_antisymm (le_maxBid b i) (by rwa [bid_highestBidder_eq_maxBid b] at h)
  exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)

/-- If bidder $i$ strictly outbids every other bidder $j \ne i$, then `highestBidder b = i`. -/
theorem highestBidder_eq_of_gt {b : ι → ℝ} {i : ι} (h : ∀ j ≠ i, b j < b i) :
    highestBidder b = i := by
  by_contra hne; exact not_le_of_gt (h (highestBidder b) hne) (le_bid_highestBidder b i)

/-- If some bidder $j$ strictly outbids bidder $i$, then `highestBidder b ≠ i`. -/
theorem highestBidder_ne_of_lt {b : ι → ℝ} {i j : ι} (h : b i < b j) : highestBidder b ≠ i := by
  intro heq; have hle : b j ≤ b i := heq ▸ le_bid_highestBidder b j; linarith

/-- Positive bid rescaling preserves the deterministic tie-broken winner:
$w(v / \gamma) = w(v)$ for every $\gamma > 0$ and profile $v : \iota \to \mathbb{R}$. -/
theorem highestBidder_div_gamma {γ : ℝ} (hγ : 0 < γ) (v : ι → ℝ) :
    highestBidder (fun j ↦ v j / γ) = highestBidder v := by
  have hfilt :
      Finset.univ.filter (fun j ↦ v j / γ = maxBid (fun k ↦ v k / γ)) =
        Finset.univ.filter (fun j ↦ v j = maxBid v) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, maxBid_div_gamma hγ v,
      div_left_inj₀ hγ.ne']
  simp only [highestBidder_def, hfilt]

end HighestBidder

/-! ### Highest rival bid (`maxOtherBid`) and winner threshold criteria -/

section MaxOtherBid

variable {ι : Type*} [Fintype ι]

/-- When `1 < Fintype.card ι`, removing any bidder $i$ from `Finset.univ` leaves a nonempty set of
rivals. -/
theorem univ_erase_nonempty [DecidableEq ι] (hcard : 1 < Fintype.card ι) (i : ι) :
    (Finset.univ.erase i).Nonempty := by
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hcard i
  exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩

/-- Highest rival bid $b^{(-i)} = \max_{j \ne i} b_j$ faced by bidder $i$ when $|\iota| \ge 2$
(returning $0$ in the degenerate case $|\iota| \le 1$; all theorems invoking `maxOtherBid`
require `1 < Fintype.card ι`). -/
noncomputable def maxOtherBid (b : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact if h : (Finset.univ.erase i).Nonempty then (Finset.univ.erase i).sup' h b else 0

theorem maxOtherBid_def [DecidableEq ι] (hcard : 1 < Fintype.card ι) (b : ι → ℝ) (i : ι) :
    maxOtherBid b i = (Finset.univ.erase i).sup' (univ_erase_nonempty hcard i) b := by
  have hSub : @maxOtherBid ι _ b i =
      if h : (Finset.univ.erase i).Nonempty then (Finset.univ.erase i).sup' h b else 0 := by
    unfold maxOtherBid; congr!
  rw [hSub]
  have hne : (Finset.univ.erase i).Nonempty := univ_erase_nonempty hcard i
  split_ifs; rfl

@[simp, grind =]
theorem maxOtherBid_update_self [DecidableEq ι] (b : ι → ℝ) (i : ι) (x : ℝ) :
    maxOtherBid (Function.update b i x) i = maxOtherBid b i := by
  have hL : maxOtherBid (Function.update b i x) i =
      if h : (Finset.univ.erase i).Nonempty then
        (Finset.univ.erase i).sup' h (Function.update b i x)
      else 0 := by
    unfold maxOtherBid; congr!
  have hR : maxOtherBid b i =
      if h : (Finset.univ.erase i).Nonempty then (Finset.univ.erase i).sup' h b else 0 := by
    unfold maxOtherBid; congr!
  rw [hL, hR]
  split_ifs with h
  · exact Finset.sup'_congr h rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 x b
  · rfl

/-- When $|\iota| \ge 2$, every rival bid $b_j$ ($j \ne i$) is bounded above by
`maxOtherBid b i`. -/
theorem le_maxOtherBid (hcard : 1 < Fintype.card ι) (b : ι → ℝ) {i j : ι} (hne : j ≠ i) :
    b j ≤ maxOtherBid b i := by
  classical
  rw [maxOtherBid_def hcard]
  exact Finset.le_sup' b (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)

@[grind =]
theorem maxOtherBid_le_iff (hcard : 1 < Fintype.card ι) {b : ι → ℝ} {i : ι} {c : ℝ} :
    maxOtherBid b i ≤ c ↔ ∀ j ≠ i, b j ≤ c := by
  classical
  rw [maxOtherBid_def hcard, Finset.sup'_le_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

/-- When $|\iota| \ge 2$, some rival $j \ne i$ attains `maxOtherBid b i`. -/
theorem exists_ne_bid_eq_maxOtherBid (hcard : 1 < Fintype.card ι) (b : ι → ℝ) (i : ι) :
    ∃ j ≠ i, b j = maxOtherBid b i := by
  classical
  rw [maxOtherBid_def hcard]
  obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup' (univ_erase_nonempty hcard i) b
  exact ⟨j, (Finset.mem_erase.mp hj).1, hsup.symm⟩

@[simp]
theorem maxOtherBid_const (hcard : 1 < Fintype.card ι) (c : ℝ) (i : ι) :
    maxOtherBid (fun _ : ι ↦ c) i = c := by
  obtain ⟨j, _, hj⟩ := exists_ne_bid_eq_maxOtherBid hcard (fun _ : ι ↦ c) i
  exact hj.symm

/-- Positive rescaling commutes with `maxOtherBid` when $|\iota| \ge 2$. -/
theorem maxOtherBid_div_gamma (hcard : 1 < Fintype.card ι) {γ : ℝ} (hγ : 0 < γ)
    (v : ι → ℝ) (i : ι) :
    maxOtherBid (fun j ↦ v j / γ) i = maxOtherBid v i / γ := by
  apply le_antisymm
  · rw [maxOtherBid_le_iff hcard]
    exact fun j hj ↦ div_le_div_of_nonneg_right (le_maxOtherBid hcard v hj) hγ.le
  · obtain ⟨j, hj, heq⟩ := exists_ne_bid_eq_maxOtherBid hcard v i
    rw [← heq]
    exact le_maxOtherBid hcard (fun k ↦ v k / γ) hj

end MaxOtherBid

section WinnerAndRival

variable {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]

/-- If bidder $i$ wins (`highestBidder b = i`) and $|\iota| \ge 2$, then `maxOtherBid b i ≤ b i`. -/
theorem maxOtherBid_le_of_highestBidder (hcard : 1 < Fintype.card ι) {b : ι → ℝ} {i : ι}
    (hwin : highestBidder b = i) : maxOtherBid b i ≤ b i := by
  rw [maxOtherBid_le_iff hcard]
  intro k _
  exact hwin ▸ le_bid_highestBidder b k

/-- If bidder $i$'s bid strictly exceeds `maxOtherBid b i` and $|\iota| \ge 2$, then bidder $i$
wins (`highestBidder b = i`). -/
theorem highestBidder_eq_self_of_gt_maxOtherBid (hcard : 1 < Fintype.card ι) {b : ι → ℝ} {i : ι}
    (hgt : maxOtherBid b i < b i) : highestBidder b = i :=
  highestBidder_eq_of_gt fun _ hj ↦ lt_of_le_of_lt (le_maxOtherBid hcard b hj) hgt

/-- If bidder $i$'s bid is strictly below `maxOtherBid b i` and $|\iota| \ge 2$, then bidder $i$
does not win (`highestBidder b ≠ i`). -/
theorem highestBidder_ne_self_of_lt_maxOtherBid (hcard : 1 < Fintype.card ι) {b : ι → ℝ} {i : ι}
    (hlt : b i < maxOtherBid b i) : highestBidder b ≠ i := by
  obtain ⟨_, _, hj⟩ := exists_ne_bid_eq_maxOtherBid hcard b i
  exact highestBidder_ne_of_lt (hj ▸ hlt)

/-- Contrapositive loser bound: if `highestBidder b ≠ i` and $|\iota| \ge 2$, then
`b i ≤ maxOtherBid b i`. -/
theorem le_maxOtherBid_of_highestBidder_ne (hcard : 1 < Fintype.card ι) {b : ι → ℝ} {i : ι}
    (hne : highestBidder b ≠ i) : b i ≤ maxOtherBid b i :=
  le_of_not_gt fun hgt ↦ hne (highestBidder_eq_self_of_gt_maxOtherBid hcard hgt)

/-- When bidder $i$ does not win and $|\iota| \ge 2$, `maxOtherBid b i` equals `maxBid b`. -/
theorem maxOtherBid_eq_maxBid_of_highestBidder_ne (hcard : 1 < Fintype.card ι) {b : ι → ℝ} {i : ι}
    (hne : highestBidder b ≠ i) : maxOtherBid b i = maxBid b := by
  apply le_antisymm
  · rw [maxOtherBid_le_iff hcard]; exact fun j _ ↦ le_maxBid b j
  · rw [← bid_highestBidder_eq_maxBid b]; exact le_maxOtherBid hcard b hne

end WinnerAndRival

/-! ### Single-item quasilinear utility, weakly dominant bids, and single-item DSIC -/

section SingleItemUtilityAndDominance

variable {ι : Type*}

/-- Identically zero single-item payment rule $p_i^0(b) = 0$. -/
def zeroSingleItemPay : (ι → ℝ) → ι → ℝ := fun _ _ ↦ 0

theorem zeroSingleItemPay_def : zeroSingleItemPay (ι := ι) = fun _ _ ↦ 0 := by rfl

@[simp, grind =]
theorem zeroSingleItemPay_apply (b : ι → ℝ) (i : ι) : zeroSingleItemPay b i = 0 := by rfl

/-- Single-item quasilinear utility $\mathbf{1}_{\{w(b) = i\}} v_i - p_i(b)$ of bidder $i$ with
scalar valuation $v_i \in \mathbb{R}$ at bid profile $b : \iota \to \mathbb{R}$ under winner rule
$w$ and payment rule $p$. -/
noncomputable def singleItemUtility (w : (ι → ℝ) → ι) (p : (ι → ℝ) → ι → ℝ)
    (v_i : ℝ) (b : ι → ℝ) (i : ι) : ℝ := by
  classical exact (if w b = i then v_i else 0) - p b i

theorem singleItemUtility_def [DecidableEq ι] (w : (ι → ℝ) → ι) (p : (ι → ℝ) → ι → ℝ)
    (v_i : ℝ) (b : ι → ℝ) (i : ι) :
    singleItemUtility w p v_i b i = (if w b = i then v_i else 0) - p b i := by
  unfold singleItemUtility; congr!

@[simp, grind =]
theorem singleItemUtility_apply [DecidableEq ι] (w : (ι → ℝ) → ι) (p : (ι → ℝ) → ι → ℝ)
    (v_i : ℝ) (b : ι → ℝ) (i : ι) :
    singleItemUtility w p v_i b i = (if w b = i then v_i else 0) - p b i :=
  singleItemUtility_def w p v_i b i

/-- Single-item utility when bidder $i$ wins (`w b = i`). -/
theorem singleItemUtility_of_eq {w : (ι → ℝ) → ι} {p : (ι → ℝ) → ι → ℝ}
    {v_i : ℝ} {b : ι → ℝ} {i : ι} (h : w b = i) :
    singleItemUtility w p v_i b i = v_i - p b i := by
  classical simp only [singleItemUtility_apply, h, ↓reduceIte]

/-- Single-item utility when bidder $i$ loses (`w b ≠ i`). -/
theorem singleItemUtility_of_ne {w : (ι → ℝ) → ι} {p : (ι → ℝ) → ι → ℝ}
    {v_i : ℝ} {b : ι → ℝ} {i : ι} (h : w b ≠ i) :
    singleItemUtility w p v_i b i = -p b i := by
  classical simp only [singleItemUtility_apply, h, ↓reduceIte, zero_sub]

/-- Bid $b^* \in D$ is *weakly dominant on $D$* for bidder $i$ at valuation $v_i \in \mathbb{R}$
under $(w, p)$ if $b^* \in D$ and $(b^*, b_{-i})$ achieves at least the utility of every unilateral
bid $b'_i \in D$ against every admissible bid profile $b \in D^\iota$. -/
def IsDominantBidOn (w : (ι → ℝ) → ι) (p : (ι → ℝ) → ι → ℝ) (D : Set ℝ)
    (i : ι) (v_i b_star : ℝ) : Prop := by
  classical
  exact b_star ∈ D ∧
    ∀ (b : ι → ℝ), (∀ j, b j ∈ D) →
      ∀ b'_i ∈ D,
        singleItemUtility w p v_i (Function.update b i b'_i) i ≤
          singleItemUtility w p v_i (Function.update b i b_star) i

theorem isDominantBidOn_def [DecidableEq ι] (w : (ι → ℝ) → ι) (p : (ι → ℝ) → ι → ℝ)
    (D : Set ℝ) (i : ι) (v_i b_star : ℝ) :
    IsDominantBidOn w p D i v_i b_star =
      (b_star ∈ D ∧
        ∀ (b : ι → ℝ), (∀ j, b j ∈ D) →
          ∀ b'_i ∈ D,
            singleItemUtility w p v_i (Function.update b i b'_i) i ≤
              singleItemUtility w p v_i (Function.update b i b_star) i) := by
  unfold IsDominantBidOn; congr!

@[grind =]
theorem isDominantBidOn_iff [DecidableEq ι] {w : (ι → ℝ) → ι} {p : (ι → ℝ) → ι → ℝ}
    {D : Set ℝ} {i : ι} {v_i b_star : ℝ} :
    IsDominantBidOn w p D i v_i b_star ↔
      b_star ∈ D ∧
        ∀ (b : ι → ℝ), (∀ j, b j ∈ D) →
          ∀ b'_i ∈ D,
            singleItemUtility w p v_i (Function.update b i b'_i) i ≤
              singleItemUtility w p v_i (Function.update b i b_star) i :=
  Eq.to_iff (isDominantBidOn_def w p D i v_i b_star)

/-- A weakly dominant bid on $D$ belongs to $D$. -/
theorem IsDominantBidOn.mem {w : (ι → ℝ) → ι} {p : (ι → ℝ) → ι → ℝ} {D : Set ℝ}
    {i : ι} {v_i b_star : ℝ} (h : IsDominantBidOn w p D i v_i b_star) : b_star ∈ D := by
  classical exact (isDominantBidOn_iff.mp h).1

/-- Domain restriction for `IsDominantBidOn` when $b^* \in D_1 \subseteq D_2$. -/
theorem IsDominantBidOn.mono {w : (ι → ℝ) → ι} {p : (ι → ℝ) → ι → ℝ} {D₁ D₂ : Set ℝ}
    {i : ι} {v_i b_star : ℝ} (h : IsDominantBidOn w p D₂ i v_i b_star) (hsub : D₁ ⊆ D₂)
    (hmem : b_star ∈ D₁) : IsDominantBidOn w p D₁ i v_i b_star := by
  classical
  rw [isDominantBidOn_iff] at h ⊢
  exact ⟨hmem, fun b hb b'_i hb' ↦ h.2 b (fun j ↦ hsub (hb j)) b'_i (hsub hb')⟩

/-- Unconstrained weakly dominant bid on $\mathbb{R}$ for bidder $i$ at valuation $v_i$. -/
def IsDominantBid (w : (ι → ℝ) → ι) (p : (ι → ℝ) → ι → ℝ)
    (i : ι) (v_i b_star : ℝ) : Prop := by
  classical exact ∀ (b : ι → ℝ) (b'_i : ℝ),
    singleItemUtility w p v_i (Function.update b i b'_i) i ≤
      singleItemUtility w p v_i (Function.update b i b_star) i

theorem isDominantBid_def [DecidableEq ι] (w : (ι → ℝ) → ι) (p : (ι → ℝ) → ι → ℝ)
    (i : ι) (v_i b_star : ℝ) :
    IsDominantBid w p i v_i b_star =
      (∀ (b : ι → ℝ) (b'_i : ℝ),
        singleItemUtility w p v_i (Function.update b i b'_i) i ≤
          singleItemUtility w p v_i (Function.update b i b_star) i) := by
  unfold IsDominantBid; congr!

@[grind =]
theorem isDominantBid_iff [DecidableEq ι] {w : (ι → ℝ) → ι} {p : (ι → ℝ) → ι → ℝ}
    {i : ι} {v_i b_star : ℝ} :
    IsDominantBid w p i v_i b_star ↔
      ∀ (b : ι → ℝ) (b'_i : ℝ),
        singleItemUtility w p v_i (Function.update b i b'_i) i ≤
          singleItemUtility w p v_i (Function.update b i b_star) i :=
  Eq.to_iff (isDominantBid_def w p i v_i b_star)

@[simp]
theorem isDominantBidOn_univ_iff {w : (ι → ℝ) → ι} {p : (ι → ℝ) → ι → ℝ}
    {i : ι} {v_i b_star : ℝ} :
    IsDominantBidOn w p Set.univ i v_i b_star ↔ IsDominantBid w p i v_i b_star := by
  classical simp only [isDominantBidOn_iff, Set.mem_univ, forall_const, true_and, isDominantBid_iff]

/-- An unconstrained weakly dominant bid on $\mathbb{R}$ that lies in $D$ is weakly dominant on
$D$. -/
theorem IsDominantBid.isDominantBidOn {w : (ι → ℝ) → ι} {p : (ι → ℝ) → ι → ℝ}
    {D : Set ℝ} {i : ι} {v_i b_star : ℝ} (h : IsDominantBid w p i v_i b_star)
    (hmem : b_star ∈ D) : IsDominantBidOn w p D i v_i b_star :=
  (isDominantBidOn_univ_iff.mpr h).mono (fun _ _ ↦ trivial) hmem

/-- Single-item dominant-strategy incentive compatibility (DSIC) on scalar bid/valuation domain
$D \subseteq \mathbb{R}$: for every bidder $i$ and true valuation $v_i \in D$, bidding truthfully
($b_i = v_i$) is weakly dominant on $D$. -/
def IsSingleItemDSICOn (w : (ι → ℝ) → ι) (p : (ι → ℝ) → ι → ℝ) (D : Set ℝ) : Prop :=
  ∀ (i : ι), ∀ v_i ∈ D, IsDominantBidOn w p D i v_i v_i

theorem isSingleItemDSICOn_def (w : (ι → ℝ) → ι) (p : (ι → ℝ) → ι → ℝ) (D : Set ℝ) :
    IsSingleItemDSICOn w p D = (∀ (i : ι), ∀ v_i ∈ D, IsDominantBidOn w p D i v_i v_i) := by
  rfl

@[grind =]
theorem isSingleItemDSICOn_iff [DecidableEq ι] {w : (ι → ℝ) → ι} {p : (ι → ℝ) → ι → ℝ}
    {D : Set ℝ} :
    IsSingleItemDSICOn w p D ↔
      ∀ (i : ι), ∀ v_i ∈ D, ∀ (b : ι → ℝ), (∀ j, b j ∈ D) →
        ∀ b'_i ∈ D,
          singleItemUtility w p v_i (Function.update b i b'_i) i ≤
            singleItemUtility w p v_i (Function.update b i v_i) i := by
  simp only [IsSingleItemDSICOn, isDominantBidOn_iff]
  exact ⟨fun h i v_i hv ↦ (h i v_i hv).2, fun h i v_i hv ↦ ⟨hv, h i v_i hv⟩⟩

/-- Domain monotonicity of `IsSingleItemDSICOn`. -/
theorem IsSingleItemDSICOn.mono {w : (ι → ℝ) → ι} {p : (ι → ℝ) → ι → ℝ} {D₁ D₂ : Set ℝ}
    (h : IsSingleItemDSICOn w p D₂) (hsub : D₁ ⊆ D₂) : IsSingleItemDSICOn w p D₁ :=
  fun i v_i hv ↦ (h i v_i (hsub hv)).mono hsub hv

/-- Unrestricted single-item DSIC across all valuations and bids in $\mathbb{R}$. -/
def IsSingleItemDSIC (w : (ι → ℝ) → ι) (p : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ (i : ι) (v_i : ℝ), IsDominantBid w p i v_i v_i

theorem isSingleItemDSIC_def (w : (ι → ℝ) → ι) (p : (ι → ℝ) → ι → ℝ) :
    IsSingleItemDSIC w p = (∀ (i : ι) (v_i : ℝ), IsDominantBid w p i v_i v_i) := by
  rfl

@[grind =]
theorem isSingleItemDSIC_iff [DecidableEq ι] {w : (ι → ℝ) → ι} {p : (ι → ℝ) → ι → ℝ} :
    IsSingleItemDSIC w p ↔
      ∀ (i : ι) (v_i : ℝ) (b : ι → ℝ) (b'_i : ℝ),
        singleItemUtility w p v_i (Function.update b i b'_i) i ≤
          singleItemUtility w p v_i (Function.update b i v_i) i := by
  simp only [IsSingleItemDSIC, isDominantBid_iff]

@[simp]
theorem isSingleItemDSICOn_univ_iff {w : (ι → ℝ) → ι} {p : (ι → ℝ) → ι → ℝ} :
    IsSingleItemDSICOn w p Set.univ ↔ IsSingleItemDSIC w p := by
  simp only [IsSingleItemDSICOn, Set.mem_univ, forall_const, isDominantBidOn_univ_iff,
    IsSingleItemDSIC]

/-- Unrestricted `IsSingleItemDSIC` implies `IsSingleItemDSICOn` on every scalar domain $D$. -/
theorem IsSingleItemDSIC.isSingleItemDSICOn {w : (ι → ℝ) → ι} {p : (ι → ℝ) → ι → ℝ}
    (h : IsSingleItemDSIC w p) (D : Set ℝ) : IsSingleItemDSICOn w p D :=
  (isSingleItemDSICOn_univ_iff.mpr h).mono fun _ _ ↦ trivial

end SingleItemUtilityAndDominance

/-! ### Zero-payment highest-bid auction: non-truthfulness and absence of dominant bids -/

section ZeroPaymentAuction

variable {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]

private lemma zeroPay_profit_step (hcard : 1 < Fintype.card ι) (i : ι) {v_i b₀ c b₁ : ℝ}
    (hv : 0 < v_i) (h₀ : b₀ < c) (h₁ : c < b₁) :
    singleItemUtility highestBidder zeroSingleItemPay v_i
        (Function.update (fun _ : ι ↦ c) i b₀) i <
      singleItemUtility highestBidder zeroSingleItemPay v_i
        (Function.update (fun _ : ι ↦ c) i b₁) i := by
  have hlose : highestBidder (Function.update (fun _ : ι ↦ c) i b₀) ≠ i := by
    apply highestBidder_ne_self_of_lt_maxOtherBid hcard
    simpa only [Function.update_self, maxOtherBid_update_self, maxOtherBid_const hcard] using h₀
  have hwin : highestBidder (Function.update (fun _ : ι ↦ c) i b₁) = i := by
    apply highestBidder_eq_self_of_gt_maxOtherBid hcard
    simpa only [Function.update_self, maxOtherBid_update_self, maxOtherBid_const hcard] using h₁
  rw [singleItemUtility_of_ne hlose, singleItemUtility_of_eq hwin]
  simp only [zeroSingleItemPay_apply, sub_zero, neg_zero]
  exact hv

/-- **Absence of finite weakly dominant bids under zero payments on $[0, \infty)$**: for
$|\iota| \ge 2$ and any bidder $i$ with strictly positive valuation $v_i > 0$, no bid
$b^* \in [0, \infty)$ is weakly dominant on $[0, \infty)$ under
`(highestBidder, zeroSingleItemPay)`. -/
theorem not_exists_isDominantBidOn_zeroPay (hcard : 1 < Fintype.card ι) (i : ι) {v_i : ℝ}
    (hv : 0 < v_i) :
    ¬ ∃ b_star, IsDominantBidOn (ι := ι) highestBidder zeroSingleItemPay (Set.Ici 0) i v_i
      b_star := by
  rintro ⟨b_star, hdom⟩
  rcases isDominantBidOn_iff.mp hdom with ⟨hb_star, hdom⟩
  rw [Set.mem_Ici] at hb_star
  have hle := hdom (fun _ ↦ b_star + 1) (fun _ ↦ Set.mem_Ici.mpr (by linarith)) (b_star + 2)
    (Set.mem_Ici.mpr (by linarith))
  exact not_lt_of_ge hle (zeroPay_profit_step hcard i hv (by linarith) (by linarith))

/-- **Absence of finite weakly dominant bids under zero payments on $\mathbb{R}$**: for
$|\iota| \ge 2$ and $v_i > 0$, no bid $b^* \in \mathbb{R}$ is weakly dominant on $\mathbb{R}$ under
`(highestBidder, zeroSingleItemPay)`. -/
theorem not_exists_isDominantBid_zeroPay (hcard : 1 < Fintype.card ι) (i : ι) {v_i : ℝ}
    (hv : 0 < v_i) :
    ¬ ∃ b_star, IsDominantBid (ι := ι) highestBidder zeroSingleItemPay i v_i b_star := by
  rintro ⟨b_star, hdom⟩
  have hle := (isDominantBid_iff.mp hdom) (fun _ ↦ b_star + 1) (b_star + 2)
  exact not_lt_of_ge hle (zeroPay_profit_step hcard i hv (by linarith) (by linarith))

/-- **Non-truthfulness of zero-payment highest-bid auctions on $[0, \infty)$**: when
$|\iota| \ge 2$, `(highestBidder, zeroSingleItemPay)` fails single-item DSIC on $[0, \infty)$. -/
theorem not_isSingleItemDSICOn_zeroPay_Ici (hcard : 1 < Fintype.card ι) :
    ¬ IsSingleItemDSICOn (ι := ι) highestBidder zeroSingleItemPay (Set.Ici 0) := by
  intro hdsic
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact not_exists_isDominantBidOn_zeroPay hcard i zero_lt_one
    ⟨1, hdsic i 1 (Set.mem_Ici.mpr zero_le_one)⟩

/-- **Non-truthfulness of zero-payment highest-bid auctions on $\mathbb{R}$**: when
$|\iota| \ge 2$, `(highestBidder, zeroSingleItemPay)` fails unrestricted single-item DSIC. -/
theorem not_isSingleItemDSIC_zeroPay (hcard : 1 < Fintype.card ι) :
    ¬ IsSingleItemDSIC (ι := ι) highestBidder zeroSingleItemPay :=
  fun h ↦ not_isSingleItemDSICOn_zeroPay_Ici hcard (h.isSingleItemDSICOn (Set.Ici 0))

end ZeroPaymentAuction

/-! ### Single-item outcome embedding into general direct revelation profiles -/

section SingleItemEmbedding

variable {ι : Type*} [DecidableEq ι]

/-- Embedding a scalar single-item valuation $v_i \in \mathbb{R}$ of bidder $i$ as an outcome
valuation $\hat{v}_i : \iota \to \mathbb{R}$ over winning-bidder outcomes $a \in \iota$. -/
def singleItemVal (v_i : ℝ) (i a : ι) : ℝ := if a = i then v_i else 0

theorem singleItemVal_def (v_i : ℝ) (i : ι) :
    singleItemVal v_i i = fun a ↦ if a = i then v_i else 0 := by rfl

@[simp, grind =]
theorem singleItemVal_apply (v_i : ℝ) (i a : ι) :
    singleItemVal v_i i a = if a = i then v_i else 0 := by rfl

/-- Embedding a scalar bid profile $b : \iota \to \mathbb{R}$ into the general mechanism profile
space $\iota \to \iota \to \mathbb{R}$. -/
def singleItemProfile (b : ι → ℝ) (i a : ι) : ℝ := singleItemVal (b i) i a

theorem singleItemProfile_def (b : ι → ℝ) :
    singleItemProfile b = fun i a ↦ singleItemVal (b i) i a := by rfl

@[simp, grind =]
theorem singleItemProfile_apply (b : ι → ℝ) (i a : ι) :
    singleItemProfile b i a = if a = i then b i else 0 := by rfl

end SingleItemEmbedding

end MechanismDesign
