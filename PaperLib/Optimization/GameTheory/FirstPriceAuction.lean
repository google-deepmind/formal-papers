module

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.Probability.CDF

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Cdf

/-!
# Symmetric First-Price Auctions with Uniform Tie-Breaking

This module develops the game-theoretic foundations of symmetric single-item first-price auctions
with independent identically distributed private valuations and uniform random tie-breaking,
proved under standard Lean axioms:

1. **Ex-post uniform tie-breaking utilities**: Given a bid profile `b : ι → ℝ`, the set of highest
   bidders `PaperLib.FirstPriceAuction.winners b` splits the item uniformly at random, yielding
   ex-post utility `(v - b i) / (winners b).ncard` for winners and `0` otherwise.
2. **Interim utilities and symmetric Bayes–Nash equilibria**: Under an independent common value
   prior `μ : Measure ℝ` among `n` bidders, `PaperLib.FirstPriceAuction.interimUtility` integrates
   the ex-post utility against the `(n - 1)`-fold product measure `Measure.pi`, factoring cleanly
   as `(v - b) * interimWinProb n μ β b`. Symmetry across all `Fin n` coordinates is established in
   `PaperLib.FirstPriceAuction.playerInterimUtility_eq_interimUtility`.
3. **Canonical continuous-bid equilibrium**: For `n ≥ 2` bidders and an atomless probability prior
   `μ` supported in `[0, 1]`, the canonical bid-shading strategy
   `β*(v) = v - (∫_{v̲}^v F(t)^(n-1) dt) / F(v)^(n-1)` is globally continuous, monotone,
   no-overbidding, strictly increasing across increases of `cdf μ`, and forms an exact symmetric
   Bayes–Nash equilibrium (`PaperLib.FirstPriceAuction.isSymmetricBNE_canonicalStrategy`).
4. **Atomless probability measure from a continuous CDF**: Clamping a continuous monotone CDF on
   `[0, 1]` yields a Stieltjes measure (`PaperLib.FirstPriceAuction.measureOfContinuousCDF`) that
   is an atomless probability measure supported in `[0, 1]` with `cdf` agreeing with `F` on `[0,
   1]`.

## Main definitions

* `PaperLib.FirstPriceAuction.winners`: set of highest bidders `{i : ι | ∀ j, b j ≤ b i}`.
* `PaperLib.FirstPriceAuction.exPostUtility`: ex-post utility under uniform tie-breaking.
* `PaperLib.FirstPriceAuction.opponentWinShare`: winning probability share against `m` opponent
  bids under uniform tie-breaking.
* `PaperLib.FirstPriceAuction.interimWinProb`: interim probability of winning with bid `b` against
  `n - 1` i.i.d. opponents playing `β`.
* `PaperLib.FirstPriceAuction.interimUtility`: interim expected utility of bidding `b` at value `v`.
* `PaperLib.FirstPriceAuction.IsBiddingStrategy`, `PaperLib.FirstPriceAuction.IsNoOverbidding`,
  `PaperLib.FirstPriceAuction.IsSymmetricApproxBNE`, `PaperLib.FirstPriceAuction.IsSymmetricBNE`:
  strategy validity, no-overbidding, and `ε`-approximate / exact symmetric Bayes–Nash equilibria.
* `PaperLib.FirstPriceAuction.supportInf`: leftmost point `sInf μ.support` of the value support.
* `PaperLib.FirstPriceAuction.canonicalStrategy`: Riley–Samuelson / Milgrom–Weber canonical
  equilibrium strategy `β*` for continuous bids.
* `PaperLib.FirstPriceAuction.measureOfContinuousCDF`: atomless probability measure on `[0, 1]`
  associated to a continuous cumulative distribution function on `[0, 1]`.

## Main results

* `PaperLib.FirstPriceAuction.interimUtility_eq_sub_mul_interimWinProb`: factorization
  `interimUtility n μ β b v = (v - b) * interimWinProb n μ β b`.
* `PaperLib.FirstPriceAuction.playerInterimUtility_eq_interimUtility`: coordinate invariance of
  interim utility across all `i : Fin n`.
* `PaperLib.FirstPriceAuction.interimWinProb_eq_pow_of_tie_ae_zero`: when ties at `b` have `μ`-null
  measure, `interimWinProb n μ β b = (μ.real {y | β y ≤ b}) ^ (n - 1)`.
* `PaperLib.FirstPriceAuction.continuous_canonicalStrategy`,
  `PaperLib.FirstPriceAuction.monotone_canonicalStrategy`,
  `PaperLib.FirstPriceAuction.isNoOverbidding_canonicalStrategy`,
  `PaperLib.FirstPriceAuction.isSymmetricBNE_canonicalStrategy`: analytic regularity and exact
  equilibrium optimality of `canonicalStrategy`.
* `PaperLib.FirstPriceAuction.measureOfContinuousCDF_spec`: characterization of the Stieltjes
  measure induced by a continuous CDF on `[0, 1]`.

## References

* W. Vickrey (1961), *Counterspeculation, Auctions, and Competitive Sealed Tenders*, Journal of
  Finance 16(1), 8–37, `doi:10.1111/j.1540-6261.1961.tb02789.x`.
* J. G. Riley and W. F. Samuelson (1981), *Optimal Auctions*, American Economic Review 71(3),
  381–392.
* P. R. Milgrom and R. J. Weber (1982), *A Theory of Auctions and Competitive Bidding*,
  Econometrica 50(5), 1089–1122, `doi:10.2307/1911865`.
* V. Krishna (2009), *Auction Theory*, 2nd ed., Academic Press, Chapter 2, §2.3.
* Aris Filos-Ratsikas, Yiannis Giannakopoulos, Alexandros Hollender, Charalampos Kokkalis,
  *Efficient Equilibrium Computation in Symmetric First-Price Auctions*, arXiv:2603.24317 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace PaperLib.FirstPriceAuction

/-! ### 1. Ex-post uniform tie-breaking utilities -/

section ExPost

variable {ι : Type*}

/-- The set of highest bidders `W(b) = argmax_j b_j` for a bid profile `b : ι → ℝ`. -/
def winners (b : ι → ℝ) : Set ι :=
  {i : ι | ∀ j, b j ≤ b i}

/-- Membership in `winners b` means bidding at least as high as every bidder. -/
theorem mem_winners_iff {b : ι → ℝ} {i : ι} :
    i ∈ winners b ↔ ∀ j, b j ≤ b i := by
  rfl

/-- Any two winning bidders submit the same highest bid. -/
theorem eq_of_mem_winners {b : ι → ℝ} {i j : ι}
    (hi : i ∈ winners b) (hj : j ∈ winners b) : b i = b j :=
  le_antisymm (hj i) (hi j)

/-- On a finite nonempty bidder set, at least one bidder achieves the maximum bid. -/
theorem winners_nonempty [Finite ι] [Nonempty ι] (b : ι → ℝ) :
    (winners b).Nonempty := by
  classical
  have hfin : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  exact ⟨i₀, fun j ↦ hi₀ j (Finset.mem_univ j)⟩

/-- On a finite nonempty bidder set, the number of tied highest bidders is positive. -/
theorem ncard_winners_pos [Finite ι] [Nonempty ι] (b : ι → ℝ) :
    0 < (winners b).ncard :=
  (Set.ncard_pos (Set.toFinite _)).mpr (winners_nonempty b)

/-- Ex-post utility of bidder `i` with true value `v` at bid profile `b` under uniform random
tie-breaking: `(v - b i) / |W(b)|` if `i ∈ W(b)`, and `0` otherwise. -/
noncomputable def exPostUtility (b : ι → ℝ) (i : ι) (v : ℝ) : ℝ :=
  @ite ℝ (i ∈ winners b) (Classical.propDecidable _)
    ((v - b i) / ((winners b).ncard : ℝ)) 0

/-- Ex-post utility of a winning bidder equals `(v - b i) / (winners b).ncard`. -/
theorem exPostUtility_of_mem {b : ι → ℝ} {i : ι} (hi : i ∈ winners b) (v : ℝ) :
    exPostUtility b i v = (v - b i) / ((winners b).ncard : ℝ) := by
  classical
  simp [exPostUtility, hi]

/-- Ex-post utility of a non-winning bidder is `0`. -/
@[simp]
theorem exPostUtility_of_notMem {b : ι → ℝ} {i : ι} (hi : i ∉ winners b) (v : ℝ) :
    exPostUtility b i v = 0 := by
  classical
  simp [exPostUtility, hi]

/-- A strictly highest bidder wins alone and receives ex-post utility `v - b i`. -/
theorem exPostUtility_of_strict_max {b : ι → ℝ} {i : ι}
    (hmax : ∀ j, j ≠ i → b j < b i) (v : ℝ) :
    exPostUtility b i v = v - b i := by
  have hw : winners b = {i} := by
    ext j
    simp only [mem_winners_iff, mem_singleton_iff]
    refine ⟨fun hj ↦ ?_, fun hji k ↦ ?_⟩
    · by_contra hne
      exact (hmax j hne).not_ge (hj i)
    · subst hji
      rcases eq_or_ne k j with rfl | hne
      · exact le_rfl
      · exact (hmax k hne).le
  have hi : i ∈ winners b := by simp [hw]
  rw [exPostUtility_of_mem hi, hw, Set.ncard_singleton, Nat.cast_one, div_one]

/-- Ex-post utility is preserved under any bijection of the bidder index set. -/
theorem exPostUtility_comp_equiv {κ : Type*} (e : κ ≃ ι) (b : ι → ℝ) (k : κ) (v : ℝ) :
    exPostUtility (b ∘ e) k v = exPostUtility b (e k) v := by
  classical
  have hmem : ∀ j, j ∈ winners (b ∘ e) ↔ e j ∈ winners b := fun j ↦ by
    simp only [mem_winners_iff, Function.comp_apply]
    exact ⟨fun h x ↦ by simpa using h (e.symm x), fun h x ↦ h (e x)⟩
  have himg : e '' winners (b ∘ e) = winners b := by
    ext x
    simp only [mem_image, hmem]
    exact ⟨fun ⟨_, hj, hje⟩ ↦ hje ▸ hj, fun hx ↦ ⟨e.symm x, by simpa using hx,
      e.apply_symm_apply x⟩⟩
  have hcard : (winners (b ∘ e)).ncard = (winners b).ncard := by
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
  by_cases hk : k ∈ winners (b ∘ e)
  · rw [exPostUtility_of_mem hk, exPostUtility_of_mem ((hmem k).mp hk), hcard, Function.comp_apply]
  · rw [exPostUtility_of_notMem hk, exPostUtility_of_notMem (mt (hmem k).mpr hk)]

end ExPost

/-! ### 2. Opponent win shares, interim utilities, and symmetric BNE -/

section Interim

/-- Winning probability share of a bidder submitting `b` against `m` opponent bids `y : Fin m → ℝ`
under uniform tie-breaking: `1 / (|{j | y j = b}| + 1)` if `∀ j, y j ≤ b`, and `0` otherwise. -/
noncomputable def opponentWinShare {m : ℕ} (b : ℝ) (y : Fin m → ℝ) : ℝ :=
  @ite ℝ (∀ j, y j ≤ b) (Classical.propDecidable _)
    (1 / (({j : Fin m | y j = b}.ncard + 1 : ℕ) : ℝ)) 0

/-- When all opponent bids are at most `b`, `opponentWinShare b y` splits the win equally among the
`1 + |{j | y j = b}|` tied highest bidders. -/
theorem opponentWinShare_of_forall_le {m : ℕ} {b : ℝ} {y : Fin m → ℝ}
    (h : ∀ j, y j ≤ b) :
    opponentWinShare b y = 1 / (({j : Fin m | y j = b}.ncard + 1 : ℕ) : ℝ) := by
  classical
  simp [opponentWinShare, h]

/-- When some opponent bids strictly above `b`, `opponentWinShare b y = 0`. -/
theorem opponentWinShare_of_not_forall_le {m : ℕ} {b : ℝ} {y : Fin m → ℝ}
    (h : ¬∀ j, y j ≤ b) :
    opponentWinShare b y = 0 := by
  classical
  simp [opponentWinShare, h]

/-- `opponentWinShare` lies in `[0, 1]`. -/
theorem opponentWinShare_nonneg {m : ℕ} (b : ℝ) (y : Fin m → ℝ) :
    0 ≤ opponentWinShare b y := by
  classical
  simp only [opponentWinShare]
  split_ifs
  · positivity
  · exact le_rfl

/-- `opponentWinShare` is at most `1`. -/
theorem opponentWinShare_le_one {m : ℕ} (b : ℝ) (y : Fin m → ℝ) :
    opponentWinShare b y ≤ 1 := by
  classical
  simp only [opponentWinShare]
  split_ifs
  · rw [div_le_one (by positivity)]
    exact_mod_cast Nat.le_add_left 1 _
  · exact zero_le_one

/-- For bidder `0 : Fin (m + 1)` bidding `b` against opponent bids `y : Fin m → ℝ`, the ex-post
utility factors as `(v - b) * opponentWinShare b y`. -/
theorem exPostUtility_cons_zero {m : ℕ} (b : ℝ) (y : Fin m → ℝ) (v : ℝ) :
    exPostUtility (Fin.cons b y) 0 v = (v - b) * opponentWinShare b y := by
  classical
  have h0 : (0 : Fin (m + 1)) ∈ winners (Fin.cons b y) ↔ ∀ j : Fin m, y j ≤ b := by
    simp only [mem_winners_iff, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, le_rfl, true_and]
  by_cases hall : ∀ j : Fin m, y j ≤ b
  · have hmem : (0 : Fin (m + 1)) ∈ winners (Fin.cons b y) := h0.mpr hall
    have hset : winners (Fin.cons b y) = insert 0 (Fin.succ '' {j : Fin m | y j = b}) := by
      ext k
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp [hmem]
      · simp only [mem_winners_iff, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
          mem_insert_iff, Fin.succ_ne_zero, false_or, mem_image, mem_ofPred_eq,
          Fin.succ_inj, exists_eq_right]
        exact ⟨fun ⟨h1, _⟩ ↦ le_antisymm (hall j) h1,
          fun hjb ↦ ⟨hjb.ge, fun r ↦ (hall r).trans hjb.symm.le⟩⟩
    have hnotmem : (0 : Fin (m + 1)) ∉ Fin.succ '' {j : Fin m | y j = b} := by
      rintro ⟨j, -, hj⟩
      exact Fin.succ_ne_zero j hj
    have hcard : (winners (Fin.cons b y)).ncard = {j : Fin m | y j = b}.ncard + 1 := by
      rw [hset, Set.ncard_insert_of_notMem hnotmem (Set.toFinite _),
        Set.ncard_image_of_injective _ (Fin.succ_injective m)]
    rw [exPostUtility_of_mem hmem, opponentWinShare_of_forall_le hall, Fin.cons_zero, hcard,
      mul_one_div]
  · have hnot : (0 : Fin (m + 1)) ∉ winners (Fin.cons b y) := mt h0.mp hall
    rw [exPostUtility_of_notMem hnot, opponentWinShare_of_not_forall_le hall, mul_zero]

/-- Interim probability of winning (including uniform tie resolution) when submitting bid `b`
against `n - 1` i.i.d. opponents drawn from `μ` and playing strategy `β`. -/
noncomputable def interimWinProb (n : ℕ) (μ : Measure ℝ) (β : ℝ → ℝ) (b : ℝ) : ℝ :=
  ∫ w : Fin (n - 1) → ℝ, opponentWinShare b (fun j ↦ β (w j)) ∂Measure.pi (fun _ ↦ μ)

/-- Integral formula for `interimWinProb` over the `(n - 1)`-fold product prior. -/
theorem interimWinProb_eq_integral_opponentWinShare (n : ℕ) (μ : Measure ℝ)
    (β : ℝ → ℝ) (b : ℝ) :
    interimWinProb n μ β b =
      ∫ w : Fin (n - 1) → ℝ, opponentWinShare b (fun j ↦ β (w j)) ∂Measure.pi (fun _ ↦ μ) := by
  rfl

/-- Interim expected utility of a bidder with true value `v` submitting bid `b` in an `n`-bidder
symmetric first-price auction with prior `μ` and opponent strategy `β`. -/
noncomputable def interimUtility (n : ℕ) (μ : Measure ℝ) (β : ℝ → ℝ) (b v : ℝ) : ℝ :=
  ∫ w : Fin (n - 1) → ℝ,
    exPostUtility (Fin.cons b (fun j ↦ β (w j))) 0 v ∂Measure.pi (fun _ ↦ μ)

/-- Bidder-indexed interim expected utility for bidder `i : ι` over the full product prior
`Measure.pi (fun _ : ι ↦ μ)`. -/
noncomputable def playerInterimUtility {ι : Type*} [Fintype ι] (μ : Measure ℝ) (β : ℝ → ℝ)
    (i : ι) (b v : ℝ) : ℝ :=
  ∫ w : ι → ℝ,
    exPostUtility (@Function.update ι (fun _ ↦ ℝ) (Classical.decEq ι) (fun j ↦ β (w j)) i b) i v
    ∂Measure.pi (fun _ ↦ μ)

/-- Interim expected utility factors into payoff-if-winning `v - b` times `interimWinProb`. -/
theorem interimUtility_eq_sub_mul_interimWinProb (n : ℕ) (μ : Measure ℝ) (β : ℝ → ℝ) (b v : ℝ) :
    interimUtility n μ β b v = (v - b) * interimWinProb n μ β b := by
  simp only [interimUtility, interimWinProb, exPostUtility_cons_zero]
  exact integral_const_mul (v - b) _

/-- `interimWinProb` is nonnegative. -/
theorem interimWinProb_nonneg (n : ℕ) (μ : Measure ℝ) (β : ℝ → ℝ) (b : ℝ) :
    0 ≤ interimWinProb n μ β b :=
  integral_nonneg fun w ↦ opponentWinShare_nonneg b (fun j ↦ β (w j))

/-- For any probability measure `μ` and measurable strategy `β`, `opponentWinShare` is integrable
under the product measure `Measure.pi (fun _ ↦ μ)`. -/
theorem integrable_opponentWinShare (m : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {β : ℝ → ℝ} (hβ : AEMeasurable β μ) (b : ℝ) :
    Integrable (fun w : Fin m → ℝ ↦ opponentWinShare b (fun j ↦ β (w j)))
      (Measure.pi fun _ ↦ μ) := by
  classical
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin m ↦ μ) := inferInstance
  have hmeas_y : ∀ j : Fin m, AEMeasurable (fun w : Fin m → ℝ ↦ β (w j))
      (Measure.pi fun _ ↦ μ) := fun j ↦
    hβ.comp_quasiMeasurePreserving
      (MeasureTheory.measurePreserving_eval (fun _ ↦ μ) j).quasiMeasurePreserving
  have h_eq : (fun w : Fin m → ℝ ↦ opponentWinShare b (fun j ↦ β (w j))) =
      ∑ T ∈ (Finset.univ : Finset (Fin m)).powerset,
        (Set.univ.pi fun j : Fin m ↦ if j ∈ T then {x | x = b} else {x | x < b}).indicator
          (fun _ ↦ (1 : ℝ) / ((T.card + 1 : ℕ) : ℝ)) ∘ (fun w j ↦ β (w j)) := by
    ext w
    simp only [Finset.sum_apply, Function.comp_apply]
    by_cases hall : ∀ j : Fin m, β (w j) ≤ b
    · set T₀ : Finset (Fin m) := Finset.univ.filter fun j ↦ β (w j) = b
      rw [Finset.sum_eq_single T₀]
      · have hmem : (fun j ↦ β (w j)) ∈ Set.univ.pi
            (fun j ↦ if j ∈ T₀ then {x | x = b} else {x | x < b}) := by
          intro j _
          by_cases hj : β (w j) = b
          · simp [T₀, hj]
          · simp [T₀, hj, lt_of_le_of_ne (hall j) hj]
        have hcard : {j : Fin m | β (w j) = b}.ncard = T₀.card := by
          rw [← Set.ncard_coe_finset]
          congr 1
          ext j
          simp [T₀]
        rw [opponentWinShare_of_forall_le hall, hcard, Set.indicator_of_mem hmem]
      · intro T _ hne
        have hnotmem : (fun j ↦ β (w j)) ∉ Set.univ.pi
            (fun j ↦ if j ∈ T then {x | x = b} else {x | x < b}) := by
          intro hmem
          apply hne
          ext j
          have hj := hmem j (mem_univ j)
          simp only [T₀, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hjt : j ∈ T
          · simp only [hjt, ↓reduceIte, mem_ofPred_eq] at hj
            exact ⟨fun _ ↦ hj, fun _ ↦ hjt⟩
          · simp only [hjt, ↓reduceIte, mem_ofPred_eq] at hj
            exact ⟨fun hf ↦ False.elim (hjt hf), fun h ↦ False.elim (hj.ne h)⟩
        exact Set.indicator_of_notMem hnotmem _
      · simp
    · rw [opponentWinShare_of_not_forall_le hall]
      symm
      refine Finset.sum_eq_zero fun T _ ↦ ?_
      have hnotmem : (fun j ↦ β (w j)) ∉ Set.univ.pi
          (fun j ↦ if j ∈ T then {x | x = b} else {x | x < b}) := by
        intro hmem
        apply hall
        intro j
        have hj := hmem j (mem_univ j)
        by_cases hjt : j ∈ T
        · simp only [hjt, ↓reduceIte, mem_ofPred_eq] at hj
          exact hj.le
        · simp only [hjt, ↓reduceIte, mem_ofPred_eq] at hj
          exact hj.le
      exact Set.indicator_of_notMem hnotmem _
  rw [h_eq]
  refine integrable_finsetSum' _ fun T _ ↦ ?_
  have hset_pre : ((fun w (j : Fin m) ↦ β (w j)) ⁻¹'
      Set.univ.pi (fun j ↦ if j ∈ T then {x : ℝ | x = b} else {x : ℝ | x < b})) =
      Set.univ.pi (fun j ↦ β ⁻¹' (if j ∈ T then {x : ℝ | x = b} else {x : ℝ | x < b})) := by
    ext w
    simp
  have hnull : NullMeasurableSet
      (Set.univ.pi fun j : Fin m ↦ β ⁻¹' (if j ∈ T then {x : ℝ | x = b} else {x : ℝ | x < b}))
      (Measure.pi fun _ ↦ μ) := by
    have h1 : ∀ j : Fin m, NullMeasurableSet
        ((fun w : Fin m → ℝ ↦ β (w j)) ⁻¹'
          (if j ∈ T then {x : ℝ | x = b} else {x : ℝ | x < b}))
        (Measure.pi fun _ ↦ μ) := fun j ↦ by
      split_ifs
      · exact (hmeas_y j).nullMeasurable (measurableSet_singleton b)
      · exact (hmeas_y j).nullMeasurable measurableSet_Iio
    convert NullMeasurableSet.iInter h1 using 1
    ext w
    simp
  have hind_eq : ((Set.univ.pi fun j : Fin m ↦ if j ∈ T then {x | x = b} else {x | x < b}).indicator
        (fun _ ↦ (1 : ℝ) / ((T.card + 1 : ℕ) : ℝ)) ∘ fun w j ↦ β (w j)) =
      (Set.univ.pi fun j : Fin m ↦ β ⁻¹' (if j ∈ T then {x | x = b} else {x | x < b})).indicator
        (fun _ ↦ (1 : ℝ) / ((T.card + 1 : ℕ) : ℝ)) := by
    funext w
    dsimp only [Function.comp_apply]
    by_cases hw : (fun j ↦ β (w j)) ∈
        Set.univ.pi (fun j : Fin m ↦ if j ∈ T then {x | x = b} else {x | x < b})
    · have hw' : w ∈ Set.univ.pi (fun j : Fin m ↦
          β ⁻¹' (if j ∈ T then {x | x = b} else {x | x < b})) := by
        rwa [← hset_pre]
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw']
    · have hw' : w ∉ Set.univ.pi (fun j : Fin m ↦
          β ⁻¹' (if j ∈ T then {x | x = b} else {x | x < b})) := by
        rwa [← hset_pre]
      rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
  rw [hind_eq]
  exact (integrable_const _).indicator₀ hnull

/-- `interimWinProb` is at most `1` under a probability prior. -/
theorem interimWinProb_le_one (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (β : ℝ → ℝ) (b : ℝ) :
    interimWinProb n μ β b ≤ 1 := by
  by_cases hint : Integrable (fun w : Fin (n - 1) → ℝ ↦ opponentWinShare b (fun j ↦ β (w j)))
      (Measure.pi fun _ ↦ μ)
  · calc interimWinProb n μ β b
        ≤ ∫ _ : Fin (n - 1) → ℝ, (1 : ℝ) ∂Measure.pi (fun _ ↦ μ) :=
          integral_mono hint (integrable_const 1) fun w ↦ opponentWinShare_le_one b _
      _ = 1 := by simp
  · simp [interimWinProb, integral_undef hint]

/-- Symmetry of interim utility: for every bidder `i : Fin n` (`1 ≤ n`), `playerInterimUtility`
equals `interimUtility`. -/
theorem playerInterimUtility_eq_interimUtility {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (β : ℝ → ℝ) (i : Fin n) (b v : ℝ) :
    playerInterimUtility μ β i b v = interimUtility n μ β b v := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, m + 1 = n := ⟨n - 1, by omega⟩
  let decFin : DecidableEq (Fin (m + 1)) := Classical.decEq (Fin (m + 1))
  let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 i
  let pe : (Fin (m + 1) → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e.symm
  have hmp : MeasurePreserving pe
      (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ μ) e.symm
  let splitEquiv : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0
  have hmp_split : MeasurePreserving splitEquiv.symm
      (μ.prod (Measure.pi fun _ : Fin m ↦ μ)) (Measure.pi fun _ : Fin (m + 1) ↦ μ) :=
    (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).symm
  have hstep1 : playerInterimUtility μ β i b v =
      ∫ w : Fin (m + 1) → ℝ,
        exPostUtility (@Function.update (Fin (m + 1)) (fun _ ↦ ℝ) decFin
          (fun j ↦ β (w j)) 0 b) 0 v ∂Measure.pi (fun _ ↦ μ) := by
    simp only [playerInterimUtility]
    rw [← hmp.integral_comp']
    congr 1 with w
    have hpe : ∀ j : Fin (m + 1), pe w j = w (e j) := fun j ↦ by
      simp [pe, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have hupd : (@Function.update (Fin (m + 1)) (fun _ ↦ ℝ) decFin
          (fun j ↦ β (pe w j)) i b) ∘ e =
        @Function.update (Fin (m + 1)) (fun _ ↦ ℝ) decFin (fun j ↦ β (w j)) 0 b := by
      ext j
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [e]
      · have hej : e j ≠ i := fun h ↦
          hj0 (e.injective (h.trans (Equiv.swap_apply_left 0 i).symm))
        simp only [Function.comp_apply, Function.update_of_ne hj0, Function.update_of_ne hej, hpe]
        rw [show e (e j) = j from Equiv.swap_apply_self 0 i j]
    have hex := exPostUtility_comp_equiv e
      (@Function.update (Fin (m + 1)) (fun _ ↦ ℝ) decFin (fun j ↦ β (pe w j)) i b) 0 v
    have he0 : e 0 = i := Equiv.swap_apply_left 0 i
    rw [hupd, he0] at hex
    exact hex.symm
  rw [hstep1, ← hmp_split.integral_comp']
  have hconst : (fun p : ℝ × (Fin m → ℝ) ↦
        exPostUtility (@Function.update (Fin (m + 1)) (fun _ ↦ ℝ) decFin
          (fun j ↦ β (splitEquiv.symm p j)) 0 b) 0 v) =
      fun p ↦ (1 : ℝ) * exPostUtility (Fin.cons b (fun j ↦ β (p.2 j))) 0 v := by
    ext ⟨x, y⟩
    rw [one_mul]
    congr 1
    ext j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simp [splitEquiv]
    · simp [splitEquiv]
  rw [hconst, MeasureTheory.integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ))
    (g := fun y : Fin m → ℝ ↦ exPostUtility (Fin.cons b (fun j ↦ β (y j))) 0 v)]
  simp [interimUtility]

/-- A pure bidding strategy maps `[0, 1]` into the bidding space `B`. -/
@[expose]
def IsBiddingStrategy (B : Set ℝ) (β : ℝ → ℝ) : Prop :=
  ∀ v ∈ Icc (0 : ℝ) 1, β v ∈ B

/-- A bidding strategy satisfies no-overbidding if `β v ≤ v` for all `v ∈ [0, 1]`. -/
@[expose]
def IsNoOverbidding (β : ℝ → ℝ) : Prop :=
  ∀ v ∈ Icc (0 : ℝ) 1, β v ≤ v

/-- An `ε`-approximate symmetric Bayes–Nash equilibrium (`ε-BNE`) of an `n`-bidder first-price
auction with value prior `μ` and bidding space `B`: `β` is almost everywhere measurable under
`μ`, maps both `[0, 1]` and `μ.support` into `B`, and no admissible deviation improves interim
expected utility by more than `ε`. All compared payoffs must be integrable, so the Bochner
integral's default of zero for nonintegrable payoffs does not certify an equilibrium. -/
@[expose]
def IsSymmetricApproxBNE (n : ℕ) (μ : Measure ℝ) (B : Set ℝ) (ε : ℝ) (β : ℝ → ℝ) : Prop :=
  IsBiddingStrategy B β ∧ AEMeasurable β μ ∧
    (∀ v ∈ μ.support, β v ∈ B) ∧
    (∀ v ∈ μ.support, ∀ b ∈ B,
      Integrable (fun w : Fin (n - 1) → ℝ ↦
        exPostUtility (Fin.cons b (fun j ↦ β (w j))) 0 v) (Measure.pi fun _ ↦ μ)) ∧
    ∀ v ∈ μ.support, ∀ b ∈ B, interimUtility n μ β b v - ε ≤ interimUtility n μ β (β v) v

/-- An exact (`0`-approximate) symmetric Bayes–Nash equilibrium of the first-price auction. -/
abbrev IsSymmetricBNE (n : ℕ) (μ : Measure ℝ) (B : Set ℝ) (β : ℝ → ℝ) : Prop :=
  IsSymmetricApproxBNE n μ B 0 β

/-- Monotonicity of `ε`-BNE in the approximation error `ε`. -/
theorem IsSymmetricApproxBNE.mono {n : ℕ} {μ : Measure ℝ} {B : Set ℝ} {ε₁ ε₂ : ℝ} {β : ℝ → ℝ}
    (h : IsSymmetricApproxBNE n μ B ε₁ β) (hε : ε₁ ≤ ε₂) :
    IsSymmetricApproxBNE n μ B ε₂ β := by
  rcases h with ⟨hstrat, hmeas, hfeasible, hpay, hineq⟩
  exact ⟨hstrat, hmeas, hfeasible, hpay, fun v hv b hb ↦
    (sub_le_sub_left hε _).trans (hineq v hv b hb)⟩

end Interim

/-! ### 3. Tie-free interim winning probability and support infimum -/

section SupportAndTieFree

/-- When ties `β y = b` occur with `μ`-measure zero, `interimWinProb n μ β b` equals
`(μ.real {y | β y ≤ b}) ^ (n - 1)`. -/
theorem interimWinProb_eq_pow_of_tie_ae_zero (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {β : ℝ → ℝ} (hβ : AEMeasurable β μ) {b : ℝ} (htie : μ {y : ℝ | β y = b} = 0) :
    interimWinProb n μ β b = (μ.real {y : ℝ | β y ≤ b}) ^ (n - 1) := by
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin (n - 1) ↦ μ) := inferInstance
  have hae_y : ∀ᵐ y ∂μ, β y ≠ b := by
    rw [ae_iff]
    simpa using htie
  have hnotie_j : ∀ j : Fin (n - 1),
      ∀ᵐ w ∂Measure.pi (fun _ : Fin (n - 1) ↦ μ), β (w j) ≠ b := fun j ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin (n - 1) ↦ μ) j).quasiMeasurePreserving
      |>.tendsto_ae.eventually hae_y
  have hnotie : ∀ᵐ w ∂Measure.pi (fun _ : Fin (n - 1) ↦ μ), ∀ j, β (w j) ≠ b :=
    eventually_all.mpr hnotie_j
  let M : Set ℝ := toMeasurable μ {y : ℝ | β y ≤ b}
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable μ _
  have hnull : NullMeasurableSet {y : ℝ | β y ≤ b} μ :=
    hβ.nullMeasurable measurableSet_Iic
  have hM_ae_y : ∀ᵐ y ∂μ, (y ∈ M ↔ β y ≤ b) :=
    hnull.toMeasurable_ae_eq.mono fun y hy ↦ by simpa [M] using hy
  have hM_ae : ∀ᵐ w ∂Measure.pi (fun _ : Fin (n - 1) ↦ μ), ∀ j, w j ∈ M ↔ β (w j) ≤ b :=
    eventually_all.mpr fun j ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin (n - 1) ↦ μ) j).quasiMeasurePreserving
        |>.tendsto_ae.eventually hM_ae_y
  have hae : (fun w : Fin (n - 1) →
    ℝ ↦ opponentWinShare b (fun j ↦ β (w j))) =ᵐ[Measure.pi fun _ ↦ μ]
      (Set.univ.pi fun _ : Fin (n - 1) ↦ M).indicator 1 := by
    filter_upwards [hnotie, hM_ae] with w hw hMw
    classical
    by_cases hall : ∀ j : Fin (n - 1), β (w j) ≤ b
    · have hempty : {j : Fin (n - 1) | β (w j) = b} = ∅ := by
        ext j; simp [hw j]
      have hmem : w ∈ Set.univ.pi (fun _ ↦ M) := fun j _ ↦ (hMw j).mpr (hall j)
      simp [opponentWinShare, hall, hempty, hmem]
    · have hnotmem : w ∉ Set.univ.pi (fun _ ↦ M) :=
        fun h ↦ hall fun j ↦ (hMw j).mp (h j trivial)
      simp [opponentWinShare, hall, hnotmem]
  have hM_pi_meas : MeasurableSet (Set.univ.pi fun _ : Fin (n - 1) ↦ M) :=
    MeasurableSet.univ_pi fun _ ↦ hM_meas
  rw [interimWinProb, integral_congr_ae hae, integral_indicator_one hM_pi_meas, measureReal_def,
    Measure.pi_pi, Finset.prod_const, Finset.card_fin, measure_toMeasurable, ENNReal.toReal_pow,
    ← measureReal_def]

/-- Leftmost point `v̲ = inf supp(μ)` of the support of a value distribution `μ`. -/
noncomputable def supportInf (μ : Measure ℝ) : ℝ :=
  sInf μ.support

/-- The support of a probability measure on `ℝ` is nonempty. -/
theorem support_nonempty (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ.support.Nonempty :=
  μ.nonempty_support (NeZero.ne μ)

/-- If `μ.support ⊆ [0, 1]`, then `supportInf μ ∈ μ.support`. -/
theorem supportInf_mem_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) :
    supportInf μ ∈ μ.support :=
  μ.isClosed_support.csInf_mem (support_nonempty μ) ⟨0, fun _ hx ↦ (hsupp hx).1⟩

/-- `0 ≤ supportInf μ` when `μ.support ⊆ [0, 1]`. -/
theorem supportInf_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) :
    0 ≤ supportInf μ :=
  (hsupp (supportInf_mem_support hsupp)).1

/-- `supportInf μ ≤ 1` when `μ.support ⊆ [0, 1]`. -/
theorem supportInf_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) :
    supportInf μ ≤ 1 :=
  (hsupp (supportInf_mem_support hsupp)).2

/-- For an atomless probability measure supported in `[0, 1]`, `supportInf μ < 1`. -/
theorem supportInf_lt_one {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) :
    supportInf μ < 1 := by
  refine lt_of_le_of_ne (supportInf_le_one hsupp) fun heq ↦ ?_
  have hsub : μ.support ⊆ {1} := by
    intro x hx
    have hge : supportInf μ ≤ x := csInf_le ⟨0, fun _ hy ↦ (hsupp hy).1⟩ hx
    exact mem_singleton_iff.mpr (le_antisymm (hsupp hx).2 (heq ▸ hge))
  have hzero : μ {1}ᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hsub) μ.measure_compl_support
  have huniv : μ Set.univ = 0 := by
    have : (Set.univ : Set ℝ) = {1} ∪ {1}ᶜ := (union_compl_self {1}).symm
    rw [this, measure_union_null (measure_singleton 1) hzero]
  exact one_ne_zero ((measure_univ (μ := μ)).symm.trans huniv)

/-- For an atomless probability prior supported in `[0, 1]`, `cdf μ x = 0` for all
`x ≤ supportInf μ`. -/
theorem cdf_eq_zero_of_le_supportInf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) {x : ℝ}
    (hx : x ≤ supportInf μ) :
    cdf μ x = 0 := by
  apply Measure.cdf_eq_zero_of_measure_Iio_eq_zero μ
  have hsub : Iio x ⊆ μ.supportᶜ := fun y hy hys ↦ by
    have hle : supportInf μ ≤ y := csInf_le ⟨0, fun _ hz ↦ (hsupp hz).1⟩ hys
    exact (lt_of_lt_of_le hy hx).not_ge hle
  exact measure_mono_null hsub μ.measure_compl_support

/-- In particular, `cdf μ 0 = 0` for an atomless probability prior supported in `[0, 1]`. -/
theorem cdf_zero_of_support_subset {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) :
    cdf μ 0 = 0 :=
  cdf_eq_zero_of_le_supportInf hsupp (supportInf_nonneg hsupp)

/-- For any probability prior supported in `[0, 1]`, `0 < cdf μ x` whenever `supportInf μ < x`. -/
theorem cdf_pos_of_supportInf_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) {x : ℝ} (hx : supportInf μ < x) :
    0 < cdf μ x :=
  Measure.cdf_pos_of_mem_support_of_lt μ (supportInf_mem_support hsupp) hx

/-- For any probability prior supported in `[0, 1]`, `cdf μ x = 1` whenever `1 ≤ x`. -/
theorem cdf_eq_one_of_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) {x : ℝ} (hx : 1 ≤ x) :
    cdf μ x = 1 := by
  apply Measure.cdf_eq_one_of_ae_le μ
  rw [ae_iff]
  have hsub : {y : ℝ | ¬y ≤ x} ⊆ μ.supportᶜ := by
    intro y hy hys
    exact hy ((hsupp hys).2.trans hx)
  exact measure_mono_null hsub μ.measure_compl_support

/-- When `μ` is supported in `[0, 1]`, a monotone strategy on `[0, 1]` is `μ`-a.e. measurable. -/
theorem aemeasurable_of_monotoneOn {μ : Measure ℝ}
    (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) {β : ℝ → ℝ} (hβ : MonotoneOn β (Icc (0 : ℝ) 1)) :
    AEMeasurable β μ := by
  let g : ℝ → ℝ := fun x ↦ β (projIcc (0 : ℝ) 1 zero_le_one x)
  have hg_mono : Monotone g := fun x y hxy ↦
    hβ (Subtype.prop _) (Subtype.prop _) (monotone_projIcc zero_le_one hxy)
  refine hg_mono.measurable.aemeasurable.congr ?_
  have hae : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact measure_mono_null (compl_subset_compl.mpr hsupp) μ.measure_compl_support
  filter_upwards [hae] with x hx
  simp [g, projIcc_of_mem zero_le_one hx]

end SupportAndTieFree

/-! ### 4. Canonical CCFPA equilibrium strategy and exact BNE theorem -/

section CanonicalCCFPA

/-- The canonical symmetric equilibrium strategy of the continuous-bid first-price auction:
`β*(v) = v` for `v ≤ v̲`, and `β*(v) = v - (∫_{v̲}^v F(t)^(n-1) dt) / F(v)^(n-1)` for `v > v̲`. -/
noncomputable def canonicalStrategy (n : ℕ) (μ : Measure ℝ) (v : ℝ) : ℝ :=
  if v ≤ supportInf μ then v
  else v - (∫ t in supportInf μ..v, (cdf μ t) ^ (n - 1)) / (cdf μ v) ^ (n - 1)

/-- Below or at `supportInf μ`, `canonicalStrategy` equals the identity. -/
theorem canonicalStrategy_of_le_supportInf (n : ℕ) (μ : Measure ℝ) {v : ℝ}
    (hv : v ≤ supportInf μ) :
    canonicalStrategy n μ v = v := by
  simp [canonicalStrategy, hv]

/-- Strictly above `supportInf μ`, `canonicalStrategy` is given by the Riley–Samuelson shading
integral. -/
theorem canonicalStrategy_of_supportInf_lt (n : ℕ) (μ : Measure ℝ) {v : ℝ}
    (hv : supportInf μ < v) :
    canonicalStrategy n μ v =
      v - (∫ t in supportInf μ..v, (cdf μ t) ^ (n - 1)) / (cdf μ v) ^ (n - 1) := by
  simp [canonicalStrategy, not_le.mpr hv]

private lemma intervalIntegrable_cdf_pow (n : ℕ) (μ : Measure ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ (cdf μ t) ^ (n - 1)) volume a b := by
  have hmono : Monotone fun t ↦ (cdf μ t) ^ (n - 1) :=
    fun x y hxy ↦ pow_le_pow_left₀ (cdf_nonneg μ x) (monotone_cdf μ hxy) _
  exact hmono.intervalIntegrable

/-- Fundamental payment-shading identity: `(cdf μ v)^(n - 1) * (v - canonicalStrategy n μ v)`
equals `∫ t in supportInf μ..v, (cdf μ t)^(n - 1)` for all `v ≥ supportInf μ`, and equals
`∫ t in 0..v, (cdf μ t)^(n - 1)` for all `v ≥ 0` when `n ≥ 2`. -/
theorem cdf_pow_mul_sub_canonicalStrategy {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1)
    {v : ℝ} (hv : 0 ≤ v) :
    (cdf μ v) ^ (n - 1) * (v - canonicalStrategy n μ v) =
      ∫ t in (0 : ℝ)..v, (cdf μ t) ^ (n - 1) := by
  have hm : n - 1 ≠ 0 := by omega
  rcases le_or_gt v (supportInf μ) with hle | hgt
  · rw [canonicalStrategy_of_le_supportInf n μ hle, sub_self, mul_zero]
    symm
    have hcongr : EqOn (fun t ↦ (cdf μ t) ^ (n - 1)) (fun _ ↦ (0 : ℝ)) (uIcc (0 : ℝ) v) := by
      intro t ht
      rw [uIcc_of_le hv] at ht
      simp [cdf_eq_zero_of_le_supportInf hsupp (ht.2.trans hle), zero_pow hm]
    rw [intervalIntegral.integral_congr hcongr]
    simp
  · have hpos : 0 < (cdf μ v) ^ (n - 1) :=
      pow_pos (cdf_pos_of_supportInf_lt hsupp hgt) _
    rw [canonicalStrategy_of_supportInf_lt n μ hgt, sub_sub_cancel,
      mul_div_cancel₀ _ hpos.ne']
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_cdf_pow n μ 0 (supportInf μ))
      (intervalIntegrable_cdf_pow n μ (supportInf μ) v)
    have hzero : ∫ t in (0 : ℝ)..supportInf μ, (cdf μ t) ^ (n - 1) = 0 := by
      have hcongr : EqOn (fun t ↦ (cdf μ t) ^ (n - 1)) (fun _ ↦ (0 : ℝ))
          (uIcc (0 : ℝ) (supportInf μ)) := by
        intro t ht
        rw [uIcc_of_le (supportInf_nonneg hsupp)] at ht
        simp [cdf_eq_zero_of_le_supportInf hsupp ht.2, zero_pow hm]
      rw [intervalIntegral.integral_congr hcongr]
      simp
    linarith

/-- Above `supportInf μ`, `canonicalStrategy n μ v` lies in `[supportInf μ, v]`. -/
theorem supportInf_le_canonicalStrategy_and_le {n : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) {v : ℝ}
    (hv : supportInf μ ≤ v) :
    supportInf μ ≤ canonicalStrategy n μ v ∧ canonicalStrategy n μ v ≤ v := by
  rcases eq_or_lt_of_le hv with rfl | hgt
  · simp [canonicalStrategy]
  · rw [canonicalStrategy_of_supportInf_lt n μ hgt]
    have hpos : 0 < (cdf μ v) ^ (n - 1) :=
      pow_pos (cdf_pos_of_supportInf_lt hsupp hgt) _
    have hint_nonneg : 0 ≤ ∫ t in supportInf μ..v, (cdf μ t) ^ (n - 1) :=
      intervalIntegral.integral_nonneg hgt.le fun t _ ↦ pow_nonneg (cdf_nonneg μ t) _
    have hint_le : ∫ t in supportInf μ..v, (cdf μ t) ^ (n - 1) ≤
        (v - supportInf μ) * (cdf μ v) ^ (n - 1) := by
      calc ∫ t in supportInf μ..v, (cdf μ t) ^ (n - 1)
          ≤ ∫ _ in supportInf μ..v, (cdf μ v) ^ (n - 1) :=
            intervalIntegral.integral_mono_on hgt.le (intervalIntegrable_cdf_pow n μ _ _)
              intervalIntegrable_const fun t ht ↦
                pow_le_pow_left₀ (cdf_nonneg μ t) (monotone_cdf μ ht.2) _
        _ = (v - supportInf μ) * (cdf μ v) ^ (n - 1) := by simp [smul_eq_mul]
    exact ⟨by linarith [(div_le_iff₀ hpos).mpr hint_le],
      sub_le_self v (div_nonneg hint_nonneg hpos.le)⟩

/-- `canonicalStrategy` is globally continuous on `ℝ` for an atomless probability prior on
`[0, 1]`. -/
@[fun_prop]
theorem continuous_canonicalStrategy (n : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) :
    Continuous (canonicalStrategy n μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x (supportInf μ) with hlt | rfl | hgt
  · have heq : canonicalStrategy n μ =ᶠ[𝓝 x] id := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      exact canonicalStrategy_of_le_supportInf n μ hy.le
    exact continuousAt_id.congr heq.symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [canonicalStrategy_of_le_supportInf n μ le_rfl]
    rcases le_or_gt y (supportInf μ) with hle | hgt
    · rwa [canonicalStrategy_of_le_supportInf n μ hle]
    · obtain ⟨hlo, hhi⟩ := supportInf_le_canonicalStrategy_and_le (n := n) hsupp hgt.le
      rw [Real.dist_eq] at hy ⊢
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      rw [abs_of_pos (sub_pos.mpr hgt)] at hy
      linarith
  · have hcont_cdf : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
    have hcont_pow : Continuous fun y : ℝ ↦ (cdf μ y) ^ (n - 1) := hcont_cdf.pow (n - 1)
    have hcont_prim : Continuous fun y : ℝ ↦ ∫ t in supportInf μ..y, (cdf μ t) ^ (n - 1) :=
      intervalIntegral.continuous_primitive
        (fun a b ↦ hcont_pow.intervalIntegrable a b) (supportInf μ)
    have hpos : (cdf μ x) ^ (n - 1) ≠ 0 :=
      (pow_pos (cdf_pos_of_supportInf_lt hsupp hgt) _).ne'
    have hcont_rhs : ContinuousAt
        (fun y ↦ y - (∫ t in supportInf μ..y, (cdf μ t) ^ (n - 1)) / (cdf μ y) ^ (n - 1)) x :=
      continuousAt_id.sub (hcont_prim.continuousAt.div hcont_pow.continuousAt hpos)
    have heq : canonicalStrategy n μ =ᶠ[𝓝 x]
        fun y ↦ y - (∫ t in supportInf μ..y, (cdf μ t) ^ (n - 1)) / (cdf μ y) ^ (n - 1) := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      exact canonicalStrategy_of_supportInf_lt n μ hy
    exact hcont_rhs.congr heq.symm

/-- Integral representation `canonicalStrategy n μ v = v̲ + ∫_{v̲}^v (1 - (F(t)/F(v))^(n-1)) dt`
for `v > supportInf μ`. -/
theorem canonicalStrategy_eq_add_integral {n : ℕ} {μ : Measure ℝ}
    (_hsupp : μ.support ⊆ Icc (0 : ℝ) 1) {v : ℝ} (hv : supportInf μ < v) :
    canonicalStrategy n μ v =
      supportInf μ +
        ∫ t in supportInf μ..v, (1 - (cdf μ t) ^ (n - 1) / (cdf μ v) ^ (n - 1)) := by
  rw [canonicalStrategy_of_supportInf_lt n μ hv]
  have hint : IntervalIntegrable (fun t ↦ (cdf μ t) ^ (n - 1) / (cdf μ v) ^ (n - 1))
      volume (supportInf μ) v :=
    (intervalIntegrable_cdf_pow n μ _ _).div_const _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
    intervalIntegral.integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_div]
  ring

/-- `canonicalStrategy n μ` is globally monotone (nondecreasing) on `ℝ`. -/
theorem monotone_canonicalStrategy (n : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) :
    Monotone (canonicalStrategy n μ) := by
  intro x y hxy
  rcases le_or_gt y (supportInf μ) with hyle | hygt
  · rw [canonicalStrategy_of_le_supportInf n μ (hxy.trans hyle),
      canonicalStrategy_of_le_supportInf n μ hyle]
    exact hxy
  · rcases le_or_gt x (supportInf μ) with hxle | hxgt
    · rw [canonicalStrategy_of_le_supportInf n μ hxle]
      exact hxle.trans (supportInf_le_canonicalStrategy_and_le hsupp hygt.le).1
    · rw [canonicalStrategy_eq_add_integral hsupp hxgt,
        canonicalStrategy_eq_add_integral hsupp hygt]
      have h1 : IntervalIntegrable (fun t ↦ 1 - (cdf μ t) ^ (n - 1) / (cdf μ y) ^ (n - 1))
          volume (supportInf μ) x :=
        intervalIntegrable_const.sub ((intervalIntegrable_cdf_pow n μ _ _).div_const _)
      have h2 : IntervalIntegrable (fun t ↦ 1 - (cdf μ t) ^ (n - 1) / (cdf μ y) ^ (n - 1))
          volume x y :=
        intervalIntegrable_const.sub ((intervalIntegrable_cdf_pow n μ _ _).div_const _)
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hle1 : ∫ t in supportInf μ..x, (1 - (cdf μ t) ^ (n - 1) / (cdf μ x) ^ (n - 1)) ≤
          ∫ t in supportInf μ..x, (1 - (cdf μ t) ^ (n - 1) / (cdf μ y) ^ (n - 1)) := by
        refine intervalIntegral.integral_mono_on hxgt.le
          (intervalIntegrable_const.sub ((intervalIntegrable_cdf_pow n μ _ _).div_const _)) h1
          fun t _ ↦ sub_le_sub_left ?_ 1
        exact div_le_div_of_nonneg_left (pow_nonneg (cdf_nonneg μ t) _)
          (pow_pos (cdf_pos_of_supportInf_lt hsupp hxgt) _)
          (pow_le_pow_left₀ (cdf_nonneg μ x) (monotone_cdf μ hxy) _)
      have hle2 : 0 ≤ ∫ t in x..y, (1 - (cdf μ t) ^ (n - 1) / (cdf μ y) ^ (n - 1)) := by
        refine intervalIntegral.integral_nonneg hxy fun t ht ↦ sub_nonneg.mpr ?_
        exact div_le_one_of_le₀
          (pow_le_pow_left₀ (cdf_nonneg μ t) (monotone_cdf μ ht.2) _)
          (pow_nonneg (cdf_nonneg μ y) _)
      linarith

/-- Whenever `cdf μ x < cdf μ y` and `n ≥ 2`, `canonicalStrategy n μ x < canonicalStrategy n μ y`.
In particular, `canonicalStrategy` is strictly increasing on every order-connected subset of
`μ.support`. -/
theorem canonicalStrategy_lt_of_cdf_lt {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1)
    {x y : ℝ} (hxy_cdf : cdf μ x < cdf μ y) :
    canonicalStrategy n μ x < canonicalStrategy n μ y := by
  have hxy : x < y := by
    by_contra hle
    exact hxy_cdf.not_ge (monotone_cdf μ (not_lt.mp hle))
  have hy_pos : 0 < cdf μ y := (cdf_nonneg μ x).trans_lt hxy_cdf
  have hygt : supportInf μ < y := by
    by_contra hle
    exact hy_pos.ne' (cdf_eq_zero_of_le_supportInf hsupp (not_lt.mp hle))
  rcases lt_trichotomy x (supportInf μ) with hxlt | rfl | hxgt
  · rw [canonicalStrategy_of_le_supportInf n μ hxlt.le]
    exact hxlt.trans_le (supportInf_le_canonicalStrategy_and_le hsupp hygt.le).1
  · rw [canonicalStrategy_of_le_supportInf n μ le_rfl,
      canonicalStrategy_eq_add_integral hsupp hygt]
    have hcont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
    have h0 : cdf μ (supportInf μ) = 0 := cdf_eq_zero_of_le_supportInf hsupp le_rfl
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
      (cdf μ y / 2) (half_pos hy_pos)
    let m := min y (supportInf μ + δ / 2)
    have hm_gt : supportInf μ < m := lt_min hygt (by linarith)
    have hm_le : m ≤ y := min_le_left _ _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_const (c := (1 : ℝ))).sub
        ((intervalIntegrable_cdf_pow n μ (supportInf μ) m).div_const ((cdf μ y) ^ (n - 1))))
      ((intervalIntegrable_const (c := (1 : ℝ))).sub
        ((intervalIntegrable_cdf_pow n μ m y).div_const ((cdf μ y) ^ (n - 1))))
    have hpos1 : (m - supportInf μ) * (1 - (1 / 2 : ℝ) ^ (n - 1)) ≤
        ∫ t in supportInf μ..m, (1 - (cdf μ t) ^ (n - 1) / (cdf μ y) ^ (n - 1)) := by
      calc (m - supportInf μ) * (1 - (1 / 2 : ℝ) ^ (n - 1))
          = ∫ _ in supportInf μ..m, (1 - (1 / 2 : ℝ) ^ (n - 1)) := by simp [smul_eq_mul]; ring
        _ ≤ ∫ t in supportInf μ..m, (1 - (cdf μ t) ^ (n - 1) / (cdf μ y) ^ (n - 1)) := by
            refine intervalIntegral.integral_mono_on hm_gt.le intervalIntegrable_const
              ((intervalIntegrable_const (c := (1 : ℝ))).sub
                ((intervalIntegrable_cdf_pow n μ _ _).div_const _))
              fun t ht ↦ sub_le_sub_left ?_ 1
            have ht_dist : dist t (supportInf μ) < δ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
              have : t ≤ supportInf μ + δ / 2 := ht.2.trans (min_le_right _ _)
              linarith
            have ht_cdf : cdf μ t ≤ cdf μ y / 2 := by
              have hlt_d := hδ ht_dist
              rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg (cdf_nonneg μ t)] at hlt_d
              exact hlt_d.le
            have hdiv : cdf μ t / cdf μ y ≤ 1 / 2 := by
              rw [div_le_iff₀ hy_pos]; linarith
            rw [← div_pow]
            exact pow_le_pow_left₀ (div_nonneg (cdf_nonneg μ t) hy_pos.le) hdiv _
    have hhalf : (1 / 2 : ℝ) ^ (n - 1) ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ (n - 1) ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        _ = 1 / 2 := pow_one _
    have hpos2 : 0 ≤ ∫ t in m..y, (1 - (cdf μ t) ^ (n - 1) / (cdf μ y) ^ (n - 1)) :=
      intervalIntegral.integral_nonneg hm_le fun t ht ↦
        sub_nonneg.mpr (div_le_one_of_le₀
          (pow_le_pow_left₀ (cdf_nonneg μ t) (monotone_cdf μ ht.2) _)
          (pow_nonneg hy_pos.le _))
    have hstrict : 0 < (m - supportInf μ) * (1 - (1 / 2 : ℝ) ^ (n - 1)) :=
      mul_pos (sub_pos.mpr hm_gt) (by linarith)
    linarith
  · rw [canonicalStrategy_eq_add_integral hsupp hxgt,
      canonicalStrategy_eq_add_integral hsupp hygt]
    set m := (supportInf μ + x) / 2 with hm_def
    have hm_gt : supportInf μ < m := by rw [hm_def]; linarith
    have hm_lt : m < x := by rw [hm_def]; linarith
    have hx_pos : 0 < cdf μ x := cdf_pos_of_supportInf_lt hsupp hxgt
    have hm_pos : 0 < cdf μ m := cdf_pos_of_supportInf_lt hsupp hm_gt
    have hpow_lt : (cdf μ x) ^ (n - 1) < (cdf μ y) ^ (n - 1) :=
      pow_lt_pow_left₀ hxy_cdf hx_pos.le (by omega)
    set c : ℝ := (cdf μ m) ^ (n - 1) * (1 / (cdf μ x) ^ (n - 1) - 1 / (cdf μ y) ^ (n - 1))
    have hc_pos : 0 < c := by
      refine mul_pos (pow_pos hm_pos _) (sub_pos.mpr ?_)
      exact one_div_lt_one_div_of_lt (pow_pos hx_pos _) hpow_lt
    have h1 : IntervalIntegrable (fun t ↦ 1 - (cdf μ t) ^ (n - 1) / (cdf μ y) ^ (n - 1))
        volume (supportInf μ) x :=
      intervalIntegrable_const.sub ((intervalIntegrable_cdf_pow n μ _ _).div_const _)
    have h2 : IntervalIntegrable (fun t ↦ 1 - (cdf μ t) ^ (n - 1) / (cdf μ y) ^ (n - 1))
        volume x y :=
      intervalIntegrable_const.sub ((intervalIntegrable_cdf_pow n μ _ _).div_const _)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hdiff : (x - m) * c ≤
        (∫ t in supportInf μ..x, (1 - (cdf μ t) ^ (n - 1) / (cdf μ y) ^ (n - 1))) -
          (∫ t in supportInf μ..x, (1 - (cdf μ t) ^ (n - 1) / (cdf μ x) ^ (n - 1))) := by
      have hx1 : IntervalIntegrable
          (fun t ↦ (cdf μ t) ^ (n - 1) * (1 / (cdf μ x) ^ (n - 1) - 1 / (cdf μ y) ^ (n - 1)))
          volume (supportInf μ) m :=
        (intervalIntegrable_cdf_pow n μ _ _).mul_const _
      have hx2 : IntervalIntegrable
          (fun t ↦ (cdf μ t) ^ (n - 1) * (1 / (cdf μ x) ^ (n - 1) - 1 / (cdf μ y) ^ (n - 1)))
          volume m x :=
        (intervalIntegrable_cdf_pow n μ _ _).mul_const _
      rw [← intervalIntegral.integral_sub h1
        (intervalIntegrable_const.sub ((intervalIntegrable_cdf_pow n μ _ _).div_const _))]
      have hcongr : (fun t ↦ (1 - (cdf μ t) ^ (n - 1) / (cdf μ y) ^ (n - 1)) -
            (1 - (cdf μ t) ^ (n - 1) / (cdf μ x) ^ (n - 1))) =
          fun t ↦ (cdf μ t) ^ (n - 1) * (1 / (cdf μ x) ^ (n - 1) - 1 / (cdf μ y) ^ (n - 1)) := by
        ext t; ring
      rw [hcongr, ← intervalIntegral.integral_add_adjacent_intervals hx1 hx2]
      have hnonneg_left : 0 ≤ ∫ t in supportInf μ..m,
          (cdf μ t) ^ (n - 1) * (1 / (cdf μ x) ^ (n - 1) - 1 / (cdf μ y) ^ (n - 1)) :=
        intervalIntegral.integral_nonneg hm_gt.le fun t _ ↦
          mul_nonneg (pow_nonneg (cdf_nonneg μ t) _)
            (sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hx_pos _) hpow_lt.le))
      have hright : (x - m) * c ≤ ∫ t in m..x,
          (cdf μ t) ^ (n - 1) * (1 / (cdf μ x) ^ (n - 1) - 1 / (cdf μ y) ^ (n - 1)) := by
        calc (x - m) * c = ∫ _ in m..x, c := by simp [smul_eq_mul]
          _ ≤ _ := intervalIntegral.integral_mono_on hm_lt.le intervalIntegrable_const hx2
              fun t ht ↦ mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (cdf_nonneg μ m) (monotone_cdf μ ht.1) _)
                (sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hx_pos _) hpow_lt.le))
      linarith
    have hnonneg2 : 0 ≤ ∫ t in x..y, (1 - (cdf μ t) ^ (n - 1) / (cdf μ y) ^ (n - 1)) :=
      intervalIntegral.integral_nonneg hxy.le fun t ht ↦
        sub_nonneg.mpr (div_le_one_of_le₀
          (pow_le_pow_left₀ (cdf_nonneg μ t) (monotone_cdf μ ht.2) _)
          (pow_nonneg hy_pos.le _))
    have hpos_prod : 0 < (x - m) * c := mul_pos (sub_pos.mpr hm_lt) hc_pos
    linarith

/-- `canonicalStrategy n μ` satisfies no-overbidding (`β* v ≤ v` on `[0, 1]`). -/
theorem isNoOverbidding_canonicalStrategy (n : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) :
    IsNoOverbidding (canonicalStrategy n μ) := by
  intro v _
  rcases le_or_gt v (supportInf μ) with hle | hgt
  · rw [canonicalStrategy_of_le_supportInf n μ hle]
  · exact (supportInf_le_canonicalStrategy_and_le hsupp hgt.le).2

/-- `canonicalStrategy n μ` maps `[0, 1]` into `[0, 1]`. -/
theorem isBiddingStrategy_canonicalStrategy (n : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) :
    IsBiddingStrategy (Icc (0 : ℝ) 1) (canonicalStrategy n μ) := by
  intro v hv
  refine ⟨?_, (isNoOverbidding_canonicalStrategy n hsupp v hv).trans hv.2⟩
  have h0 : 0 ≤ canonicalStrategy n μ 0 := by
    rw [canonicalStrategy_of_le_supportInf n μ (supportInf_nonneg hsupp)]
  exact h0.trans (monotone_canonicalStrategy n hsupp hv.1)

private lemma measureReal_mono_ae {μ : Measure ℝ} [IsFiniteMeasure μ] {s t : Set ℝ}
    (h : s ≤ᵐ[μ] t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

/-- General approximate-BNE criterion for any continuous, monotone, no-overbidding strategy `β`
on `[0, 1]` that increases strictly across increases of `cdf μ`, fixes `supportInf μ`, and lies
within `[canonicalStrategy n μ, canonicalStrategy n μ + ε]` on `[0, 1]`. -/
theorem isSymmetricApproxBNE_of_sandwich {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1)
    {β : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hstrat : IsBiddingStrategy (Icc (0 : ℝ) 1) β)
    (hcont : ContinuousOn β (Icc (0 : ℝ) 1))
    (hmono : MonotoneOn β (Icc (0 : ℝ) 1))
    (hstrict : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, cdf μ x < cdf μ y → β x < β y)
    (hvinf : β (supportInf μ) = supportInf μ)
    (hlow : ∀ x ∈ Icc (0 : ℝ) 1, canonicalStrategy n μ x ≤ β x)
    (hhigh : ∀ x ∈ Icc (0 : ℝ) 1, β x ≤ canonicalStrategy n μ x + ε) :
    IsSymmetricApproxBNE n μ (Icc (0 : ℝ) 1) ε β := by
  have hβ_meas : AEMeasurable β μ := aemeasurable_of_monotoneOn hsupp hmono
  refine ⟨hstrat, hβ_meas, fun v hv ↦ hstrat v (hsupp hv),
    fun v _ b _ ↦ ?_, fun v hv b _ ↦ ?_⟩
  · simpa only [exPostUtility_cons_zero] using
      (integrable_opponentWinShare (n - 1) μ hβ_meas b).const_mul (v - b)
  have hv_mem : v ∈ Icc (0 : ℝ) 1 := hsupp hv
  have hae_mem : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact measure_mono_null (compl_subset_compl.mpr hsupp) μ.measure_compl_support
  -- Zero tie probability at every bid b₀:
  have htie_zero : ∀ b₀ : ℝ, μ {y : ℝ | β y = b₀} = 0 := by
    intro b₀
    have hsub : {y : ℝ | β y = b₀} ⊆ (Icc (0 : ℝ) 1)ᶜ ∪ (Icc (0 : ℝ) 1 ∩ {y | β y = b₀}) := by
      intro y hy
      by_cases hy1 : y ∈ Icc (0 : ℝ) 1
      · exact Or.inr ⟨hy1, hy⟩
      · exact Or.inl hy1
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · exact measure_mono_null (compl_subset_compl.mpr hsupp) μ.measure_compl_support
    · by_cases hne : (Icc (0 : ℝ) 1 ∩ {y | β y = b₀}).Nonempty
      · let S : Set ℝ := Icc (0 : ℝ) 1 ∩ {y | β y = b₀}
        have hS_ne : S.Nonempty := hne
        have hS_bdd0 : BddBelow S := ⟨0, fun _ hy ↦ hy.1.1⟩
        have hS_bdd1 : BddAbove S := ⟨1, fun _ hy ↦ hy.1.2⟩
        let a := sInf S
        let c := sSup S
        have ha_mem : a ∈ Icc (0 : ℝ) 1 :=
          ⟨le_csInf hS_ne fun _ hy ↦ hy.1.1,
            (csInf_le hS_bdd0 hS_ne.some_mem).trans hS_ne.some_mem.1.2⟩
        have hc_mem : c ∈ Icc (0 : ℝ) 1 :=
          ⟨hS_ne.some_mem.1.1.trans (le_csSup hS_bdd1 hS_ne.some_mem),
            csSup_le hS_ne fun _ hy ↦ hy.1.2⟩
        have hS_sub : S ⊆ Icc a c := fun _ hy ↦
          ⟨csInf_le hS_bdd0 hy, le_csSup hS_bdd1 hy⟩
        have hclosed : IsClosed S :=
          hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
        have haS : a ∈ S := hclosed.csInf_mem hS_ne hS_bdd0
        have hcS : c ∈ S := hclosed.csSup_mem hS_ne hS_bdd1
        have hle_ac : a ≤ c := csInf_le hS_bdd0 hcS
        have hcdf_eq : cdf μ a = cdf μ c := by
          refine le_antisymm (monotone_cdf μ hle_ac) ?_
          by_contra hlt
          exact (hstrict a ha_mem c hc_mem (not_le.mp hlt)).ne (haS.2.trans hcS.2.symm)
        have hIoc : μ (Ioc a c) = 0 := by
          have hr := Measure.measureReal_Ioc_eq_cdf_sub μ hle_ac
          rw [hcdf_eq, sub_self] at hr
          exact (measureReal_eq_zero_iff (μ := μ)).mp hr
        have hIcc : μ (Icc a c) = 0 := by
          have hunion : Icc a c = {a} ∪ Ioc a c := by
            ext x
            simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
            exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun h ↦ Or.inl h.symm)
              (fun h ↦ Or.inr ⟨h, h2⟩),
              fun h ↦ h.elim (fun h1 ↦ ⟨h1.symm.le, h1.symm ▸ hle_ac⟩)
                (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩)⟩
          rw [hunion]
          exact measure_union_null (measure_singleton a) hIoc
        exact measure_mono_null hS_sub hIcc
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
  -- Equilibrium payoff lower bound at β v:
  have hwin_v : interimWinProb n μ β (β v) = (cdf μ v) ^ (n - 1) := by
    rw [interimWinProb_eq_pow_of_tie_ae_zero n μ hβ_meas (htie_zero (β v))]
    congr 1
    let S : Set ℝ := Icc (0 : ℝ) 1 ∩ {y | β y ≤ β v}
    have hclosed : IsClosed S :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hvS : v ∈ S := ⟨hv_mem, show β v ≤ β v from le_rfl⟩
    have hS_bdd1 : BddAbove S := ⟨1, fun _ hz ↦ hz.1.2⟩
    let c := sSup S
    have hcS : c ∈ S := hclosed.csSup_mem ⟨v, hvS⟩ hS_bdd1
    have hvc : v ≤ c := le_csSup hS_bdd1 hvS
    have hcdf_vc : cdf μ c = cdf μ v := by
      refine le_antisymm ?_ (monotone_cdf μ hvc)
      by_contra hlt
      exact (hstrict v hv_mem c hcS.1 (not_le.mp hlt)).not_ge hcS.2
    have hμ_le : μ.real {y : ℝ | β y ≤ β v} ≤ cdf μ c := by
      rw [cdf_eq_real]
      refine measureReal_mono_ae ?_
      filter_upwards [hae_mem] with y hy hyβ
      exact le_csSup hS_bdd1 ⟨hy, hyβ⟩
    have hμ_ge : cdf μ v ≤ μ.real {y : ℝ | β y ≤ β v} := by
      rw [cdf_eq_real]
      refine measureReal_mono_ae ?_
      filter_upwards [hae_mem] with y hy hy_le
      exact hmono hy hv_mem hy_le
    linarith
  have hutil_v : (∫ t in (0 : ℝ)..v, (cdf μ t) ^ (n - 1)) - (cdf μ v) ^ (n - 1) * ε ≤
      interimUtility n μ β (β v) v := by
    rw [interimUtility_eq_sub_mul_interimWinProb, hwin_v, mul_comm (v - β v)]
    have h1 : (cdf μ v) ^ (n - 1) * (v - canonicalStrategy n μ v) - (cdf μ v) ^ (n - 1) * ε ≤
        (cdf μ v) ^ (n - 1) * (v - β v) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith [hhigh v hv_mem]) (pow_nonneg (cdf_nonneg μ v) _)
    have hid := cdf_pow_mul_sub_canonicalStrategy hn hsupp hv_mem.1
    linarith
  -- Deviation payoff upper bound at b ∈ [0, 1]:
  rcases lt_or_ge b (supportInf μ) with hblt | hbge
  · have hwin_b : interimWinProb n μ β b = 0 := by
      rw [interimWinProb_eq_pow_of_tie_ae_zero n μ hβ_meas (htie_zero b)]
      have hnull_b : μ {y : ℝ | β y ≤ b} = 0 := by
        have hsub : {y : ℝ | β y ≤ b} ⊆ μ.supportᶜ := by
          intro y hy hys
          have hy' : β y ≤ b := hy
          have hvinf_le : supportInf μ ≤ y := csInf_le ⟨0, fun _ hz ↦ (hsupp hz).1⟩ hys
          have hβ_ge : supportInf μ ≤ β y :=
            hvinf ▸ hmono ⟨supportInf_nonneg hsupp, supportInf_le_one hsupp⟩ (hsupp hys) hvinf_le
          linarith
        exact measure_mono_null hsub μ.measure_compl_support
      rw [measureReal_def, hnull_b, ENNReal.toReal_zero, zero_pow (by omega)]
    rw [interimUtility_eq_sub_mul_interimWinProb, hwin_b, mul_zero]
    have hint0 : 0 ≤ ∫ t in (0 : ℝ)..v, (cdf μ t) ^ (n - 1) :=
      intervalIntegral.integral_nonneg hv_mem.1 fun t _ ↦ pow_nonneg (cdf_nonneg μ t) _
    have hpow_le_one : (cdf μ v) ^ (n - 1) ≤ 1 :=
      pow_le_one₀ (cdf_nonneg μ v) (cdf_le_one μ v)
    have hmul_le : (cdf μ v) ^ (n - 1) * ε ≤ ε :=
      mul_le_of_le_one_left hε hpow_le_one
    linarith
  · let S : Set ℝ := μ.support ∩ {y | β y ≤ b}
    have hvinf_S : supportInf μ ∈ S :=
      ⟨supportInf_mem_support hsupp, hvinf.trans_le hbge⟩
    have hS_bdd1 : BddAbove S := ⟨1, fun _ hy ↦ (hsupp hy.1).2⟩
    have hclosed_S : IsClosed S := by
      have hseq : S = μ.support ∩ (Icc (0 : ℝ) 1 ∩ {y | β y ≤ b}) := by
        ext y
        simp only [S, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun ⟨hys, hyb⟩ ↦ ⟨hys, hsupp hys, hyb⟩, fun ⟨hys, _, hyb⟩ ↦ ⟨hys, hyb⟩⟩
      rw [hseq]
      exact μ.isClosed_support.inter
        (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    let z := sSup S
    have hzS : z ∈ S := hclosed_S.csSup_mem ⟨supportInf μ, hvinf_S⟩ hS_bdd1
    have hz_mem : z ∈ Icc (0 : ℝ) 1 := hsupp hzS.1
    have hwin_b : interimWinProb n μ β b = (cdf μ z) ^ (n - 1) := by
      rw [interimWinProb_eq_pow_of_tie_ae_zero n μ hβ_meas (htie_zero b)]
      congr 1
      have hae_supp : ∀ᵐ y ∂μ, y ∈ μ.support := μ.support_mem_ae
      have hle1 : μ.real {y : ℝ | β y ≤ b} ≤ cdf μ z := by
        rw [cdf_eq_real]
        refine measureReal_mono_ae ?_
        filter_upwards [hae_supp] with y hys hyb
        exact le_csSup hS_bdd1 ⟨hys, hyb⟩
      have hle2 : cdf μ z ≤ μ.real {y : ℝ | β y ≤ b} := by
        rw [cdf_eq_real]
        refine measureReal_mono_ae ?_
        filter_upwards [hae_mem] with y hy hyz
        exact (hmono hy hz_mem hyz).trans hzS.2
      exact le_antisymm hle1 hle2
    have hutil_b : interimUtility n μ β b v ≤
        (cdf μ z) ^ (n - 1) * (v - z) + ∫ t in (0 : ℝ)..z, (cdf μ t) ^ (n - 1) := by
      rw [interimUtility_eq_sub_mul_interimWinProb, hwin_b, mul_comm (v - b)]
      have hzb : β z ≤ b := hzS.2
      have h1 : (cdf μ z) ^ (n - 1) * (v - b) ≤
          (cdf μ z) ^ (n - 1) * (v - canonicalStrategy n μ z) :=
        mul_le_mul_of_nonneg_left (by linarith [hzb, hlow z hz_mem])
          (pow_nonneg (cdf_nonneg μ z) _)
      have hid := cdf_pow_mul_sub_canonicalStrategy hn hsupp hz_mem.1
      have h2 : (cdf μ z) ^ (n - 1) * (v - canonicalStrategy n μ z) =
          (cdf μ z) ^ (n - 1) * (v - z) + (cdf μ z) ^ (n - 1) * (z - canonicalStrategy n μ z) := by
        ring
      linarith [h2]
    have hint_diff : (∫ t in (0 : ℝ)..z, (cdf μ t) ^ (n - 1)) -
        (∫ t in (0 : ℝ)..v, (cdf μ t) ^ (n - 1)) ≤ (z - v) * (cdf μ z) ^ (n - 1) := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_cdf_pow n μ 0 v) (intervalIntegrable_cdf_pow n μ v z)
      have hstep : ∫ t in v..z, (cdf μ t) ^ (n - 1) ≤ (z - v) * (cdf μ z) ^ (n - 1) := by
        rcases le_or_gt v z with hvz | hzv
        · calc ∫ t in v..z, (cdf μ t) ^ (n - 1)
              ≤ ∫ _ in v..z, (cdf μ z) ^ (n - 1) :=
                intervalIntegral.integral_mono_on hvz (intervalIntegrable_cdf_pow n μ v z)
                  intervalIntegrable_const fun t ht ↦
                    pow_le_pow_left₀ (cdf_nonneg μ t) (monotone_cdf μ ht.2) _
            _ = (z - v) * (cdf μ z) ^ (n - 1) := by simp [smul_eq_mul]
        · rw [intervalIntegral.integral_symm z v]
          have hge : (v - z) * (cdf μ z) ^ (n - 1) ≤ ∫ t in z..v, (cdf μ t) ^ (n - 1) := by
            calc (v - z) * (cdf μ z) ^ (n - 1)
                = ∫ _ in z..v, (cdf μ z) ^ (n - 1) := by simp [smul_eq_mul]
              _ ≤ ∫ t in z..v, (cdf μ t) ^ (n - 1) :=
                  intervalIntegral.integral_mono_on hzv.le intervalIntegrable_const
                    (intervalIntegrable_cdf_pow n μ z v) fun t ht ↦
                      pow_le_pow_left₀ (cdf_nonneg μ z) (monotone_cdf μ ht.1) _
          have hcancel : (v - z) * (cdf μ z) ^ (n - 1) + (z - v) * (cdf μ z) ^ (n - 1) = 0 := by
            ring
          linarith [hcancel]
      linarith
    have hpow_le_one : (cdf μ v) ^ (n - 1) ≤ 1 :=
      pow_le_one₀ (cdf_nonneg μ v) (cdf_le_one μ v)
    have hmul_le : (cdf μ v) ^ (n - 1) * ε ≤ ε :=
      mul_le_of_le_one_left hε hpow_le_one
    have hcancel_zv : (cdf μ z) ^ (n - 1) * (v - z) + (z - v) * (cdf μ z) ^ (n - 1) = 0 := by
      ring
    linarith [hcancel_zv]

/-- **Riley–Samuelson / Milgrom–Weber / Krishna Theorem**: For `n ≥ 2` bidders with atomless i.i.d.
valuations supported in `[0, 1]`, `canonicalStrategy n μ` is an exact symmetric Bayes–Nash
equilibrium of the continuous-bid first-price auction. -/
theorem isSymmetricBNE_canonicalStrategy {n : ℕ} (hn : 2 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1) :
    IsSymmetricBNE n μ (Icc (0 : ℝ) 1) (canonicalStrategy n μ) :=
  isSymmetricApproxBNE_of_sandwich hn hsupp le_rfl
    (isBiddingStrategy_canonicalStrategy n hsupp)
    (continuous_canonicalStrategy n hsupp).continuousOn
    ((monotone_canonicalStrategy n hsupp).monotoneOn _)
    (fun _ _ _ _ h ↦ canonicalStrategy_lt_of_cdf_lt hn hsupp h)
    (canonicalStrategy_of_le_supportInf n μ le_rfl)
    (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by simp)

end CanonicalCCFPA

/-! ### 5. Atomless probability measure from a continuous CDF on `[0, 1]` -/

section MeasureOfContinuousCDF

/-- Clamped Stieltjes function associated to a continuous monotone function `F` on `[0, 1]`.
Endpoint normalization `F 0 = 0` and `F 1 = 1` is not needed for this construction. -/
noncomputable def stieltjesOfContinuousCDF (F : ℝ → ℝ) (hmono : MonotoneOn F (Icc (0 : ℝ) 1))
    (hcont : ContinuousOn F (Icc (0 : ℝ) 1)) : StieltjesFunction ℝ where
  toFun x := F (projIcc (0 : ℝ) 1 zero_le_one x)
  mono' _ _ hxy := hmono (Subtype.prop _) (Subtype.prop _) (monotone_projIcc zero_le_one hxy)
  right_continuous' _ :=
    (hcont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun _ ↦ Subtype.prop _).continuousAt.continuousWithinAt

/-- Evaluating the clamped Stieltjes function applies `F` to the projection of `x` into `[0, 1]`. -/
theorem stieltjesOfContinuousCDF_apply (F : ℝ → ℝ)
    (hmono : MonotoneOn F (Icc (0 : ℝ) 1)) (hcont : ContinuousOn F (Icc (0 : ℝ) 1))
    (x : ℝ) :
    stieltjesOfContinuousCDF F hmono hcont x = F (projIcc (0 : ℝ) 1 zero_le_one x) :=
  (rfl)

/-- Atomless probability measure on `[0, 1]` whose cumulative distribution function agrees with
`F` on `[0, 1]`. -/
noncomputable def measureOfContinuousCDF (F : ℝ → ℝ) (hmono : MonotoneOn F (Icc (0 : ℝ) 1))
    (hcont : ContinuousOn F (Icc (0 : ℝ) 1)) : Measure ℝ :=
  (stieltjesOfContinuousCDF F hmono hcont).measure

/-- `measureOfContinuousCDF` is a probability measure, is atomless (`NullSingletonClass`), has
support contained in `[0, 1]`, and its `cdf` agrees with `F (projIcc 0 1 zero_le_one ·)` on all of
`ℝ` (in particular, `cdf μ x = F x` for all `x ∈ [0, 1]`). -/
theorem measureOfContinuousCDF_spec {F : ℝ → ℝ} (hmono : MonotoneOn F (Icc (0 : ℝ) 1))
    (hcont : ContinuousOn F (Icc (0 : ℝ) 1)) (h0 : F 0 = 0) (h1 : F 1 = 1) :
    let μ := measureOfContinuousCDF F hmono hcont
    IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ μ.support ⊆ Icc (0 : ℝ) 1 ∧
      (∀ x : ℝ, cdf μ x = F (projIcc (0 : ℝ) 1 zero_le_one x)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, cdf μ x = F x) := by
  dsimp only [measureOfContinuousCDF]
  let S := stieltjesOfContinuousCDF F hmono hcont
  have hbot : Tendsto S atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Iic_mem_atBot (0 : ℝ)] with x hx
    change 0 = F (projIcc (0 : ℝ) 1 zero_le_one x)
    rw [projIcc_of_le_left zero_le_one hx]
    exact h0.symm
  have htop : Tendsto S atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx
    change 1 = F (projIcc (0 : ℝ) 1 zero_le_one x)
    rw [projIcc_of_right_le zero_le_one hx]
    exact h1.symm
  have hprob : IsProbabilityMeasure S.measure :=
    ⟨by rw [S.measure_univ hbot htop, sub_zero, ENNReal.ofReal_one]⟩
  have hcdf_eq : cdf S.measure = S := cdf_measure_stieltjesFunction S hbot htop
  have hcont_S : Continuous S :=
    hcont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) fun _ ↦ Subtype.prop _
  have hcont_cdf : Continuous (cdf S.measure) := by
    rw [hcdf_eq]; exact hcont_S
  have hatoms : NullSingletonClass S.measure :=
    (Measure.continuous_cdf_iff S.measure).mp hcont_cdf
  have hsupp : S.measure.support ⊆ Icc (0 : ℝ) 1 := by
    refine Measure.support_subset_of_isClosed isClosed_Icc ?_
    rw [mem_ae_iff]
    have hcompl : (Icc (0 : ℝ) 1)ᶜ ⊆ Iio (0 : ℝ) ∪ Ioi (1 : ℝ) := fun x hx ↦ by
      by_contra h
      rcases not_or.mp h with ⟨hge0, hle1⟩
      exact hx ⟨not_lt.mp hge0, not_lt.mp hle1⟩
    refine measure_mono_null hcompl (measure_union_null ?_ ?_)
    · refine measure_mono_null Iio_subset_Iic_self ?_
      rw [S.measure_Iic hbot, sub_zero]
      have hS0 : S 0 = 0 := by
        change F (projIcc (0 : ℝ) 1 zero_le_one 0) = 0
        rw [projIcc_left]
        exact h0
      simp [hS0]
    · rw [S.measure_Ioi htop]
      have hS1 : S 1 = 1 := by
        change F (projIcc (0 : ℝ) 1 zero_le_one 1) = 1
        rw [projIcc_right]
        exact h1
      simp [hS1]
  refine ⟨hprob, hatoms, hsupp, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · exact congrArg (fun g : StieltjesFunction ℝ ↦ g x) hcdf_eq
  · have h := congrArg (fun g : StieltjesFunction ℝ ↦ g x) hcdf_eq
    refine h.trans ?_
    change F (projIcc (0 : ℝ) 1 zero_le_one x) = F x
    rw [projIcc_of_mem zero_le_one hx]

-- Private non-vacuity check on the non-degenerate 3-bidder quadratic prior `F(x) = x^2` on `[0,
-- 1]`.
example :
    let F : ℝ → ℝ := fun x ↦ x ^ 2
    have hmono : MonotoneOn F (Icc (0 : ℝ) 1) := fun _ hx _ _ hxy ↦
      pow_le_pow_left₀ hx.1 hxy 2
    have hcont : ContinuousOn F (Icc (0 : ℝ) 1) := (continuous_pow 2).continuousOn
    let μ := measureOfContinuousCDF F hmono hcont
    IsSymmetricBNE 3 μ (Icc (0 : ℝ) 1) (canonicalStrategy 3 μ) := by
  intro F hmono hcont μ
  obtain ⟨hprob, hatoms, hsupp, -, -⟩ :=
    measureOfContinuousCDF_spec hmono hcont (by norm_num) (by norm_num)
  exact @isSymmetricBNE_canonicalStrategy 3 (by omega) μ hprob hatoms hsupp

end MeasureOfContinuousCDF

end PaperLib.FirstPriceAuction
