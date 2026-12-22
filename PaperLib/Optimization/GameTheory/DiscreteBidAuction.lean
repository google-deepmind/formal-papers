module

public import PaperLib.Optimization.GameTheory.FirstPriceAuction

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Cdf

/-!
# Discrete-Bid First-Price Auctions and Chwe's Winning-Probability Formula

This module develops canonical jump-point strategies and interim expected utilities in symmetric
discrete-bid first-price auctions with independent identically distributed valuations and uniform
random tie-breaking, proved under standard Lean axioms:

1. **Homogeneous winning-probability polynomial**: `PaperLib.FirstPriceAuction.tieWinPoly` defines
   `φ_n(x, y) = (1 / n) * ∑_{j=0}^{n-1} x^j * y^(n - 1 - j)` and establishes symmetry, bounds on
   `[0, 1]²`, monotonicity on `[0, ∞)²`, and the binomial tie-resolution identity
   `PaperLib.FirstPriceAuction.sum_choose_div_eq_tieWinPoly`.
2. **Canonical jump-point strategies**: `PaperLib.FirstPriceAuction.JumpStrategy` represents a
   monotone strategy over `m + 1` strictly increasing bids `0 = b₀ < b₁ < ⋯ < b_m < 1` via
   nondecreasing jump points `0 = s₀ ≤ s₁ ≤ ⋯ ≤ s_{m+1} = 1`, mapping `v ∈ (s_j, s_{j+1}]` to
   `b_j`.
3. **Chwe's interim utility identity**: Under any atomless probability prior `μ` supported in
   `[0, 1]`, the interim winning probability and interim expected utility of bidding `b_j` equal
   `cdfWinProb n (cdf μ) s_j s_{j+1}` and `(v - b_j) * cdfWinProb n (cdf μ) s_j s_{j+1}`
   (`PaperLib.FirstPriceAuction.interimWinProb_jumpStrategy_eq`,
   `PaperLib.FirstPriceAuction.interimUtility_jumpStrategy_eq`).

## Main definitions

* `PaperLib.FirstPriceAuction.tieWinPoly`: symmetric homogeneous tie-breaking polynomial `φ_n(x,
  y)`.
* `PaperLib.FirstPriceAuction.cdfWinProb`: CDF-induced winning-probability function `Δ_F(x, y)`.
* `PaperLib.FirstPriceAuction.JumpStrategy`: canonical jump-point representation of monotone
  discrete-bid strategies.
* `PaperLib.FirstPriceAuction.JumpStrategy.bidSet`: finite bidding set `Set.range S.bids`.
* `PaperLib.FirstPriceAuction.JumpStrategy.eval`: piecewise-constant strategy function `ℝ → ℝ`.

## Main results

* `PaperLib.FirstPriceAuction.sum_choose_div_eq_tieWinPoly`: binomial tie-breaking sum identity
  `∑_{r=0}^{n-1} (1 / (r + 1)) * C(n - 1, r) * (y - x)^r * x^(n - 1 - r) = tieWinPoly n x y`.
* `PaperLib.FirstPriceAuction.JumpStrategy.existsUnique_mem_Ioc`: unique jump-interval partition of
  `(0, 1]`.
* `PaperLib.FirstPriceAuction.JumpStrategy.monotone_eval`,
  `PaperLib.FirstPriceAuction.JumpStrategy.isBiddingStrategy_eval`,
  `PaperLib.FirstPriceAuction.JumpStrategy.isNoOverbidding_eval`: monotonicity, strategy validity,
  and no-overbidding of `S.eval`.
* `PaperLib.FirstPriceAuction.interimWinProb_jumpStrategy_eq`,
  `PaperLib.FirstPriceAuction.interimUtility_jumpStrategy_eq`: Chwe's closed-form winning
  probability and interim utility identities.

## References

* M. S.-Y. Chwe (1989), *The Discrete Bid First Auction*, Economics Letters 31(4), 303–306,
  `doi:10.1016/0165-1765(89)90019-0`.
* V. Krishna (2009), *Auction Theory*, 2nd ed., Academic Press, Chapter 2.
* Aris Filos-Ratsikas, Yiannis Giannakopoulos, Alexandros Hollender, Charalampos Kokkalis,
  *Efficient Equilibrium Computation in Symmetric First-Price Auctions*, arXiv:2603.24317 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace PaperLib.FirstPriceAuction

/-! ### 1. Homogeneous tie-breaking polynomial -/

/-- Symmetric homogeneous polynomial `φ_n(x, y) = (1 / n) * ∑_{j=0}^{n-1} x^j * y^(n - 1 - j)`
governing uniform tie-breaking winning probabilities in `n`-bidder discrete-bid auctions. -/
noncomputable def tieWinPoly (n : ℕ) (x y : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j)

/-- Winning-probability function `Δ_F(x, y) = φ_n(F(x), F(y))` induced by a cumulative
distribution function `F`. -/
noncomputable def cdfWinProb (n : ℕ) (F : ℝ → ℝ) (x y : ℝ) : ℝ :=
  tieWinPoly n (F x) (F y)

/-- `tieWinPoly 0 x y = 0`. -/
theorem tieWinPoly_zero (x y : ℝ) : tieWinPoly 0 x y = 0 := by
  simp [tieWinPoly]

/-- Closed form of `tieWinPoly` for `n = 2`: `φ_2(x, y) = (x + y) / 2`. -/
theorem tieWinPoly_two (x y : ℝ) : tieWinPoly 2 x y = (x + y) / 2 := by
  simp [tieWinPoly, Finset.sum_range_succ]
  ring

/-- Clearing the `1 / n` prefactor of `tieWinPoly` for `n ≥ 1`. -/
theorem mul_tieWinPoly {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    (n : ℝ) * tieWinPoly n x y = ∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [tieWinPoly]
  field_simp

/-- Difference of two `tieWinPoly` evaluations expressed as an averaged sum of monomial
differences for `n ≥ 1`. -/
theorem sub_tieWinPoly_eq_div_sum {n : ℕ} (hn : 1 ≤ n) (x₁ y₁ x₂ y₂ : ℝ) :
    tieWinPoly n x₁ y₁ - tieWinPoly n x₂ y₂ =
      (1 / (n : ℝ)) *
        ∑ j ∈ Finset.range n, (x₁ ^ j * y₁ ^ (n - 1 - j) - x₂ ^ j * y₂ ^ (n - 1 - j)) := by
  let _ := hn
  simp only [tieWinPoly, ← mul_sub, ← Finset.sum_sub_distrib]

/-- `tieWinPoly n x y > 0` whenever `n ≥ 1`, `0 ≤ x`, and `0 < y`. -/
theorem tieWinPoly_pos_of_pos_right {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 < tieWinPoly n x y := by
  simp only [tieWinPoly]
  refine mul_pos (by positivity) (Finset.sum_pos' (fun j _ ↦ ?_) ⟨0, Finset.mem_range.mpr hn, ?_⟩)
  · exact mul_nonneg (pow_nonneg hx _) (pow_nonneg hy.le _)
  · simp only [pow_zero, one_mul, Nat.sub_zero]
    exact pow_pos hy _

/-- `tieWinPoly` at equal arguments `(x, x)` equals `x ^ (n - 1)` for `n ≥ 1`. -/
theorem tieWinPoly_self {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    tieWinPoly n x x = x ^ (n - 1) := by
  simp only [tieWinPoly]
  have hsum : ∀ j ∈ Finset.range n, x ^ j * x ^ (n - 1 - j) = x ^ (n - 1) := fun j hj ↦ by
    rw [← pow_add]
    congr 1
    have hlt := Finset.mem_range.mp hj
    omega
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- `tieWinPoly` is symmetric in `(x, y)`. -/
theorem tieWinPoly_comm (n : ℕ) (x y : ℝ) :
    tieWinPoly n x y = tieWinPoly n y x := by
  simp only [tieWinPoly]
  congr 1
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt := Finset.mem_range.mp hj
  rw [show n - 1 - (n - 1 - j) = j by omega, mul_comm]

/-- `tieWinPoly` is nonnegative on nonnegative inputs. -/
theorem tieWinPoly_nonneg (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ tieWinPoly n x y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hx _)
    (pow_nonneg hy _))

/-- `tieWinPoly` is bounded above by `1` on `[0, 1] × [0, 1]`. -/
theorem tieWinPoly_le_one (n : ℕ) {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    tieWinPoly n x y ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [tieWinPoly]
  · calc tieWinPoly n x y
        ≤ tieWinPoly n 1 1 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ hx0 hx1 _) (pow_le_pow_left₀ hy0 hy1 _)
            (pow_nonneg hy0 _) (by positivity)
      _ = 1 := by rw [tieWinPoly_self hn, one_pow]

/-- `tieWinPoly` is monotone in both arguments on `[0, ∞)²`. -/
theorem tieWinPoly_mono (n : ℕ) {x₁ x₂ y₁ y₂ : ℝ} (hx0 : 0 ≤ x₁) (hy0 : 0 ≤ y₁)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    tieWinPoly n x₁ y₁ ≤ tieWinPoly n x₂ y₂ := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  exact mul_le_mul (pow_le_pow_left₀ hx0 hx _) (pow_le_pow_left₀ hy0 hy _)
    (pow_nonneg hy0 _) (pow_nonneg (hx0.trans hx) _)

/-- Algebraic binomial-tie identity:
`∑_{r=0}^{n-1} (1 / (r + 1)) * C(n - 1, r) * (y - x)^r * x^(n - 1 - r) = tieWinPoly n x y`
for all `n ≥ 1` and `x, y : ℝ`. -/
theorem sum_choose_div_eq_tieWinPoly {n : ℕ} (hn : 1 ≤ n) (x y : ℝ) :
    (∑ r ∈ Finset.range n,
      (1 / ((r + 1 : ℕ) : ℝ)) * ((n - 1).choose r : ℝ) * (y - x) ^ r * x ^ (n - 1 - r)) =
    tieWinPoly n x y := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hxy : y = x
  · subst hxy
    rw [tieWinPoly_self hn, Finset.sum_eq_single 0]
    · simp
    · intro r _ hr0
      simp [sub_self, zero_pow hr0]
    · simp [Nat.pos_iff_ne_zero.mp hn]
  · have hsub : y - x ≠ 0 := sub_ne_zero.mpr hxy
    apply mul_left_cancel₀ (mul_ne_zero hn0 hsub)
    have hlhs : (n : ℝ) * (y - x) *
        (∑ r ∈ Finset.range n,
          (1 / ((r + 1 : ℕ) : ℝ)) * ((n - 1).choose r : ℝ) * (y - x) ^ r * x ^ (n - 1 - r)) =
        y ^ n - x ^ n := by
      rw [Finset.mul_sum]
      have hterm : ∀ r ∈ Finset.range n,
          (n : ℝ) * (y - x) *
            ((1 / ((r + 1 : ℕ) : ℝ)) * ((n - 1).choose r : ℝ) * (y - x) ^ r * x ^ (n - 1 - r)) =
          (n.choose (r + 1) : ℝ) * (y - x) ^ (r + 1) * x ^ (n - (r + 1)) := by
        intro r hr
        have hlt := Finset.mem_range.mp hr
        have hchoose_nat : n * (n - 1).choose r = (r + 1) * n.choose (r + 1) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          exact (Nat.add_one_mul_choose_eq m r).trans (Nat.mul_comm _ _)
        have hchoose_real : (n : ℝ) * ((n - 1).choose r : ℝ) =
            ((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ) := by exact_mod_cast hchoose_nat
        have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
        have hexp : n - 1 - r = n - (r + 1) := by omega
        rw [hexp]
        calc (n : ℝ) * (y - x) *
              ((1 / ((r + 1 : ℕ) : ℝ)) * ((n - 1).choose r : ℝ) * (y - x) ^ r * x ^ (n - (r + 1)))
            = ((n : ℝ) * ((n - 1).choose r : ℝ) / ((r + 1 : ℕ) : ℝ)) *
                ((y - x) ^ r * (y - x)) * x ^ (n - (r + 1)) := by ring
          _ = (n.choose (r + 1) : ℝ) * (y - x) ^ (r + 1) * x ^ (n - (r + 1)) := by
                rw [hchoose_real, mul_div_cancel_left₀ _ hr1, pow_succ]
      rw [Finset.sum_congr rfl hterm]
      have hbinom := add_pow (y - x) x n
      rw [sub_add_cancel] at hbinom
      rw [hbinom, Finset.sum_range_succ']
      simp [mul_comm, mul_left_comm, mul_assoc]
    have hrhs : (n : ℝ) * (y - x) * tieWinPoly n x y = y ^ n - x ^ n := by
      simp only [tieWinPoly]
      have hgeom : (y - x) * ∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j) = y ^ n - x ^ n := by
        have h := geom_sum₂_mul y x n
        have hsum_eq : (∑ i ∈ Finset.range n, y ^ i * x ^ (n - 1 - i)) =
            ∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j) := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hlt := Finset.mem_range.mp hi
          rw [show n - 1 - (n - 1 - i) = i by omega, mul_comm]
        rw [← hsum_eq]
        linarith
      calc (n : ℝ) * (y - x) * ((1 / (n : ℝ)) * ∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j))
          = ((n : ℝ) * (1 / (n : ℝ))) *
              ((y - x) * ∑ j ∈ Finset.range n, x ^ j * y ^ (n - 1 - j)) := by ring
        _ = y ^ n - x ^ n := by rw [mul_one_div_cancel hn0, one_mul, hgeom]
    exact hlhs.trans hrhs.symm

/-- `cdfWinProb 0 F x y = 0`. -/
theorem cdfWinProb_zero (F : ℝ → ℝ) (x y : ℝ) : cdfWinProb 0 F x y = 0 :=
  tieWinPoly_zero (F x) (F y)

/-- `cdfWinProb` at equal arguments `(x, x)` equals `(F x) ^ (n - 1)` for `n ≥ 1`. -/
theorem cdfWinProb_self {n : ℕ} (hn : 1 ≤ n) (F : ℝ → ℝ) (x : ℝ) :
    cdfWinProb n F x x = (F x) ^ (n - 1) :=
  tieWinPoly_self hn (F x)

/-- Closed form of `cdfWinProb` for `n = 2`: `Δ_F(x, y) = (F x + F y) / 2`. -/
theorem cdfWinProb_two (F : ℝ → ℝ) (x y : ℝ) :
    cdfWinProb 2 F x y = (F x + F y) / 2 :=
  tieWinPoly_two (F x) (F y)

/-- `cdfWinProb` is nonnegative when `F x, F y ≥ 0`. -/
theorem cdfWinProb_nonneg (n : ℕ) {F : ℝ → ℝ} {x y : ℝ} (hx : 0 ≤ F x) (hy : 0 ≤ F y) :
    0 ≤ cdfWinProb n F x y :=
  tieWinPoly_nonneg n hx hy

/-- `cdfWinProb` is bounded above by `1` when `F x, F y ∈ [0, 1]`. -/
theorem cdfWinProb_le_one (n : ℕ) {F : ℝ → ℝ} {x y : ℝ} (hx0 : 0 ≤ F x) (hx1 : F x ≤ 1)
    (hy0 : 0 ≤ F y) (hy1 : F y ≤ 1) :
    cdfWinProb n F x y ≤ 1 :=
  tieWinPoly_le_one n hx0 hx1 hy0 hy1

/-- `cdfWinProb` is monotone with respect to `F`-values on `[0, ∞)`. -/
theorem cdfWinProb_mono (n : ℕ) {F : ℝ → ℝ} {x₁ x₂ y₁ y₂ : ℝ} (hx0 : 0 ≤ F x₁) (hy0 : 0 ≤ F y₁)
    (hx : F x₁ ≤ F x₂) (hy : F y₁ ≤ F y₂) :
    cdfWinProb n F x₁ y₁ ≤ cdfWinProb n F x₂ y₂ :=
  tieWinPoly_mono n hx0 hy0 hx hy

/-- `cdfWinProb n F x y > 0` whenever `n ≥ 1`, `0 ≤ F x`, and `0 < F y`. -/
theorem cdfWinProb_pos_of_pos_right {n : ℕ} (hn : 1 ≤ n) {F : ℝ → ℝ} {x y : ℝ}
    (hx : 0 ≤ F x) (hy : 0 < F y) :
    0 < cdfWinProb n F x y :=
  tieWinPoly_pos_of_pos_right hn hx hy

/-- Pointwise congruence of `cdfWinProb` with respect to `F`. -/
theorem cdfWinProb_congr {n : ℕ} {F G : ℝ → ℝ} {x y : ℝ} (hx : F x = G x) (hy : F y = G y) :
    cdfWinProb n F x y = cdfWinProb n G x y := by
  simp only [cdfWinProb, hx, hy]

/-- Evaluation of `cdfWinProb n F x y` as `tieWinPoly n a b` when `F x = a` and `F y = b`. -/
theorem cdfWinProb_eq_tieWinPoly_of_eq {n : ℕ} {F : ℝ → ℝ} {x y a b : ℝ}
    (hx : F x = a) (hy : F y = b) :
    cdfWinProb n F x y = tieWinPoly n a b := by
  simp only [cdfWinProb, hx, hy]

/-- Clearing the `1 / n` prefactor of `cdfWinProb` for `n ≥ 1`. -/
theorem mul_cdfWinProb {n : ℕ} (hn : 1 ≤ n) (F : ℝ → ℝ) (x y : ℝ) :
    (n : ℝ) * cdfWinProb n F x y = ∑ j ∈ Finset.range n, (F x) ^ j * (F y) ^ (n - 1 - j) :=
  mul_tieWinPoly hn (F x) (F y)

/-- Difference of two `cdfWinProb` evaluations under the same `F` for `n ≥ 1`. -/
theorem sub_cdfWinProb_eq_div_sum {n : ℕ} (hn : 1 ≤ n) (F : ℝ → ℝ) (x₁ y₁ x₂ y₂ : ℝ) :
    cdfWinProb n F x₁ y₁ - cdfWinProb n F x₂ y₂ =
      (1 / (n : ℝ)) *
        ∑ j ∈ Finset.range n,
          ((F x₁) ^ j * (F y₁) ^ (n - 1 - j) - (F x₂) ^ j * (F y₂) ^ (n - 1 - j)) :=
  sub_tieWinPoly_eq_div_sum hn (F x₁) (F y₁) (F x₂) (F y₂)

/-! ### 2. Canonical jump-point strategies and Chwe's formula -/

/-- Canonical jump-point representation of a monotone strategy in a discrete-bid first-price
auction over `m + 1` strictly ordered bids `0 = bids 0 < bids 1 < ⋯ < bids m < 1` with jump points
`0 = jumps 0 ≤ jumps 1 ≤ ⋯ ≤ jumps (m + 1) = 1`. -/
@[ext]
structure JumpStrategy (m : ℕ) where
  /-- Ordered finite bidding space `b_0, ..., b_m`. -/
  bids : Fin (m + 1) → ℝ
  /-- Jump points `s_0, ..., s_{m+1}`. -/
  jumps : Fin (m + 2) → ℝ
  /-- Lowest bid is `0` (abstention). -/
  bids_zero : bids 0 = 0
  /-- Highest bid lies strictly below `1`. -/
  bids_last_lt_one : bids (Fin.last m) < 1
  /-- Bids are strictly increasing. -/
  bids_strictMono : StrictMono bids
  /-- First jump point is `0`. -/
  jumps_zero : jumps 0 = 0
  /-- Last jump point is `1`. -/
  jumps_last : jumps (Fin.last (m + 1)) = 1
  /-- Jump points are nondecreasing. -/
  jumps_mono : Monotone jumps

namespace JumpStrategy

variable {m : ℕ}

/-- Every bid of a `JumpStrategy` lies in `[0, 1)`. -/
theorem bids_mem_Ico (S : JumpStrategy m) (i : Fin (m + 1)) :
    S.bids i ∈ Ico (0 : ℝ) 1 :=
  ⟨S.bids_zero ▸ S.bids_strictMono.monotone (Fin.zero_le i),
    (S.bids_strictMono.monotone (Fin.le_last i)).trans_lt S.bids_last_lt_one⟩

/-- Every jump point of a `JumpStrategy` lies in `[0, 1]`. -/
theorem jumps_mem_Icc (S : JumpStrategy m) (i : Fin (m + 2)) :
    S.jumps i ∈ Icc (0 : ℝ) 1 :=
  ⟨S.jumps_zero ▸ S.jumps_mono (Fin.zero_le i),
    S.jumps_last ▸ S.jumps_mono (Fin.le_last i)⟩

/-- Finite bidding set `{b_0, ..., b_m}` of `S`. -/
@[expose]
def bidSet (S : JumpStrategy m) : Set ℝ :=
  Set.range S.bids

/-- Function representation `β : ℝ → ℝ` of a `JumpStrategy`: maps `v ≤ 0` to `bids 0 = 0`, maps
`v ∈ (jumps j, jumps (j + 1)]` to `bids j`, and maps `v > 1` to `bids (Fin.last m)`. -/
noncomputable def eval (S : JumpStrategy m) (v : ℝ) : ℝ :=
  @ite ℝ (v ≤ 0) (Classical.propDecidable _) (S.bids 0)
    (@ite ℝ (1 < v) (Classical.propDecidable _) (S.bids (Fin.last m))
      (if h : ∃ j : Fin (m + 1), v ∈ Ioc (S.jumps j.castSucc) (S.jumps j.succ) then
        S.bids (@Finset.min' (Fin (m + 1)) _ (Finset.univ.filter fun j ↦
          @decide (v ∈ Ioc (S.jumps j.castSucc) (S.jumps j.succ)) (Classical.propDecidable _))
          (let ⟨j, hj⟩ := h; ⟨j, by classical simpa using hj⟩))
      else S.bids 0))

/-- For any `v ∈ (0, 1]`, there exists a unique index `j : Fin (m + 1)` such that
`v ∈ (S.jumps j.castSucc, S.jumps j.succ]`. -/
theorem existsUnique_mem_Ioc (S : JumpStrategy m) {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    ∃! j : Fin (m + 1), v ∈ Ioc (S.jumps j.castSucc) (S.jumps j.succ) := by
  classical
  let S_ge : Finset (Fin (m + 2)) := Finset.univ.filter fun k : Fin (m + 2) ↦ v ≤ S.jumps k
  have hS_ne : S_ge.Nonempty :=
    ⟨Fin.last (m + 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.jumps_last.symm ▸ hv1⟩⟩
  let k₀ : Fin (m + 2) := S_ge.min' hS_ne
  have hk₀_le : v ≤ S.jumps k₀ :=
    (Finset.mem_filter.mp (Finset.min'_mem S_ge hS_ne)).2
  have hk₀_ne : k₀ ≠ 0 := by
    intro h0
    rw [h0, S.jumps_zero] at hk₀_le
    linarith
  obtain ⟨j, hj_eq⟩ := Fin.eq_succ_of_ne_zero hk₀_ne
  rw [hj_eq] at hk₀_le
  have hj_gt : S.jumps j.castSucc < v := by
    by_contra hle
    have hmem : j.castSucc ∈ S_ge :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩
    exact (hj_eq ▸ Fin.castSucc_lt_succ).not_ge (S_ge.min'_le j.castSucc hmem)
  refine ⟨j, ⟨hj_gt, hk₀_le⟩, fun j' hj' ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsucc_le : j'.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    exact (hj'.2.trans (S.jumps_mono hsucc_le)).not_gt hj_gt
  · have hsucc_le : j.succ ≤ j'.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    exact (hk₀_le.trans (S.jumps_mono hsucc_le)).not_gt hj'.1

/-- On `(jumps j.castSucc, jumps j.succ]`, `S.eval v = S.bids j`. -/
theorem eval_of_mem_Ioc (S : JumpStrategy m) {j : Fin (m + 1)} {v : ℝ}
    (hv : v ∈ Ioc (S.jumps j.castSucc) (S.jumps j.succ)) :
    S.eval v = S.bids j := by
  classical
  have hv0 : 0 < v := (S.jumps_mem_Icc j.castSucc).1.trans_lt hv.1
  have hv1 : v ≤ 1 := hv.2.trans (S.jumps_mem_Icc j.succ).2
  obtain ⟨_, _, huniq⟩ := S.existsUnique_mem_Ioc hv0 hv1
  have hex : ∃ i : Fin (m + 1), v ∈ Ioc (S.jumps i.castSucc) (S.jumps i.succ) := ⟨j, hv⟩
  simp only [eval, not_le.mpr hv0, ↓reduceIte, not_lt.mpr hv1, hex, ↓reduceDIte]
  congr 1
  set i₀ := (Finset.univ.filter fun j ↦
    @decide (v ∈ Ioc (S.jumps j.castSucc) (S.jumps j.succ)) (Classical.propDecidable _)).min'
    (let ⟨j, hj⟩ := hex; ⟨j, by classical simpa using hj⟩)
  have hmem : i₀ ∈ Finset.univ.filter fun i : Fin (m + 1) ↦
      @decide (v ∈ Ioc (S.jumps i.castSucc) (S.jumps i.succ)) (Classical.propDecidable _) :=
    Finset.min'_mem _ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hmem
  exact (huniq i₀ hmem).trans (huniq j hv).symm

/-- For `v ≤ 0`, `S.eval v = S.bids 0 = 0`. -/
theorem eval_of_nonpos (S : JumpStrategy m) {v : ℝ} (hv : v ≤ 0) :
    S.eval v = 0 := by
  classical
  simp [eval, hv, S.bids_zero]

/-- `S.eval` is globally monotone on `ℝ`. -/
theorem monotone_eval (S : JumpStrategy m) :
    Monotone S.eval := by
  intro x y hxy
  by_cases hx0 : x ≤ 0
  · rw [S.eval_of_nonpos hx0]
    by_cases hy0 : y ≤ 0
    · rw [S.eval_of_nonpos hy0]
    · push Not at hy0
      by_cases hy1 : 1 < y
      · classical
        have : S.eval y = S.bids (Fin.last m) := by simp [eval, not_le.mpr hy0, hy1]
        rw [this]
        exact (S.bids_mem_Ico _).1
      · push Not at hy1
        obtain ⟨j, hj, -⟩ := S.existsUnique_mem_Ioc hy0 hy1
        rw [S.eval_of_mem_Ioc hj]
        exact (S.bids_mem_Ico j).1
  · push Not at hx0
    have hy0 : 0 < y := hx0.trans_le hxy
    by_cases hy1 : 1 < y
    · classical
      have hy_eq : S.eval y = S.bids (Fin.last m) := by simp [eval, not_le.mpr hy0, hy1]
      rw [hy_eq]
      by_cases hx1 : 1 < x
      · have hx_eq : S.eval x = S.bids (Fin.last m) := by simp [eval, not_le.mpr hx0, hx1]
        rw [hx_eq]
      · push Not at hx1
        obtain ⟨i, hi, -⟩ := S.existsUnique_mem_Ioc hx0 hx1
        rw [S.eval_of_mem_Ioc hi]
        exact S.bids_strictMono.monotone (Fin.le_last i)
    · push Not at hy1
      have hx1 : x ≤ 1 := hxy.trans hy1
      obtain ⟨i, hi, -⟩ := S.existsUnique_mem_Ioc hx0 hx1
      obtain ⟨j, hj, -⟩ := S.existsUnique_mem_Ioc hy0 hy1
      rw [S.eval_of_mem_Ioc hi, S.eval_of_mem_Ioc hj]
      refine S.bids_strictMono.monotone ?_
      by_contra hlt
      push Not at hlt
      have hle_j : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
      have hyx : y < x := (hj.2.trans (S.jumps_mono hle_j)).trans_lt hi.1
      exact hyx.not_ge hxy

/-- `S.eval` maps `[0, 1]` into `S.bidSet`. -/
theorem isBiddingStrategy_eval (S : JumpStrategy m) :
    IsBiddingStrategy S.bidSet S.eval := by
  intro v hv
  rcases eq_or_lt_of_le hv.1 with rfl | hv0
  · rw [S.eval_of_nonpos le_rfl, ← S.bids_zero]
    exact ⟨0, rfl⟩
  · obtain ⟨j, hj, -⟩ := S.existsUnique_mem_Ioc hv0 hv.2
    rw [S.eval_of_mem_Ioc hj]
    exact ⟨j, rfl⟩

/-- `S.eval` satisfies no-overbidding whenever `bids j ≤ jumps j.castSucc` for every active
bid (`jumps j.castSucc < jumps j.succ`). -/
theorem isNoOverbidding_eval (S : JumpStrategy m)
    (hcond : ∀ j : Fin (m + 1), S.jumps j.castSucc < S.jumps j.succ →
      S.bids j ≤ S.jumps j.castSucc) :
    IsNoOverbidding S.eval := by
  intro v hv
  rcases eq_or_lt_of_le hv.1 with rfl | hv0
  · rw [S.eval_of_nonpos le_rfl]
  · obtain ⟨j, hj, -⟩ := S.existsUnique_mem_Ioc hv0 hv.2
    rw [S.eval_of_mem_Ioc hj]
    exact (hcond j (hj.1.trans_le hj.2)).trans hj.1.le

end JumpStrategy

/-- **Chwe's Discrete-Bid Winning-Probability Theorem**: For `n ≥ 1` bidders with atomless i.i.d.
valuations supported in `[0, 1]` and a canonical jump-point strategy `S : JumpStrategy m`, the
interim winning probability at bid `S.bids j` equals
`cdfWinProb n (cdf μ) (S.jumps j.castSucc) (S.jumps j.succ)`. -/
theorem interimWinProb_jumpStrategy_eq {n m : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1)
    (S : JumpStrategy m) (j : Fin (m + 1)) :
    interimWinProb n μ S.eval (S.bids j) =
      cdfWinProb n (cdf μ) (S.jumps j.castSucc) (S.jumps j.succ) := by
  classical
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin (n - 1) ↦ μ) := inferInstance
  have hae01 : ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) 1 := by
    have hae_icc : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]; exact measure_mono_null (compl_subset_compl.mpr hsupp) μ.measure_compl_support
    have h0 : μ {0} = 0 := measure_singleton 0
    filter_upwards [hae_icc, compl_mem_ae_iff.mpr h0] with x hx hx0
    exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩
  have hpre_eq : ∀ x ∈ Ioc (0 : ℝ) 1,
      (S.eval x = S.bids j ↔ x ∈ Ioc (S.jumps j.castSucc) (S.jumps j.succ)) := by
    intro x hx
    obtain ⟨k, hk, huniq⟩ := S.existsUnique_mem_Ioc hx.1 hx.2
    rw [S.eval_of_mem_Ioc hk, S.bids_strictMono.injective.eq_iff]
    exact ⟨fun hkj ↦ hkj ▸ hk, fun hxj ↦ (huniq j hxj).symm⟩
  have hpre_lt : ∀ x ∈ Ioc (0 : ℝ) 1,
      (S.eval x < S.bids j ↔ x ∈ Ioc 0 (S.jumps j.castSucc)) := by
    intro x hx
    obtain ⟨k, hk, -⟩ := S.existsUnique_mem_Ioc hx.1 hx.2
    rw [S.eval_of_mem_Ioc hk, S.bids_strictMono.lt_iff_lt]
    refine ⟨fun hkj ↦ ⟨hx.1, hk.2.trans (S.jumps_mono (Fin.succ_le_castSucc_iff.mpr hkj))⟩,
      fun hxj ↦ ?_⟩
    by_contra hge
    push Not at hge
    have hle : S.jumps j.castSucc ≤ S.jumps k.castSucc :=
      S.jumps_mono (Fin.castSucc_le_castSucc_iff.mpr hge)
    exact (hle.trans_lt hk.1).not_ge hxj.2
  have hmeas_eq : μ.real {x : ℝ | S.eval x = S.bids j} =
      cdf μ (S.jumps j.succ) - cdf μ (S.jumps j.castSucc) := by
    have hae_set : ({x : ℝ | S.eval x = S.bids j} : Set ℝ) =ᵐ[μ]
        Ioc (S.jumps j.castSucc) (S.jumps j.succ) := by
      filter_upwards [hae01] with x hx
      simpa using hpre_eq x hx
    rw [measureReal_congr hae_set,
      Measure.measureReal_Ioc_eq_cdf_sub μ (S.jumps_mono Fin.castSucc_lt_succ.le)]
  have hmeas_lt : μ.real {x : ℝ | S.eval x < S.bids j} = cdf μ (S.jumps j.castSucc) := by
    have hae_set : ({x : ℝ | S.eval x < S.bids j} : Set ℝ) =ᵐ[μ]
        Ioc 0 (S.jumps j.castSucc) := by
      filter_upwards [hae01] with x hx
      simpa using hpre_lt x hx
    rw [measureReal_congr hae_set,
      Measure.measureReal_Ioc_eq_cdf_sub μ (S.jumps_mem_Icc j.castSucc).1,
      cdf_zero_of_support_subset hsupp, sub_zero]
  let A_eq : Set ℝ := {x : ℝ | S.eval x = S.bids j}
  let A_lt : Set ℝ := {x : ℝ | S.eval x < S.bids j}
  have hm_eq : MeasurableSet A_eq := S.monotone_eval.measurable (measurableSet_singleton _)
  have hm_lt : MeasurableSet A_lt := S.monotone_eval.measurable measurableSet_Iio
  let box (T : Finset (Fin (n - 1))) : Set (Fin (n - 1) → ℝ) :=
    Set.univ.pi fun k ↦ if k ∈ T then A_eq else A_lt
  have hbox_meas : ∀ T, MeasurableSet (box T) := fun T ↦
    MeasurableSet.univ_pi fun k ↦ by split_ifs; exacts [hm_eq, hm_lt]
  have hpw_eq : ∀ w : Fin (n - 1) → ℝ,
      opponentWinShare (S.bids j) (fun k ↦ S.eval (w k)) =
        ∑ T ∈ (Finset.univ : Finset (Fin (n - 1))).powerset,
          (box T).indicator (fun _ ↦ (1 : ℝ) / ((T.card + 1 : ℕ) : ℝ)) w := by
    intro w
    by_cases hall : ∀ k : Fin (n - 1), S.eval (w k) ≤ S.bids j
    · set T₀ : Finset (Fin (n - 1)) := Finset.univ.filter fun k ↦ S.eval (w k) = S.bids j
      rw [Finset.sum_eq_single T₀]
      · have hmem : w ∈ box T₀ := by
          intro k _
          by_cases hk : S.eval (w k) = S.bids j
          · simp [T₀, A_eq, hk]
          · simp [T₀, A_lt, hk, lt_of_le_of_ne (hall k) hk]
        have hcard : {k : Fin (n - 1) | S.eval (w k) = S.bids j}.ncard = T₀.card := by
          rw [← Set.ncard_coe_finset]
          congr 1; ext k; simp [T₀]
        rw [opponentWinShare_of_forall_le hall, hcard, Set.indicator_of_mem hmem]
      · intro T _ hne
        have hnotmem : w ∉ box T := by
          intro hmem
          apply hne
          ext k
          have hk := hmem k (mem_univ k)
          simp only [T₀, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hkt : k ∈ T
          · simp only [hkt, ↓reduceIte, A_eq, mem_ofPred_eq] at hk
            exact ⟨fun _ ↦ hk, fun _ ↦ hkt⟩
          · simp only [hkt, ↓reduceIte, A_lt, mem_ofPred_eq] at hk
            exact ⟨fun hf ↦ False.elim (hkt hf), fun h ↦ False.elim (hk.ne h)⟩
        exact Set.indicator_of_notMem hnotmem _
      · simp
    · rw [opponentWinShare_of_not_forall_le hall]
      symm
      refine Finset.sum_eq_zero fun T _ ↦ ?_
      have hnotmem : w ∉ box T := by
        intro hmem
        apply hall
        intro k
        have hk := hmem k (mem_univ k)
        by_cases hkt : k ∈ T
        · simp only [hkt, ↓reduceIte, A_eq, mem_ofPred_eq] at hk
          exact hk.le
        · simp only [hkt, ↓reduceIte, A_lt, mem_ofPred_eq] at hk
          exact hk.le
      exact Set.indicator_of_notMem hnotmem _
  rw [interimWinProb_eq_integral_opponentWinShare]
  simp_rw [hpw_eq]
  rw [integral_finsetSum _ fun T _ ↦ (integrable_const _).indicator (hbox_meas T)]
  have hbox_int : ∀ T : Finset (Fin (n - 1)),
      (∫ w, (box T).indicator (fun _ ↦ (1 : ℝ) / ((T.card + 1 : ℕ) : ℝ)) w
          ∂Measure.pi (fun _ ↦ μ)) =
        (1 / ((T.card + 1 : ℕ) : ℝ)) *
          (cdf μ (S.jumps j.succ) - cdf μ (S.jumps j.castSucc)) ^ T.card *
          (cdf μ (S.jumps j.castSucc)) ^ (n - 1 - T.card) := by
    intro T
    rw [integral_indicator_const _ (hbox_meas T), smul_eq_mul, mul_comm, measureReal_def,
      Measure.pi_pi, ENNReal.toReal_prod]
    have hprod : (∏ k : Fin (n - 1), (μ (if k ∈ T then A_eq else A_lt)).toReal) =
        (μ.real A_eq) ^ T.card * (μ.real A_lt) ^ (n - 1 - T.card) := by
      have hlhs_eq : (∏ k : Fin (n - 1), (μ (if k ∈ T then A_eq else A_lt)).toReal) =
          ∏ k ∈ Finset.univ, if k ∈ T then μ.real A_eq else μ.real A_lt := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        split_ifs <;> rfl
      have hf1 : (Finset.univ.filter fun k ↦ k ∈ T) = T := by ext k; simp
      have hf2 : (Finset.univ.filter fun k ↦ k ∉ T) = Finset.univ \ T := by ext k; simp
      have h2 : (Finset.univ \ T).card = n - 1 - T.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
      rw [hlhs_eq, Finset.prod_ite, hf1, hf2, Finset.prod_const, Finset.prod_const, h2]
    rw [hprod, hmeas_eq, hmeas_lt, ← mul_assoc]
  rw [Finset.sum_congr rfl fun T _ ↦ hbox_int T]
  have hmaps : ∀ T ∈ (Finset.univ : Finset (Fin (n - 1))).powerset, T.card ∈ Finset.range n := by
    intro T _
    rw [Finset.mem_range]
    have hle : T.card ≤ (Finset.univ : Finset (Fin (n - 1))).card :=
      Finset.card_le_card (Finset.subset_univ T)
    rw [Finset.card_fin] at hle
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ r ∈ Finset.range n,
      (∑ T ∈ (Finset.univ : Finset (Fin (n - 1))).powerset.filter (fun T ↦ T.card = r),
        (1 / ((T.card + 1 : ℕ) : ℝ)) *
          (cdf μ (S.jumps j.succ) - cdf μ (S.jumps j.castSucc)) ^ T.card *
          (cdf μ (S.jumps j.castSucc)) ^ (n - 1 - T.card)) =
      (1 / ((r + 1 : ℕ) : ℝ)) * ((n - 1).choose r : ℝ) *
        (cdf μ (S.jumps j.succ) - cdf μ (S.jumps j.castSucc)) ^ r *
        (cdf μ (S.jumps j.castSucc)) ^ (n - 1 - r) := by
    intro r _
    have hcongr : ∀ T ∈ (Finset.univ : Finset (Fin (n - 1))).powerset.filter (fun T ↦ T.card = r),
        (1 / ((T.card + 1 : ℕ) : ℝ)) *
          (cdf μ (S.jumps j.succ) - cdf μ (S.jumps j.castSucc)) ^ T.card *
          (cdf μ (S.jumps j.castSucc)) ^ (n - 1 - T.card) =
        (1 / ((r + 1 : ℕ) : ℝ)) *
          (cdf μ (S.jumps j.succ) - cdf μ (S.jumps j.castSucc)) ^ r *
          (cdf μ (S.jumps j.castSucc)) ^ (n - 1 - r) := by
      intro T hT
      rw [(Finset.mem_filter.mp hT).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, ← Finset.powersetCard_eq_filter,
      Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hfiber, sum_choose_div_eq_tieWinPoly hn, cdfWinProb]

/-- **Chwe's Discrete-Bid Interim Utility Formula**: Under an atomless i.i.d. prior supported in
`[0, 1]`, the interim utility of bidding `S.bids j` at true value `v` equals
`(v - S.bids j) * cdfWinProb n (cdf μ) (S.jumps j.castSucc) (S.jumps j.succ)`. -/
theorem interimUtility_jumpStrategy_eq {n m : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hsupp : μ.support ⊆ Icc (0 : ℝ) 1)
    (S : JumpStrategy m) (j : Fin (m + 1)) (v : ℝ) :
    interimUtility n μ S.eval (S.bids j) v =
      (v - S.bids j) * cdfWinProb n (cdf μ) (S.jumps j.castSucc) (S.jumps j.succ) := by
  rw [interimUtility_eq_sub_mul_interimWinProb, interimWinProb_jumpStrategy_eq hn hsupp S j]

-- Non-vacuity witness on a non-degenerate 2-bid `JumpStrategy` (`b = (0, 1/3)`, `s = (0, 1/2, 1)`).
example :
    ∃ S : JumpStrategy 1, IsNoOverbidding S.eval ∧ S.eval (3 / 4 : ℝ) = (1 / 3 : ℝ) := by
  let S : JumpStrategy 1 :=
    { bids := ![0, (1 / 3 : ℝ)]
      jumps := ![0, (1 / 2 : ℝ), 1]
      bids_zero := rfl
      bids_last_lt_one := by norm_num [Fin.last]
      bids_strictMono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
      jumps_zero := rfl
      jumps_last := rfl
      jumps_mono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num }
  refine ⟨S, S.isNoOverbidding_eval fun j _ ↦ ?_, ?_⟩
  · fin_cases j <;> simp [S]; norm_num
  · exact S.eval_of_mem_Ioc (j := 1) ⟨by simp [S]; norm_num, by simp [S]; norm_num⟩

end PaperLib.FirstPriceAuction
