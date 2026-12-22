module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Constant-Function Market Makers, Reserve Grids, and Order-Statistics Dispersion

This module develops a foundational mathematical framework for two-asset constant-function market
makers (CFMMs), finite reserve grids, discrete and marginal exchange rates, fee-adjusted slippage
decompositions, constant-product market maker (CPMM) instantiations, and bivariate order-statistics
dispersion under location-scale families.

## Main declarations

- `ProbabilityTheory.ConstantFunctionMarketMaker`, `ProbabilityTheory.IsCFMM`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.levelFun_strictAntiOn`: two-asset CFMM
  interface (`tradingFun`, `depth`, `levelFun`) and strict antitonicity of the level curve on
  `(0, ∞)`.
- `ProbabilityTheory.ReserveGrid`, `ProbabilityTheory.IsReserveGrid`,
  `ProbabilityTheory.ReserveGrid.pos`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.reserveX_strictAnti`: strictly increasing positive
  risky-asset reserve grids and induced strictly decreasing numéraire reserves.
- `ProbabilityTheory.ReserveGrid.stepDelta`, `ProbabilityTheory.ReserveGrid.stepDelta_pos`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.marginalRate`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.buyRate`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.sellRate`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.buyRateAt`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.sellRateAt`,
  `ProbabilityTheory.ReserveGrid.buyDeltaAt`, `ProbabilityTheory.ReserveGrid.sellDeltaAt`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.buyRateAt_succ_eq_sellRateAt`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.sellRate_lt_marginalRate_lt_buyRate`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.tendsto_buySlope_zero`,
  `ProbabilityTheory.ConstantFunctionMarketMaker.tendsto_sellSlope_zero`: discrete grid quotes,
  adjacency identity, strict convexity bid--mid--ask ordering, and infinitesimal spread limits.
- `ProbabilityTheory.feeBuyRate`, `ProbabilityTheory.feeSellRate`,
  `ProbabilityTheory.buySlippage_eq_convexity_add_fee`,
  `ProbabilityTheory.sellSlippage_eq_convexity_add_fee`: fee-adjusted quotes and additive
  convexity-plus-fee slippage decompositions.
- `ProbabilityTheory.cpmmMarketMaker`, `ProbabilityTheory.isCFMM_cpmmMarketMaker`,
  `ProbabilityTheory.strictConvexOn_cpmmMarketMaker`,
  `ProbabilityTheory.marginalRate_cpmmMarketMaker`, `ProbabilityTheory.cpmmPriceGrid`,
  `ProbabilityTheory.isReserveGrid_cpmmPriceGrid`, `ProbabilityTheory.marginalRate_cpmmPriceGrid`,
  `ProbabilityTheory.buyRate_cpmmPriceGrid`: constant-product market maker (`x * y = p ^ 2`),
  constant-price-step reserve grid, and geometric-mean discrete execution rates.
- `ProbabilityTheory.integral_min_locationScale`, `ProbabilityTheory.integral_max_locationScale`,
  `ProbabilityTheory.strictAntiOn_integral_min_locationScale`,
  `ProbabilityTheory.strictMonoOn_integral_max_locationScale`,
  `ProbabilityTheory.exists_iid_twoPoint_variance_lt_and_integral_min_lt`: location-scale
  bivariate minimum and maximum expectation formulas, strict scale monotonicity, and a `Bool × Bool`
  product-PMF witness separating variance ordering from expected-minimum ordering across general
  i.i.d. zero-mean laws.

## References

* Leonardo Baggiani, Martin Herdegen, Leandro Sanchez-Betancourt, *Competition between DEXs
  through Dynamic Fees*, arXiv:2603.09669 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators MeasureTheory ProbabilityTheory ENNReal

namespace ProbabilityTheory

/-! ### 1. Constant-Function Market Makers -/

section CFMM

/-- A two-asset constant-function market maker (CFMM) exchanging a numéraire reserve (`x`) and a
risky-asset reserve (`y`), specified by its invariant trading function `tradingFun x y`, target
invariant depth `depth`, and level-curve map `levelFun y` expressing the numéraire reserve as a
function of the risky reserve. -/
@[ext]
structure ConstantFunctionMarketMaker where
  /-- Trading invariant function `(x, y) ↦ f(x, y)` of numéraire and risky reserves. -/
  tradingFun : ℝ → ℝ → ℝ
  /-- Target invariant level `p ^ 2` of the pool. -/
  depth : ℝ
  /-- Level-curve map `y ↦ φ(y)` giving the numéraire reserve as a function of risky reserve `y`. -/
  levelFun : ℝ → ℝ

/-- Typeclass asserting that a `ConstantFunctionMarketMaker` has positive depth, positive
numéraire reserves on `(0, ∞)`, satisfies `tradingFun (levelFun y) y = depth` for all `y > 0`,
and has strictly increasing `tradingFun` in each reserve coordinate on `(0, ∞)`. -/
class IsCFMM (M : ConstantFunctionMarketMaker) : Prop where
  depth_pos : 0 < M.depth
  levelFun_pos : ∀ {y : ℝ}, 0 < y → 0 < M.levelFun y
  tradingFun_levelFun : ∀ {y : ℝ}, 0 < y → M.tradingFun (M.levelFun y) y = M.depth
  tradingFun_strictMono_left :
    ∀ {y : ℝ}, 0 < y → StrictMonoOn (fun x ↦ M.tradingFun x y) (Set.Ioi 0)
  tradingFun_strictMono_right :
    ∀ {x : ℝ}, 0 < x → StrictMonoOn (fun y ↦ M.tradingFun x y) (Set.Ioi 0)

/-- For any CFMM `M`, the level-curve map `M.levelFun` is strictly antitone on `(0, ∞)`. -/
theorem ConstantFunctionMarketMaker.levelFun_strictAntiOn
    (M : ConstantFunctionMarketMaker) [IsCFMM M] :
    StrictAntiOn M.levelFun (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  by_contra hlt
  push Not at hlt
  have hx₁ : M.levelFun y₁ ∈ Set.Ioi 0 := IsCFMM.levelFun_pos hy₁
  have hx₂ : M.levelFun y₂ ∈ Set.Ioi 0 := IsCFMM.levelFun_pos hy₂
  have h₁ : M.tradingFun (M.levelFun y₁) y₁ ≤ M.tradingFun (M.levelFun y₂) y₁ :=
    (IsCFMM.tradingFun_strictMono_left hy₁).monotoneOn hx₁ hx₂ hlt
  have h₂ : M.tradingFun (M.levelFun y₂) y₁ < M.tradingFun (M.levelFun y₂) y₂ :=
    IsCFMM.tradingFun_strictMono_right hx₂ hy₁ hy₂ hy
  have hlt_depth := lt_of_le_of_lt h₁ h₂
  rw [IsCFMM.tradingFun_levelFun hy₁, IsCFMM.tradingFun_levelFun hy₂] at hlt_depth
  exact lt_irrefl M.depth hlt_depth

end CFMM

/-! ### 2. Finite Reserve Grids -/

section ReserveGrids

/-- A finite grid of `2 * halfLen + 1` risky-asset reserve levels `y₀, y₁, …, y_{2N}`. -/
@[ext]
structure ReserveGrid where
  /-- Half-length `N` of the symmetric `2 * N + 1` grid index set. -/
  halfLen : ℕ
  /-- Monotone map `k ↦ y_k` assigning risky-asset reserve levels to grid indices. -/
  grid : Fin (2 * halfLen + 1) → ℝ

/-- Typeclass asserting that `G : ReserveGrid` starts strictly above zero (`0 < G.grid 0`) and
is strictly increasing along `Fin (2 * G.halfLen + 1)`. -/
class IsReserveGrid (G : ReserveGrid) : Prop where
  zero_lt_base : 0 < G.grid 0
  strictMono_grid : StrictMono G.grid

/-- Every reserve level `G.grid j` on a valid reserve grid `G` is strictly positive. -/
theorem ReserveGrid.pos (G : ReserveGrid) [IsReserveGrid G]
    (j : Fin (2 * G.halfLen + 1)) : 0 < G.grid j :=
  lt_of_lt_of_le IsReserveGrid.zero_lt_base
    (IsReserveGrid.strictMono_grid.monotone (Fin.zero_le j))

/-- Along a valid reserve grid `G`, the numéraire reserves `j ↦ M.levelFun (G.grid j)` of any
CFMM `M` are strictly antitone. -/
theorem ConstantFunctionMarketMaker.reserveX_strictAnti
    (M : ConstantFunctionMarketMaker) (G : ReserveGrid) [IsCFMM M] [IsReserveGrid G] :
    StrictAnti (fun j ↦ M.levelFun (G.grid j)) :=
  fun i j hij ↦ M.levelFun_strictAntiOn (G.pos i) (G.pos j)
    (IsReserveGrid.strictMono_grid hij)

end ReserveGrids

/-! ### 3. Discrete & Marginal Exchange Rates -/

section ExchangeRates

/-- Risky-asset step size `G.grid j.succ - G.grid j.castSucc` across interval `j` of `G`. -/
def ReserveGrid.stepDelta (G : ReserveGrid) (j : Fin (2 * G.halfLen)) : ℝ :=
  G.grid j.succ - G.grid j.castSucc

/-- Unfolding formula for `ProbabilityTheory.ReserveGrid.stepDelta`. -/
lemma ReserveGrid.stepDelta_def (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    G.stepDelta j = G.grid j.succ - G.grid j.castSucc :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.ReserveGrid.stepDelta`. -/
@[simp, grind =]
lemma ReserveGrid.stepDelta_apply (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    G.stepDelta j = G.grid j.succ - G.grid j.castSucc :=
  rfl

/-- Every step size `G.stepDelta j` on a valid reserve grid `G` is strictly positive. -/
theorem ReserveGrid.stepDelta_pos (G : ReserveGrid) [IsReserveGrid G]
    (j : Fin (2 * G.halfLen)) : 0 < G.stepDelta j := by
  rw [stepDelta_apply, sub_pos]
  exact IsReserveGrid.strictMono_grid j.castSucc_lt_succ

/-- Marginal exchange rate `-deriv M.levelFun y` (numéraire per unit of risky asset) at risky
reserve level `y`. -/
def ConstantFunctionMarketMaker.marginalRate (M : ConstantFunctionMarketMaker) (y : ℝ) : ℝ :=
  -deriv M.levelFun y

/-- Unfolding formula for `ProbabilityTheory.ConstantFunctionMarketMaker.marginalRate`. -/
lemma ConstantFunctionMarketMaker.marginalRate_def (M : ConstantFunctionMarketMaker) (y : ℝ) :
    M.marginalRate y = -deriv M.levelFun y :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.ConstantFunctionMarketMaker.marginalRate`. -/
@[simp, grind =]
lemma ConstantFunctionMarketMaker.marginalRate_apply (M : ConstantFunctionMarketMaker) (y : ℝ) :
    M.marginalRate y = -deriv M.levelFun y :=
  rfl

/-- Effective exchange rate for buying `G.stepDelta j` units of risky asset starting from
`G.grid j.succ` down to `G.grid j.castSucc`. -/
def ConstantFunctionMarketMaker.buyRate (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (j : Fin (2 * G.halfLen)) : ℝ :=
  (M.levelFun (G.grid j.castSucc) - M.levelFun (G.grid j.succ)) / G.stepDelta j

/-- Unfolding formula for `ProbabilityTheory.ConstantFunctionMarketMaker.buyRate`. -/
lemma ConstantFunctionMarketMaker.buyRate_def (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (j : Fin (2 * G.halfLen)) :
    M.buyRate G j =
      (M.levelFun (G.grid j.castSucc) - M.levelFun (G.grid j.succ)) / G.stepDelta j :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.ConstantFunctionMarketMaker.buyRate`. -/
@[simp, grind =]
lemma ConstantFunctionMarketMaker.buyRate_apply (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (j : Fin (2 * G.halfLen)) :
    M.buyRate G j =
      (M.levelFun (G.grid j.castSucc) - M.levelFun (G.grid j.succ)) / G.stepDelta j :=
  rfl

/-- Effective exchange rate for selling `G.stepDelta j` units of risky asset starting from
`G.grid j.castSucc` up to `G.grid j.succ`. -/
def ConstantFunctionMarketMaker.sellRate (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (j : Fin (2 * G.halfLen)) : ℝ :=
  (M.levelFun (G.grid j.castSucc) - M.levelFun (G.grid j.succ)) / G.stepDelta j

/-- Unfolding formula for `ProbabilityTheory.ConstantFunctionMarketMaker.sellRate`. -/
lemma ConstantFunctionMarketMaker.sellRate_def (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (j : Fin (2 * G.halfLen)) :
    M.sellRate G j =
      (M.levelFun (G.grid j.castSucc) - M.levelFun (G.grid j.succ)) / G.stepDelta j :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.ConstantFunctionMarketMaker.sellRate`. -/
@[simp, grind =]
lemma ConstantFunctionMarketMaker.sellRate_apply (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (j : Fin (2 * G.halfLen)) :
    M.sellRate G j =
      (M.levelFun (G.grid j.castSucc) - M.levelFun (G.grid j.succ)) / G.stepDelta j :=
  rfl

/-- Across the same grid interval `j`, the buy rate from `j.succ` to `j.castSucc` equals the sell
rate from `j.castSucc` to `j.succ`. -/
lemma ConstantFunctionMarketMaker.buyRate_eq_sellRate (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    M.buyRate G j = M.sellRate G j :=
  rfl

/-- Every discrete buy rate on a valid CFMM and reserve grid is strictly positive. -/
theorem ConstantFunctionMarketMaker.buyRate_pos (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) [IsCFMM M] [IsReserveGrid G] (j : Fin (2 * G.halfLen)) :
    0 < M.buyRate G j := by
  rw [buyRate_apply]
  exact div_pos (sub_pos.mpr (M.reserveX_strictAnti G j.castSucc_lt_succ))
    (G.stepDelta_pos j)

/-- Every discrete sell rate on a valid CFMM and reserve grid is strictly positive. -/
theorem ConstantFunctionMarketMaker.sellRate_pos (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) [IsCFMM M] [IsReserveGrid G] (j : Fin (2 * G.halfLen)) :
    0 < M.sellRate G j :=
  M.buyRate_pos G j

/-- Grid-point indexed buy rate at grid node `k`, stepping down to `k - 1` when `0 < k.val` and
defaulting to `0` at `k = 0`. -/
def ConstantFunctionMarketMaker.buyRateAt (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (k : Fin (2 * G.halfLen + 1)) : ℝ :=
  if h : 0 < k.val then M.buyRate G ⟨k.val - 1, by omega⟩ else 0

/-- Unfolding formula for `ProbabilityTheory.ConstantFunctionMarketMaker.buyRateAt`. -/
lemma ConstantFunctionMarketMaker.buyRateAt_def (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) :
    M.buyRateAt G k =
      if h : 0 < k.val then M.buyRate G ⟨k.val - 1, by omega⟩ else 0 :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.ConstantFunctionMarketMaker.buyRateAt`. -/
@[simp, grind =]
lemma ConstantFunctionMarketMaker.buyRateAt_apply (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) :
    M.buyRateAt G k =
      if h : 0 < k.val then M.buyRate G ⟨k.val - 1, by omega⟩ else 0 :=
  rfl

/-- Grid-point indexed sell rate at grid node `k`, stepping up to `k + 1` when
`k.val < 2 * G.halfLen` and defaulting to `0` at `k = 2 * G.halfLen`. -/
def ConstantFunctionMarketMaker.sellRateAt (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (k : Fin (2 * G.halfLen + 1)) : ℝ :=
  if h : k.val < 2 * G.halfLen then M.sellRate G ⟨k.val, h⟩ else 0

/-- Unfolding formula for `ProbabilityTheory.ConstantFunctionMarketMaker.sellRateAt`. -/
lemma ConstantFunctionMarketMaker.sellRateAt_def (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) :
    M.sellRateAt G k = if h : k.val < 2 * G.halfLen then M.sellRate G ⟨k.val, h⟩ else 0 :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.ConstantFunctionMarketMaker.sellRateAt`. -/
@[simp, grind =]
lemma ConstantFunctionMarketMaker.sellRateAt_apply (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) :
    M.sellRateAt G k = if h : k.val < 2 * G.halfLen then M.sellRate G ⟨k.val, h⟩ else 0 :=
  rfl

/-- Grid-point indexed risky-asset buy step size at node `k`, equal to `G.stepDelta (k - 1)` when
`0 < k.val` and `0` at `k = 0`. -/
def ReserveGrid.buyDeltaAt (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) : ℝ :=
  if h : 0 < k.val then G.stepDelta ⟨k.val - 1, by omega⟩ else 0

/-- Unfolding formula for `ProbabilityTheory.ReserveGrid.buyDeltaAt`. -/
lemma ReserveGrid.buyDeltaAt_def (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) :
    G.buyDeltaAt k =
      if h : 0 < k.val then G.stepDelta ⟨k.val - 1, by omega⟩ else 0 :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.ReserveGrid.buyDeltaAt`. -/
@[simp, grind =]
lemma ReserveGrid.buyDeltaAt_apply (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) :
    G.buyDeltaAt k =
      if h : 0 < k.val then G.stepDelta ⟨k.val - 1, by omega⟩ else 0 :=
  rfl

/-- Grid-point indexed risky-asset sell step size at node `k`, equal to `G.stepDelta k` when
`k.val < 2 * G.halfLen` and `0` at `k = 2 * G.halfLen`. -/
def ReserveGrid.sellDeltaAt (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) : ℝ :=
  if h : k.val < 2 * G.halfLen then G.stepDelta ⟨k.val, h⟩ else 0

/-- Unfolding formula for `ProbabilityTheory.ReserveGrid.sellDeltaAt`. -/
lemma ReserveGrid.sellDeltaAt_def (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) :
    G.sellDeltaAt k = if h : k.val < 2 * G.halfLen then G.stepDelta ⟨k.val, h⟩ else 0 :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.ReserveGrid.sellDeltaAt`. -/
@[simp, grind =]
lemma ReserveGrid.sellDeltaAt_apply (G : ReserveGrid) (k : Fin (2 * G.halfLen + 1)) :
    G.sellDeltaAt k = if h : k.val < 2 * G.halfLen then G.stepDelta ⟨k.val, h⟩ else 0 :=
  rfl

/-- At successor index `j.succ`, `M.buyRateAt G j.succ` evaluates to `M.buyRate G j`. -/
lemma ConstantFunctionMarketMaker.buyRateAt_succ (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    M.buyRateAt G j.succ = M.buyRate G j := by
  rw [buyRateAt_apply]
  split_ifs with h
  · have hij : (⟨j.succ.val - 1, by omega⟩ : Fin (2 * G.halfLen)) = j :=
      Fin.ext (Nat.succ_sub_one j.val)
    rw [hij]
  · exact False.elim (h (Nat.succ_pos j.val))

/-- At boundary index `0`, `M.buyRateAt G 0` evaluates to `0`. -/
lemma ConstantFunctionMarketMaker.buyRateAt_zero (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) :
    M.buyRateAt G 0 = 0 := by
  rw [buyRateAt_apply]
  simp

/-- At embedded index `j.castSucc`, `M.sellRateAt G j.castSucc` evaluates to `M.sellRate G j`. -/
lemma ConstantFunctionMarketMaker.sellRateAt_castSucc (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    M.sellRateAt G j.castSucc = M.sellRate G j := by
  rw [sellRateAt_apply]
  split_ifs with h
  · have hij : (⟨j.castSucc.val, h⟩ : Fin (2 * G.halfLen)) = j :=
      Fin.ext (Fin.val_castSucc j)
    rw [hij]
  · simp [Fin.val_castSucc] at h

/-- At upper boundary index `2 * G.halfLen`, `M.sellRateAt G` evaluates to `0`. -/
lemma ConstantFunctionMarketMaker.sellRateAt_last (M : ConstantFunctionMarketMaker)
    (G : ReserveGrid) :
    M.sellRateAt G ⟨2 * G.halfLen, Nat.lt_succ_self _⟩ = 0 := by
  rw [sellRateAt_apply]
  simp

/-- At successor index `j.succ`, `G.buyDeltaAt j.succ` evaluates to `G.stepDelta j`. -/
lemma ReserveGrid.buyDeltaAt_succ (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    G.buyDeltaAt j.succ = G.stepDelta j := by
  rw [buyDeltaAt_apply]
  split_ifs with h
  · have hij : (⟨j.succ.val - 1, by omega⟩ : Fin (2 * G.halfLen)) = j :=
      Fin.ext (Nat.succ_sub_one j.val)
    rw [hij]
  · exact False.elim (h (Nat.succ_pos j.val))

/-- At boundary index `0`, `G.buyDeltaAt 0` evaluates to `0`. -/
lemma ReserveGrid.buyDeltaAt_zero (G : ReserveGrid) :
    G.buyDeltaAt 0 = 0 := by
  rw [buyDeltaAt_apply]
  simp

/-- At embedded index `j.castSucc`, `G.sellDeltaAt j.castSucc` evaluates to `G.stepDelta j`. -/
lemma ReserveGrid.sellDeltaAt_castSucc (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    G.sellDeltaAt j.castSucc = G.stepDelta j := by
  rw [sellDeltaAt_apply]
  split_ifs with h
  · have hij : (⟨j.castSucc.val, h⟩ : Fin (2 * G.halfLen)) = j :=
      Fin.ext (Fin.val_castSucc j)
    rw [hij]
  · simp [Fin.val_castSucc] at h

/-- At upper boundary index `2 * G.halfLen`, `G.sellDeltaAt` evaluates to `0`. -/
lemma ReserveGrid.sellDeltaAt_last (G : ReserveGrid) :
    G.sellDeltaAt ⟨2 * G.halfLen, Nat.lt_succ_self _⟩ = 0 := by
  rw [sellDeltaAt_apply]
  simp

/-- Quote adjacency identity: the buy rate at `j.succ` equals the sell rate at `j.castSucc`. -/
theorem ConstantFunctionMarketMaker.buyRateAt_succ_eq_sellRateAt
    (M : ConstantFunctionMarketMaker) (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    M.buyRateAt G j.succ = M.sellRateAt G j.castSucc := by
  rw [buyRateAt_succ, sellRateAt_castSucc, buyRate_eq_sellRate]

/-- Step-size adjacency identity: `G.buyDeltaAt j.succ = G.sellDeltaAt j.castSucc`. -/
theorem ReserveGrid.buyDeltaAt_succ_eq_sellDeltaAt
    (G : ReserveGrid) (j : Fin (2 * G.halfLen)) :
    G.buyDeltaAt j.succ = G.sellDeltaAt j.castSucc := by
  rw [buyDeltaAt_succ, sellDeltaAt_castSucc]

/-- Numéraire expenditure identity across grid interval `j`:
`M.buyRate G j * G.stepDelta j = M.levelFun (G.grid j.castSucc) - M.levelFun (G.grid j.succ)`. -/
theorem ConstantFunctionMarketMaker.buyRate_mul_stepDelta
    (M : ConstantFunctionMarketMaker) (G : ReserveGrid) [IsReserveGrid G]
    (j : Fin (2 * G.halfLen)) :
    M.buyRate G j * G.stepDelta j =
      M.levelFun (G.grid j.castSucc) - M.levelFun (G.grid j.succ) := by
  rw [buyRate_apply, div_mul_cancel₀ _ (G.stepDelta_pos j).ne']

private lemma neg_slope_eq_sellRate (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (j : Fin (2 * G.halfLen)) :
    -slope M.levelFun (G.grid j.castSucc) (G.grid j.succ) = M.sellRate G j := by
  rw [slope_def_field, ConstantFunctionMarketMaker.sellRate_apply, ReserveGrid.stepDelta_apply]
  ring

private lemma neg_slope_eq_buyRate (M : ConstantFunctionMarketMaker) (G : ReserveGrid)
    (j : Fin (2 * G.halfLen)) :
    -slope M.levelFun (G.grid j.castSucc) (G.grid j.succ) = M.buyRate G j := by
  rw [neg_slope_eq_sellRate, ConstantFunctionMarketMaker.buyRate_eq_sellRate]

/-- Strict convexity bid--mid--ask ordering on a valid reserve grid: if `M.levelFun` is strictly
convex and differentiable on `(0, ∞)`, then across every grid interval `j`, the discrete sell rate
is strictly below the left-endpoint marginal rate and the right-endpoint marginal rate is strictly
below the discrete buy rate. -/
theorem ConstantFunctionMarketMaker.sellRate_lt_marginalRate_lt_buyRate
    (M : ConstantFunctionMarketMaker) (G : ReserveGrid) [IsReserveGrid G]
    (hconv : StrictConvexOn ℝ (Set.Ioi 0) M.levelFun)
    (hdiff : DifferentiableOn ℝ M.levelFun (Set.Ioi 0)) :
    (∀ j : Fin (2 * G.halfLen), 0 < j.val →
      M.sellRate G j < M.marginalRate (G.grid j.castSucc)) ∧
    (∀ j : Fin (2 * G.halfLen),
      M.marginalRate (G.grid j.succ) < M.buyRate G j) := by
  refine ⟨fun j _ ↦ ?_, fun j ↦ ?_⟩
  · have hy₀ : G.grid j.castSucc ∈ Set.Ioi 0 := G.pos j.castSucc
    have hy₁ : G.grid j.succ ∈ Set.Ioi 0 := G.pos j.succ
    have hlt : G.grid j.castSucc < G.grid j.succ :=
      IsReserveGrid.strictMono_grid j.castSucc_lt_succ
    have hd₀ : DifferentiableAt ℝ M.levelFun (G.grid j.castSucc) :=
      hdiff.differentiableAt (isOpen_Ioi.mem_nhds hy₀)
    have hslope := neg_lt_neg (hconv.deriv_lt_slope hy₀ hy₁ hlt hd₀)
    rwa [neg_slope_eq_sellRate, ← marginalRate_apply] at hslope
  · have hy₀ : G.grid j.castSucc ∈ Set.Ioi 0 := G.pos j.castSucc
    have hy₁ : G.grid j.succ ∈ Set.Ioi 0 := G.pos j.succ
    have hlt : G.grid j.castSucc < G.grid j.succ :=
      IsReserveGrid.strictMono_grid j.castSucc_lt_succ
    have hd₁ : DifferentiableAt ℝ M.levelFun (G.grid j.succ) :=
      hdiff.differentiableAt (isOpen_Ioi.mem_nhds hy₁)
    have hslope := neg_lt_neg (hconv.slope_lt_deriv hy₀ hy₁ hlt hd₁)
    rwa [neg_slope_eq_buyRate, ← marginalRate_apply] at hslope

/-- Strict bid--mid--ask spread ordering at every interior grid node `k` (`0 < k.val` and
`k.val < 2 * G.halfLen`): `M.sellRateAt G k < M.marginalRate (G.grid k) < M.buyRateAt G k`. -/
theorem ConstantFunctionMarketMaker.sellRateAt_lt_marginalRate_lt_buyRateAt
    (M : ConstantFunctionMarketMaker) (G : ReserveGrid) [IsReserveGrid G]
    (hconv : StrictConvexOn ℝ (Set.Ioi 0) M.levelFun)
    (hdiff : DifferentiableOn ℝ M.levelFun (Set.Ioi 0))
    {k : Fin (2 * G.halfLen + 1)} (hk₀ : 0 < k.val) (hk₁ : k.val < 2 * G.halfLen) :
    M.sellRateAt G k < M.marginalRate (G.grid k) ∧
      M.marginalRate (G.grid k) < M.buyRateAt G k := by
  refine ⟨?_, ?_⟩
  · let j : Fin (2 * G.halfLen) := ⟨k.val, hk₁⟩
    have hjk : j.castSucc = k := Fin.ext (Fin.val_castSucc j)
    have hsell := (M.sellRate_lt_marginalRate_lt_buyRate G hconv hdiff).1 j hk₀
    rwa [← M.sellRateAt_castSucc G j, hjk] at hsell
  · let j : Fin (2 * G.halfLen) := ⟨k.val - 1, by omega⟩
    have hjk : j.succ = k := Fin.ext (Nat.sub_add_cancel hk₀)
    have hbuy := (M.sellRate_lt_marginalRate_lt_buyRate G hconv hdiff).2 j
    rwa [← M.buyRateAt_succ G j, hjk] at hbuy

/-- Infinitesimal buy-slope limit: if `M.levelFun` has derivative `φ'` at `y₀`, then as `h → 0`
from above (`h ∈ Set.Ioi 0`), `(M.levelFun (y₀ - h) - M.levelFun y₀) / h → -φ'`. -/
theorem ConstantFunctionMarketMaker.tendsto_buySlope_zero
    (M : ConstantFunctionMarketMaker) {φ' y₀ : ℝ}
    (hderiv : HasDerivAt M.levelFun φ' y₀) :
    Tendsto (fun h : ℝ ↦ (M.levelFun (y₀ - h) - M.levelFun y₀) / h)
      (𝓝[>] 0) (𝓝 (-φ')) := by
  have h0 : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact neg_lt_zero.mpr hh
  have hlim := (hderiv.tendsto_slope_zero_left.comp hneg).neg
  refine hlim.congr fun h ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul]
  rw [inv_mul_eq_div, div_neg, neg_neg, ← sub_eq_add_neg, sub_eq_add_neg y₀ h]

/-- Infinitesimal sell-slope limit: if `M.levelFun` has derivative `φ'` at `y₀`, then as `h → 0`
from above (`h ∈ Set.Ioi 0`), `(M.levelFun y₀ - M.levelFun (y₀ + h)) / h → -φ'`. -/
theorem ConstantFunctionMarketMaker.tendsto_sellSlope_zero
    (M : ConstantFunctionMarketMaker) {φ' y₀ : ℝ}
    (hderiv : HasDerivAt M.levelFun φ' y₀) :
    Tendsto (fun h : ℝ ↦ (M.levelFun y₀ - M.levelFun (y₀ + h)) / h)
      (𝓝[>] 0) (𝓝 (-φ')) := by
  have hlim := hderiv.tendsto_slope_zero_right.neg
  refine hlim.congr fun h ↦ ?_
  simp only [smul_eq_mul]
  rw [inv_mul_eq_div, ← neg_div, neg_sub]

end ExchangeRates

/-! ### 4. Fee-Adjusted Quotes & Slippage Decomposition -/

section FeesAndSlippage

/-- Fee-adjusted buy execution rate `(1 + m) * Zminus` for gross buy rate `Zminus` and
proportional fee `m`. -/
def feeBuyRate (Zminus m : ℝ) : ℝ := (1 + m) * Zminus

/-- Unfolding formula for `ProbabilityTheory.feeBuyRate`. -/
lemma feeBuyRate_def (Zminus m : ℝ) : feeBuyRate Zminus m = (1 + m) * Zminus := rfl

/-- Evaluation formula for `ProbabilityTheory.feeBuyRate`. -/
@[simp, grind =]
lemma feeBuyRate_apply (Zminus m : ℝ) : feeBuyRate Zminus m = (1 + m) * Zminus := rfl

/-- Fee-adjusted sell execution rate `(1 - p) * Zplus` for gross sell rate `Zplus` and
proportional fee `p`. -/
def feeSellRate (Zplus p : ℝ) : ℝ := (1 - p) * Zplus

/-- Unfolding formula for `ProbabilityTheory.feeSellRate`. -/
lemma feeSellRate_def (Zplus p : ℝ) : feeSellRate Zplus p = (1 - p) * Zplus := rfl

/-- Evaluation formula for `ProbabilityTheory.feeSellRate`. -/
@[simp, grind =]
lemma feeSellRate_apply (Zplus p : ℝ) : feeSellRate Zplus p = (1 - p) * Zplus := rfl

/-- Additive decomposition of total buy slippage `(feeBuyRate Zminus m - Z) * Δ` into convexity
impact `(Zminus - Z) * Δ` plus proportional fee `m * Zminus * Δ`. -/
theorem buySlippage_eq_convexity_add_fee (Z Zminus m Δ : ℝ) :
    (feeBuyRate Zminus m - Z) * Δ = (Zminus - Z) * Δ + m * Zminus * Δ := by
  rw [feeBuyRate_apply]
  ring

/-- Additive decomposition of total sell slippage `(Z - feeSellRate Zplus p) * Δ` into convexity
impact `(Z - Zplus) * Δ` plus proportional fee `p * Zplus * Δ`. -/
theorem sellSlippage_eq_convexity_add_fee (Z Zplus p Δ : ℝ) :
    (Z - feeSellRate Zplus p) * Δ = (Z - Zplus) * Δ + p * Zplus * Δ := by
  rw [feeSellRate_apply]
  ring

end FeesAndSlippage

/-! ### 5. Constant-Product Market Maker (CPMM) & Constant-Price-Step Grid -/

section CPMM

/-- Constant-product market maker (`x * y = p ^ 2`) with level curve `y ↦ p ^ 2 / y`. -/
def cpmmMarketMaker (p : ℝ) : ConstantFunctionMarketMaker :=
  ⟨fun x y ↦ x * y, p ^ 2, fun y ↦ p ^ 2 / y⟩

/-- Unfolding formula for `ProbabilityTheory.cpmmMarketMaker`. -/
lemma cpmmMarketMaker_def (p : ℝ) :
    cpmmMarketMaker p = ⟨fun x y ↦ x * y, p ^ 2, fun y ↦ p ^ 2 / y⟩ :=
  rfl

/-- Trading function of `ProbabilityTheory.cpmmMarketMaker`. -/
@[simp, grind =]
lemma cpmmMarketMaker_tradingFun (p x y : ℝ) :
    (cpmmMarketMaker p).tradingFun x y = x * y :=
  rfl

/-- Invariant depth of `ProbabilityTheory.cpmmMarketMaker`. -/
@[simp, grind =]
lemma cpmmMarketMaker_depth (p : ℝ) :
    (cpmmMarketMaker p).depth = p ^ 2 :=
  rfl

/-- Level-curve function of `ProbabilityTheory.cpmmMarketMaker`. -/
@[simp, grind =]
lemma cpmmMarketMaker_levelFun (p y : ℝ) :
    (cpmmMarketMaker p).levelFun y = p ^ 2 / y :=
  rfl

/-- For every `p > 0`, `cpmmMarketMaker p` satisfies `IsCFMM`. -/
theorem isCFMM_cpmmMarketMaker {p : ℝ} (hp : 0 < p) : IsCFMM (cpmmMarketMaker p) where
  depth_pos := sq_pos_of_pos hp
  levelFun_pos := fun hy ↦ div_pos (sq_pos_of_pos hp) hy
  tradingFun_levelFun := fun hy ↦ div_mul_cancel₀ (p ^ 2) hy.ne'
  tradingFun_strictMono_left := fun hy _ _ _ _ hx ↦ mul_lt_mul_of_pos_right hx hy
  tradingFun_strictMono_right := fun hx _ _ _ _ hy ↦ mul_lt_mul_of_pos_left hy hx

/-- For every `p > 0`, the level curve `y ↦ p ^ 2 / y` of `cpmmMarketMaker p` is strictly convex
on `(0, ∞)`. -/
theorem strictConvexOn_cpmmMarketMaker {p : ℝ} (hp : 0 < p) :
    StrictConvexOn ℝ (Set.Ioi 0) (cpmmMarketMaker p).levelFun := by
  refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
  have hx0 : (0 : ℝ) < x := hx
  have hy0 : (0 : ℝ) < y := hy
  have hden : 0 < x * y * (a * x + (1 - a) * y) := by positivity
  have hxy_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hnum : 0 < p ^ 2 * a * (1 - a) * (x - y) ^ 2 := by positivity
  have hdiff : a * (cpmmMarketMaker p).levelFun x + (1 - a) * (cpmmMarketMaker p).levelFun y -
      (cpmmMarketMaker p).levelFun (a * x + (1 - a) * y) =
      (p ^ 2 * a * (1 - a) * (x - y) ^ 2) / (x * y * (a * x + (1 - a) * y)) := by
    simp only [cpmmMarketMaker_levelFun]
    field_simp
    ring
  simp only [smul_eq_mul]
  rw [← sub_pos, hdiff]
  exact div_pos hnum hden

/-- For every `p : ℝ`, the level curve of `cpmmMarketMaker p` is differentiable on `(0, ∞)`. -/
theorem differentiableOn_cpmmMarketMaker (p : ℝ) :
    DifferentiableOn ℝ (cpmmMarketMaker p).levelFun (Set.Ioi 0) := by
  intro y hy
  have hfun : (cpmmMarketMaker p).levelFun = fun t : ℝ ↦ p ^ 2 * t⁻¹ := by
    ext t
    rw [cpmmMarketMaker_levelFun, div_eq_mul_inv]
  rw [hfun]
  exact ((hasDerivAt_inv (ne_of_gt hy)).const_mul (p ^ 2)).differentiableAt.differentiableWithinAt

/-- At any nonzero risky reserve `y ≠ 0`, the marginal rate of `cpmmMarketMaker p` is
`p ^ 2 / y ^ 2`. -/
theorem marginalRate_cpmmMarketMaker {p y : ℝ} (hy : y ≠ 0) :
    (cpmmMarketMaker p).marginalRate y = p ^ 2 / y ^ 2 := by
  rw [ConstantFunctionMarketMaker.marginalRate_apply]
  have hfun : (cpmmMarketMaker p).levelFun = fun t : ℝ ↦ p ^ 2 * t⁻¹ := by
    ext t
    rw [cpmmMarketMaker_levelFun, div_eq_mul_inv]
  have hderiv : HasDerivAt (fun t : ℝ ↦ p ^ 2 * t⁻¹) (p ^ 2 * (-(y ^ 2)⁻¹)) y :=
    (hasDerivAt_inv hy).const_mul (p ^ 2)
  rw [hfun, hderiv.deriv]
  ring

/-- Constant-price-step reserve grid for `cpmmMarketMaker p` centered at price `z₀` with step
`δ` and half-length `N`, whose `j`-th risky reserve is `√(p ^ 2 / (z₀ - δ * (j - N)))`. -/
def cpmmPriceGrid (p z₀ δ : ℝ) (N : ℕ) : ReserveGrid :=
  ⟨N, fun j ↦ Real.sqrt (p ^ 2 / (z₀ - δ * ((j.val : ℝ) - N)))⟩

/-- Unfolding formula for `ProbabilityTheory.cpmmPriceGrid`. -/
lemma cpmmPriceGrid_def (p z₀ δ : ℝ) (N : ℕ) :
    cpmmPriceGrid p z₀ δ N =
      ⟨N, fun j ↦ Real.sqrt (p ^ 2 / (z₀ - δ * ((j.val : ℝ) - N)))⟩ :=
  rfl

/-- Half-length of `ProbabilityTheory.cpmmPriceGrid`. -/
@[simp, grind =]
lemma cpmmPriceGrid_halfLen (p z₀ δ : ℝ) (N : ℕ) :
    (cpmmPriceGrid p z₀ δ N).halfLen = N :=
  rfl

/-- Grid evaluation of `ProbabilityTheory.cpmmPriceGrid`. -/
@[simp, grind =]
lemma cpmmPriceGrid_grid (p z₀ δ : ℝ) (N : ℕ) (j : Fin (2 * N + 1)) :
    (cpmmPriceGrid p z₀ δ N).grid j = Real.sqrt (p ^ 2 / (z₀ - δ * ((j.val : ℝ) - N))) :=
  rfl

private lemma cpmmPriceGrid_denom_pos {z₀ δ : ℝ} {N : ℕ} (hδ : 0 < δ)
    (hz : 0 < z₀ - δ * N) (k : Fin (2 * N + 1)) :
    0 < z₀ - δ * ((k.val : ℝ) - N) := by
  have hk_le : (k.val : ℝ) ≤ 2 * N := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hsub_le : (k.val : ℝ) - N ≤ N := by linarith
  have hmul_le : δ * ((k.val : ℝ) - N) ≤ δ * N := mul_le_mul_of_nonneg_left hsub_le hδ.le
  linarith

/-- Whenever `0 < p`, `0 < δ`, and `0 < z₀ - δ * N`, `cpmmPriceGrid p z₀ δ N` is a valid
reserve grid (`IsReserveGrid`). -/
theorem isReserveGrid_cpmmPriceGrid {p z₀ δ : ℝ} {N : ℕ}
    (hp : 0 < p) (hδ : 0 < δ) (hz : 0 < z₀ - δ * N) :
    IsReserveGrid (cpmmPriceGrid p z₀ δ N) where
  zero_lt_base := by
    dsimp only [cpmmPriceGrid]
    exact Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos hp) (cpmmPriceGrid_denom_pos hδ hz 0))
  strictMono_grid := by
    intro i j hij
    dsimp only [cpmmPriceGrid] at i j ⊢
    have hij_real : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    have hZ_lt : z₀ - δ * ((j.val : ℝ) - N) < z₀ - δ * ((i.val : ℝ) - N) := by
      nlinarith
    have hZj_pos : 0 < z₀ - δ * ((j.val : ℝ) - N) := cpmmPriceGrid_denom_pos hδ hz j
    have hdiv_lt : p ^ 2 / (z₀ - δ * ((i.val : ℝ) - N)) <
        p ^ 2 / (z₀ - δ * ((j.val : ℝ) - N)) :=
      div_lt_div_of_pos_left (sq_pos_of_pos hp) hZj_pos hZ_lt
    exact Real.sqrt_lt_sqrt (div_pos (sq_pos_of_pos hp)
      (cpmmPriceGrid_denom_pos hδ hz i)).le hdiv_lt

/-- At grid node `k`, the marginal exchange rate of `cpmmMarketMaker p` on
`cpmmPriceGrid p z₀ δ N` equals `z₀ - δ * ((k.val : ℝ) - N)`. -/
theorem marginalRate_cpmmPriceGrid {p z₀ δ : ℝ} {N : ℕ}
    (hp : 0 < p) (hδ : 0 < δ) (hz : 0 < z₀ - δ * N) (k : Fin (2 * N + 1)) :
    (cpmmMarketMaker p).marginalRate ((cpmmPriceGrid p z₀ δ N).grid k) =
      z₀ - δ * ((k.val : ℝ) - N) := by
  have hZ : 0 < z₀ - δ * ((k.val : ℝ) - N) := cpmmPriceGrid_denom_pos hδ hz k
  have hq : 0 < p ^ 2 / (z₀ - δ * ((k.val : ℝ) - N)) := div_pos (sq_pos_of_pos hp) hZ
  have hy_ne : (cpmmPriceGrid p z₀ δ N).grid k ≠ 0 := by
    rw [cpmmPriceGrid_grid]
    exact (Real.sqrt_pos.mpr hq).ne'
  rw [marginalRate_cpmmMarketMaker hy_ne, cpmmPriceGrid_grid, Real.sq_sqrt hq.le,
    div_div_cancel₀ (sq_pos_of_pos hp).ne']

/-- Across grid interval `j`, the discrete buy rate of `cpmmMarketMaker p` on
`cpmmPriceGrid p z₀ δ N` equals the geometric mean `√(Z_j * Z_{j+1})` of the endpoint marginal
prices `Z_j = z₀ - δ * (j - N)` and `Z_{j+1} = z₀ - δ * (j + 1 - N)`. -/
theorem buyRate_cpmmPriceGrid {p z₀ δ : ℝ} {N : ℕ}
    (hp : 0 < p) (hδ : 0 < δ) (hz : 0 < z₀ - δ * N) (j : Fin (2 * N)) :
    (cpmmMarketMaker p).buyRate (cpmmPriceGrid p z₀ δ N) j =
      Real.sqrt ((z₀ - δ * ((j.val : ℝ) - N)) * (z₀ - δ * ((j.val : ℝ) + 1 - N))) := by
  set Z₀ : ℝ := z₀ - δ * ((j.val : ℝ) - N)
  set Z₁ : ℝ := z₀ - δ * ((j.val : ℝ) + 1 - N)
  have hZ₁_pos : 0 < Z₁ := by
    have h := cpmmPriceGrid_denom_pos hδ hz ⟨j.val + 1, by omega⟩
    simpa [Z₁, Nat.cast_add, Nat.cast_one] using h
  have hZ₁_lt_Z₀ : Z₁ < Z₀ := by
    dsimp only [Z₀, Z₁]
    linarith
  have hZ₀_pos : 0 < Z₀ := lt_trans hZ₁_pos hZ₁_lt_Z₀
  set s₀ : ℝ := Real.sqrt Z₀
  set s₁ : ℝ := Real.sqrt Z₁
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hZ₁_pos
  have hs₁_lt_s₀ : s₁ < s₀ := Real.sqrt_lt_sqrt hZ₁_pos.le hZ₁_lt_Z₀
  have hs₀_pos : 0 < s₀ := lt_trans hs₁_pos hs₁_lt_s₀
  have hdiff_ne : s₀ - s₁ ≠ 0 := sub_ne_zero.mpr hs₁_lt_s₀.ne'
  dsimp only [cpmmPriceGrid]
  rw [ConstantFunctionMarketMaker.buyRate_apply, ReserveGrid.stepDelta_apply,
    cpmmMarketMaker_levelFun, cpmmMarketMaker_levelFun]
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have hr₀ : Real.sqrt (p ^ 2 / Z₀) = p / s₀ := by
    rw [Real.sqrt_div (sq_nonneg p), Real.sqrt_sq hp.le]
  have hr₁ : Real.sqrt (p ^ 2 / Z₁) = p / s₁ := by
    rw [Real.sqrt_div (sq_nonneg p), Real.sqrt_sq hp.le]
  change (p ^ 2 / Real.sqrt (p ^ 2 / Z₀) - p ^ 2 / Real.sqrt (p ^ 2 / Z₁)) /
      (Real.sqrt (p ^ 2 / Z₁) - Real.sqrt (p ^ 2 / Z₀)) = Real.sqrt (Z₀ * Z₁)
  rw [hr₀, hr₁]
  have hval : (p ^ 2 / (p / s₀) - p ^ 2 / (p / s₁)) / (p / s₁ - p / s₀) = s₀ * s₁ := by
    have hp_ne : p ≠ 0 := hp.ne'
    have hs₀_ne : s₀ ≠ 0 := hs₀_pos.ne'
    have hs₁_ne : s₁ ≠ 0 := hs₁_pos.ne'
    field_simp
  rw [hval, ← Real.sqrt_mul hZ₀_pos.le Z₁]

/-- Across grid interval `j`, the discrete sell rate of `cpmmMarketMaker p` on
`cpmmPriceGrid p z₀ δ N` equals the geometric mean `√(Z_j * Z_{j+1})`. -/
theorem sellRate_cpmmPriceGrid {p z₀ δ : ℝ} {N : ℕ}
    (hp : 0 < p) (hδ : 0 < δ) (hz : 0 < z₀ - δ * N) (j : Fin (2 * N)) :
    (cpmmMarketMaker p).sellRate (cpmmPriceGrid p z₀ δ N) j =
      Real.sqrt ((z₀ - δ * ((j.val : ℝ) - N)) * (z₀ - δ * ((j.val : ℝ) + 1 - N))) := by
  dsimp only [cpmmPriceGrid]
  have hbuy := buyRate_cpmmPriceGrid hp hδ hz j
  dsimp only [cpmmPriceGrid] at hbuy
  simpa [ConstantFunctionMarketMaker.sellRate_apply, ConstantFunctionMarketMaker.buyRate_apply]
    using hbuy

end CPMM

/-! ### 6. Location-Scale Order-Statistics Dispersion & Variance Counterexample -/

section LocationScaleOrderStats

private lemma min_locationScale_eq (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (a b : ℝ) :
    min (μ + σ * a) (μ + σ * b) = μ + (σ / 2) * (a + b - |a - b|) := by
  rcases le_total a b with hab | hab
  · have hle : μ + σ * a ≤ μ + σ * b :=
      add_le_add_right (mul_le_mul_of_nonneg_left hab hσ) μ
    rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · have hle : μ + σ * b ≤ μ + σ * a :=
      add_le_add_right (mul_le_mul_of_nonneg_left hab hσ) μ
    rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hab)]
    ring

private lemma max_locationScale_eq (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (a b : ℝ) :
    max (μ + σ * a) (μ + σ * b) = μ + (σ / 2) * (a + b + |a - b|) := by
  rcases le_total a b with hab | hab
  · have hle : μ + σ * a ≤ μ + σ * b :=
      add_le_add_right (mul_le_mul_of_nonneg_left hab hσ) μ
    rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · have hle : μ + σ * b ≤ μ + σ * a :=
      add_le_add_right (mul_le_mul_of_nonneg_left hab hσ) μ
    rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hab)]
    ring

/-- Expectation of the pairwise minimum under a common location-scale transformation
`(U₁, U₂) ↦ (μ + σ * U₁, μ + σ * U₂)` with `0 ≤ σ`:
`𝔼[min(μ + σ U₁, μ + σ U₂)] = μ + (σ / 2) * (𝔼[U₁] + 𝔼[U₂] - 𝔼[|U₁ - U₂|])`. -/
theorem integral_min_locationScale
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {U₁ U₂ : Ω → ℝ} (hU₁ : Integrable U₁ P) (hU₂ : Integrable U₂ P)
    (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ ω, min (μ + σ * U₁ ω) (μ + σ * U₂ ω) ∂P =
      μ + (σ / 2) * (∫ ω, U₁ ω ∂P + ∫ ω, U₂ ω ∂P - ∫ ω, |U₁ ω - U₂ ω| ∂P) := by
  have hpt : (fun ω ↦ min (μ + σ * U₁ ω) (μ + σ * U₂ ω)) =
      fun ω ↦ μ + (σ / 2) * (U₁ ω + U₂ ω - |U₁ ω - U₂ ω|) := by
    ext ω
    exact min_locationScale_eq μ hσ (U₁ ω) (U₂ ω)
  rw [hpt]
  have hint_add : Integrable (fun ω ↦ U₁ ω + U₂ ω) P := hU₁.add hU₂
  have hint_abs : Integrable (fun ω ↦ |U₁ ω - U₂ ω|) P := (hU₁.sub hU₂).abs
  have hint_diff : Integrable (fun ω ↦ U₁ ω + U₂ ω - |U₁ ω - U₂ ω|) P :=
    hint_add.sub hint_abs
  rw [integral_add (integrable_const μ) (hint_diff.const_mul (σ / 2)),
    integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_const_mul, integral_sub hint_add hint_abs, integral_add hU₁ hU₂]

/-- Expectation of the pairwise maximum under a common location-scale transformation
`(U₁, U₂) ↦ (μ + σ * U₁, μ + σ * U₂)` with `0 ≤ σ`:
`𝔼[max(μ + σ U₁, μ + σ U₂)] = μ + (σ / 2) * (𝔼[U₁] + 𝔼[U₂] + 𝔼[|U₁ - U₂|])`. -/
theorem integral_max_locationScale
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {U₁ U₂ : Ω → ℝ} (hU₁ : Integrable U₁ P) (hU₂ : Integrable U₂ P)
    (μ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ ω, max (μ + σ * U₁ ω) (μ + σ * U₂ ω) ∂P =
      μ + (σ / 2) * (∫ ω, U₁ ω ∂P + ∫ ω, U₂ ω ∂P + ∫ ω, |U₁ ω - U₂ ω| ∂P) := by
  have hpt : (fun ω ↦ max (μ + σ * U₁ ω) (μ + σ * U₂ ω)) =
      fun ω ↦ μ + (σ / 2) * (U₁ ω + U₂ ω + |U₁ ω - U₂ ω|) := by
    ext ω
    exact max_locationScale_eq μ hσ (U₁ ω) (U₂ ω)
  rw [hpt]
  have hint_add : Integrable (fun ω ↦ U₁ ω + U₂ ω) P := hU₁.add hU₂
  have hint_abs : Integrable (fun ω ↦ |U₁ ω - U₂ ω|) P := (hU₁.sub hU₂).abs
  have hint_sum : Integrable (fun ω ↦ U₁ ω + U₂ ω + |U₁ ω - U₂ ω|) P :=
    hint_add.add hint_abs
  rw [integral_add (integrable_const μ) (hint_sum.const_mul (σ / 2)),
    integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_const_mul, integral_add hint_add hint_abs, integral_add hU₁ hU₂]

/-- When `U₁, U₂` are integrable with `𝔼[U₁] = 0`, `𝔼[U₂] = 0`, and `0 < 𝔼[|U₁ - U₂|]`, the
expected minimum `σ ↦ 𝔼[min(μ + σ U₁, μ + σ U₂)]` is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_integral_min_locationScale
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {U₁ U₂ : Ω → ℝ} (hU₁ : Integrable U₁ P) (hU₂ : Integrable U₂ P)
    (hmean₁ : ∫ ω, U₁ ω ∂P = 0) (hmean₂ : ∫ ω, U₂ ω ∂P = 0)
    (hdisp : 0 < ∫ ω, |U₁ ω - U₂ ω| ∂P) (μ : ℝ) :
    StrictAntiOn (fun σ : ℝ ↦ ∫ ω, min (μ + σ * U₁ ω) (μ + σ * U₂ ω) ∂P) (Set.Ici 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  dsimp only
  rw [integral_min_locationScale P hU₁ hU₂ μ hσ₁,
    integral_min_locationScale P hU₁ hU₂ μ hσ₂, hmean₁, hmean₂]
  have hmul : (σ₁ / 2) * ∫ ω, |U₁ ω - U₂ ω| ∂P < (σ₂ / 2) * ∫ ω, |U₁ ω - U₂ ω| ∂P :=
    mul_lt_mul_of_pos_right (by linarith) hdisp
  linarith

/-- When `U₁, U₂` are integrable with `𝔼[U₁] = 0`, `𝔼[U₂] = 0`, and `0 < 𝔼[|U₁ - U₂|]`, the
expected maximum `σ ↦ 𝔼[max(μ + σ U₁, μ + σ U₂)]` is strictly monotone on `[0, ∞)`. -/
theorem strictMonoOn_integral_max_locationScale
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {U₁ U₂ : Ω → ℝ} (hU₁ : Integrable U₁ P) (hU₂ : Integrable U₂ P)
    (hmean₁ : ∫ ω, U₁ ω ∂P = 0) (hmean₂ : ∫ ω, U₂ ω ∂P = 0)
    (hdisp : 0 < ∫ ω, |U₁ ω - U₂ ω| ∂P) (μ : ℝ) :
    StrictMonoOn (fun σ : ℝ ↦ ∫ ω, max (μ + σ * U₁ ω) (μ + σ * U₂ ω) ∂P) (Set.Ici 0) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  dsimp only
  rw [integral_max_locationScale P hU₁ hU₂ μ hσ₁,
    integral_max_locationScale P hU₁ hU₂ μ hσ₂, hmean₁, hmean₂]
  have hmul : (σ₁ / 2) * ∫ ω, |U₁ ω - U₂ ω| ∂P < (σ₂ / 2) * ∫ ω, |U₁ ω - U₂ ω| ∂P :=
    mul_lt_mul_of_pos_right (by linarith) hdisp
  linarith

/-- Two-point probability mass function on `Bool` assigning mass `q` to `true` and `1 - q` to
`false`, for `0 ≤ q ≤ 1`. -/
def twoPointPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one])

/-- Unfolding formula for `ProbabilityTheory.twoPointPMF`. -/
lemma twoPointPMF_def (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    twoPointPMF q hq0 hq1 =
      PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q))
        (by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one]) :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.twoPointPMF`. -/
@[simp, grind =]
lemma twoPointPMF_apply (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    twoPointPMF q hq0 hq1 b = if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q) := by
  rw [twoPointPMF_def, PMF.ofFintype_apply]

private lemma sum_bool_pmf (p : PMF Bool) : ∑ b : Bool, p b = 1 :=
  (tsum_fintype (fun b : Bool ↦ p b)).symm.trans p.tsum_coe

/-- Independent product probability mass function `p ⊗ p` on `Bool × Bool`. -/
def prodBoolPMF (p : PMF Bool) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun ω : Bool × Bool ↦ p ω.1 * p ω.2) (by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_bool_pmf p, mul_one, sum_bool_pmf p])

/-- Unfolding formula for `ProbabilityTheory.prodBoolPMF`. -/
lemma prodBoolPMF_def (p : PMF Bool) :
    prodBoolPMF p =
      PMF.ofFintype (fun ω : Bool × Bool ↦ p ω.1 * p ω.2) (by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, sum_bool_pmf p, mul_one, sum_bool_pmf p]) :=
  rfl

/-- Evaluation formula for `ProbabilityTheory.prodBoolPMF`. -/
@[simp, grind =]
lemma prodBoolPMF_apply (p : PMF Bool) (ω : Bool × Bool) :
    prodBoolPMF p ω = p ω.1 * p ω.2 := by
  rw [prodBoolPMF_def, PMF.ofFintype_apply]

private lemma prodBoolPMF_toMeasure (p : PMF Bool) :
    (prodBoolPMF p).toMeasure = p.toMeasure.prod p.toMeasure := by
  refine Measure.ext_of_singleton fun ω ↦ ?_
  rcases ω with ⟨b₁, b₂⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), prodBoolPMF_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b₁),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b₂)]

private lemma identDistrib_prod_fst_snd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f) :
    IdentDistrib (fun ω : Ω × Ω ↦ f ω.1) (fun ω : Ω × Ω ↦ f ω.2) (μ.prod μ) (μ.prod μ) where
  aemeasurable_fst := (hf.comp measurable_fst).aemeasurable
  aemeasurable_snd := (hf.comp measurable_snd).aemeasurable
  map_eq := by
    have h₁ : (μ.prod μ).map (fun ω : Ω × Ω ↦ f ω.1) = μ.map f := by
      rw [← Function.comp_def, ← Measure.map_map hf measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul]
    have h₂ : (μ.prod μ).map (fun ω : Ω × Ω ↦ f ω.2) = μ.map f := by
      rw [← Function.comp_def, ← Measure.map_map hf measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul]
    rw [h₁, h₂]

/-- Explicit `Bool × Bool` product-PMF witness showing that across general i.i.d.
square-integrable random variables with equal mean `0`, `Var(X₂) > Var(X₁)` can coincide with
`𝔼[min(X₂, Y₂)] > 𝔼[min(X₁, Y₁)]`:
- `(X₁, Y₁)` i.i.d. taking values `-2` and `2` with probabilities `1 / 2` and `1 / 2` has
  `𝔼[X₁] = 0`, `Var(X₁) = 4`, and `𝔼[min(X₁, Y₁)] = -1`;
- `(X₂, Y₂)` i.i.d. taking values `-9` and `1` with probabilities `1 / 10` and `9 / 10` has
  `𝔼[X₂] = 0`, `Var(X₂) = 9`, and `𝔼[min(X₂, Y₂)] = -9 / 10`. -/
theorem exists_iid_twoPoint_variance_lt_and_integral_min_lt :
    ∃ (P₁ P₂ : Measure (Bool × Bool)) (X₁ Y₁ X₂ Y₂ : Bool × Bool → ℝ),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      IndepFun X₁ Y₁ P₁ ∧ IdentDistrib X₁ Y₁ P₁ P₁ ∧
      MemLp X₁ 2 P₁ ∧ MemLp Y₁ 2 P₁ ∧
      IndepFun X₂ Y₂ P₂ ∧ IdentDistrib X₂ Y₂ P₂ P₂ ∧
      MemLp X₂ 2 P₂ ∧ MemLp Y₂ 2 P₂ ∧
      ∫ ω, X₁ ω ∂P₁ = 0 ∧ ∫ ω, Y₁ ω ∂P₁ = 0 ∧
      ∫ ω, X₂ ω ∂P₂ = 0 ∧ ∫ ω, Y₂ ω ∂P₂ = 0 ∧
      Var[X₁; P₁] < Var[X₂; P₂] ∧
      ∫ ω, min (X₁ ω) (Y₁ ω) ∂P₁ < ∫ ω, min (X₂ ω) (Y₂ ω) ∂P₂ := by
  let p₁ : PMF Bool := twoPointPMF (1 / 2 : ℝ) (by norm_num) (by norm_num)
  let p₂ : PMF Bool := twoPointPMF (1 / 10 : ℝ) (by norm_num) (by norm_num)
  let P₁ : Measure (Bool × Bool) := (prodBoolPMF p₁).toMeasure
  let P₂ : Measure (Bool × Bool) := (prodBoolPMF p₂).toMeasure
  let f₁ : Bool → ℝ := fun b ↦ if b then -2 else 2
  let f₂ : Bool → ℝ := fun b ↦ if b then -9 else 1
  let X₁ : Bool × Bool → ℝ := fun ω ↦ f₁ ω.1
  let Y₁ : Bool × Bool → ℝ := fun ω ↦ f₁ ω.2
  let X₂ : Bool × Bool → ℝ := fun ω ↦ f₂ ω.1
  let Y₂ : Bool × Bool → ℝ := fun ω ↦ f₂ ω.2
  have hP₁_prob : IsProbabilityMeasure P₁ := PMF.toMeasure.isProbabilityMeasure _
  have hP₂_prob : IsProbabilityMeasure P₂ := PMF.toMeasure.isProbabilityMeasure _
  have hp₁_prob : IsProbabilityMeasure p₁.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  have hp₂_prob : IsProbabilityMeasure p₂.toMeasure := PMF.toMeasure.isProbabilityMeasure _
  have hP₁_prod : P₁ = p₁.toMeasure.prod p₁.toMeasure := prodBoolPMF_toMeasure p₁
  have hP₂_prod : P₂ = p₂.toMeasure.prod p₂.toMeasure := prodBoolPMF_toMeasure p₂
  have hindep₁ : IndepFun X₁ Y₁ P₁ := by
    rw [hP₁_prod]
    exact indepFun_prod Measurable.of_discrete Measurable.of_discrete
  have hindep₂ : IndepFun X₂ Y₂ P₂ := by
    rw [hP₂_prod]
    exact indepFun_prod Measurable.of_discrete Measurable.of_discrete
  have hident₁ : IdentDistrib X₁ Y₁ P₁ P₁ := by
    rw [hP₁_prod]
    exact identDistrib_prod_fst_snd p₁.toMeasure f₁ Measurable.of_discrete
  have hident₂ : IdentDistrib X₂ Y₂ P₂ P₂ := by
    rw [hP₂_prod]
    exact identDistrib_prod_fst_snd p₂.toMeasure f₂ Measurable.of_discrete
  have hmemX₁ : MemLp X₁ 2 P₁ :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      (Integrable.of_finite)
  have hmemY₁ : MemLp Y₁ 2 P₁ :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      (Integrable.of_finite)
  have hmemX₂ : MemLp X₂ 2 P₂ :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      (Integrable.of_finite)
  have hmemY₂ : MemLp Y₂ 2 P₂ :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      (Integrable.of_finite)
  have hmeanX₁ : ∫ ω, X₁ ω ∂P₁ = 0 := by
    rw [PMF.integral_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, prodBoolPMF_apply, twoPointPMF_apply, p₁, X₁, f₁,
      smul_eq_mul, ENNReal.toReal_mul]
    norm_num
  have hmeanY₁ : ∫ ω, Y₁ ω ∂P₁ = 0 := by
    rw [PMF.integral_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, prodBoolPMF_apply, twoPointPMF_apply, p₁, Y₁, f₁,
      smul_eq_mul, ENNReal.toReal_mul]
    norm_num
  have hmeanX₂ : ∫ ω, X₂ ω ∂P₂ = 0 := by
    rw [PMF.integral_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, prodBoolPMF_apply, twoPointPMF_apply, p₂, X₂, f₂,
      smul_eq_mul, ENNReal.toReal_mul]
    norm_num
  have hmeanY₂ : ∫ ω, Y₂ ω ∂P₂ = 0 := by
    rw [PMF.integral_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, prodBoolPMF_apply, twoPointPMF_apply, p₂, Y₂, f₂,
      smul_eq_mul, ENNReal.toReal_mul]
    norm_num
  have hvar₁ : Var[X₁; P₁] = 4 := by
    rw [variance_eq_integral AEMeasurable.of_discrete, hmeanX₁, PMF.integral_eq_sum,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, prodBoolPMF_apply, twoPointPMF_apply, p₁, X₁, f₁,
      smul_eq_mul, ENNReal.toReal_mul]
    norm_num
  have hvar₂ : Var[X₂; P₂] = 9 := by
    rw [variance_eq_integral AEMeasurable.of_discrete, hmeanX₂, PMF.integral_eq_sum,
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, prodBoolPMF_apply, twoPointPMF_apply, p₂, X₂, f₂,
      smul_eq_mul, ENNReal.toReal_mul]
    norm_num
  have hmin₁ : ∫ ω, min (X₁ ω) (Y₁ ω) ∂P₁ = -1 := by
    rw [PMF.integral_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, prodBoolPMF_apply, twoPointPMF_apply, p₁, X₁, Y₁, f₁,
      smul_eq_mul, ENNReal.toReal_mul]
    norm_num
  have hmin₂ : ∫ ω, min (X₂ ω) (Y₂ ω) ∂P₂ = -9 / 10 := by
    rw [PMF.integral_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, prodBoolPMF_apply, twoPointPMF_apply, p₂, X₂, Y₂, f₂,
      smul_eq_mul, ENNReal.toReal_mul]
    norm_num
  refine ⟨P₁, P₂, X₁, Y₁, X₂, Y₂, hP₁_prob, hP₂_prob, hindep₁, hident₁, hmemX₁, hmemY₁,
    hindep₂, hident₂, hmemX₂, hmemY₂, hmeanX₁, hmeanY₁, hmeanX₂, hmeanY₂, ?_, ?_⟩
  · rw [hvar₁, hvar₂]
    norm_num
  · rw [hmin₁, hmin₂]
    norm_num

end LocationScaleOrderStats

end ProbabilityTheory
