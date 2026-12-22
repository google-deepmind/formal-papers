/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Primal-Dual Exponential Pricing and Differential Allocation-Payment

Reusable optimization infrastructure for online primal-dual posted-price algorithms with
exponential price schedules, one-dimensional box indicators, nonnegative Fenchel conjugates,
infinitesimal differential allocation-payment inequalities (single-constraint and coupled), and
discrete exponential step factors:

1. **Box indicators and nonnegative Fenchel conjugates**: `Optimization.boxIndicator` and
   `Optimization.nonnegBoxIndicator` on `ℝ → EReal`, `Optimization.nonnegFenchelConjugate`
   restricting the dual supremum to `y ≥ 0`, and explicit evaluations against
   `TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)`
   (`Optimization.fenchelConjugate_boxIndicator_of_nonneg`,
   `Optimization.fenchelConjugate_boxIndicator_of_nonpos`,
   `Optimization.fenchelConjugate_nonnegBoxIndicator`,
   `Optimization.nonnegFenchelConjugate_boxIndicator`).
2. **Exponential posted-price function**: `Optimization.expPostedPrice`, boundary values at `0`
   and `cap`, positivity, monotonicity, strict monotonicity, antitonicity under negation, and exact
   derivative formula (`Optimization.hasDerivAt_expPostedPrice`,
   `Optimization.deriv_expPostedPrice`).
3. **Infinitesimal differential allocation-payment relationships**:
   `Optimization.HasDiffAllocPayment` and `Optimization.HasCoupledDiffAllocPayment`, exact
   competitive-ratio threshold characterization `α ≥ log (6 * U / L)` in the single-variable
   positive-increment case (`Optimization.hasDiffAllocPayment_expPostedPrice_iff`), and coupled
   two-market equality at `α = log (6 * U₁ / L₁)` together with sign-split threshold
   characterizations (`Optimization.coupledExpPostedPrice_diff_identities`,
   `Optimization.hasCoupledDiffAllocPayment_expPostedPrice_eq`,
   `Optimization.hasCoupledDiffAllocPayment_expPostedPrice_of_pos_iff`,
   `Optimization.hasCoupledDiffAllocPayment_expPostedPrice_of_neg_iff`).
4. **Discrete exponential step factor**: `Optimization.expStepFactor`, convexity-based discrete
   upper bound (`Optimization.expPostedPrice_discrete_diff_le`), strict gap above `Real.log`
   (`Optimization.log_lt_expStepFactor`, `Optimization.expPostedPrice_discrete_diff_gt_log`),
   right-hand limit to `Real.log` as step size `δ → 0⁺` (`Optimization.tendsto_expStepFactor_log`),
   and decrement lower bound from `1 + x ≤ exp x`
   (`Optimization.expPostedPrice_neg_discrete_diff_ge`).
5. **Positive and sharpness witnesses**: concrete verified examples under standard Lean axioms
   demonstrating feasibility, strict discrete loss above `Real.log`, and tightness of the coupled
   ratio threshold.

## Main declarations

- **Indicators & conjugates**: `Optimization.boxIndicator`, `Optimization.nonnegBoxIndicator`,
  `Optimization.nonnegFenchelConjugate`, `Optimization.fenchelConjugate_boxIndicator_of_nonneg`,
  `Optimization.fenchelConjugate_boxIndicator_of_nonpos`,
  `Optimization.fenchelConjugate_nonnegBoxIndicator`,
  `Optimization.nonnegFenchelConjugate_boxIndicator`.
- **Exponential posted price**: `Optimization.expPostedPrice`, `Optimization.expPostedPrice_zero`,
  `Optimization.expPostedPrice_cap`, `Optimization.expPostedPrice_pos`,
  `Optimization.expPostedPrice_mono`, `Optimization.expPostedPrice_strictMono`,
  `Optimization.expPostedPrice_antitone_neg`, `Optimization.hasDerivAt_expPostedPrice`,
  `Optimization.deriv_expPostedPrice`.
- **Differential allocation-payment**: `Optimization.HasDiffAllocPayment`,
  `Optimization.HasCoupledDiffAllocPayment`, `Optimization.hasDiffAllocPayment_expPostedPrice_iff`,
  `Optimization.coupledExpPostedPrice_diff_identities`,
  `Optimization.hasCoupledDiffAllocPayment_expPostedPrice_eq`,
  `Optimization.hasCoupledDiffAllocPayment_expPostedPrice_of_pos_iff`,
  `Optimization.hasCoupledDiffAllocPayment_expPostedPrice_of_neg_iff`.
- **Discrete step factor**: `Optimization.expStepFactor`,
  `Optimization.expPostedPrice_discrete_diff_le`, `Optimization.log_lt_expStepFactor`,
  `Optimization.expPostedPrice_discrete_diff_gt_log`, `Optimization.tendsto_expStepFactor_log`,
  `Optimization.expPostedPrice_neg_discrete_diff_ge`.
- **Witnesses**: `Optimization.hasDiffAllocPayment_expPostedPrice_witness`,
  `Optimization.hasCoupledDiffAllocPayment_expPostedPrice_witness`,
  `Optimization.not_hasCoupledDiffAllocPayment_of_neg_gt_log`,
  `Optimization.not_hasCoupledDiffAllocPayment_neg_witness`,
  `Optimization.expPostedPrice_strict_discrete_gap_witness`,
  `Optimization.nonnegFenchelConjugate_boxIndicator_neg_price_witness`.

## References

* Nathaniel Tucker, Mahnoosh Alizadeh, *An Online Scheduling Algorithm for a Community Energy
  Storage System*, arXiv:2110.02396 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set

namespace Optimization

/-! ### Box indicators and nonnegative Fenchel conjugates -/

section BoxConjugate

/-- Extended-real indicator function of the closed interval `Set.Icc a b`, taking `0` inside
`[a, b]` and `⊤` outside. -/
def boxIndicator (a b y : ℝ) : EReal :=
  @ite EReal (y ∈ Set.Icc a b) (Classical.propDecidable _) 0 ⊤

/-- Definitional unfolding of `Optimization.boxIndicator`. -/
theorem boxIndicator_def (a b y : ℝ) :
    boxIndicator a b y = @ite EReal (y ∈ Set.Icc a b) (Classical.propDecidable _) 0 ⊤ :=
  rfl

@[simp]
theorem boxIndicator_of_mem {a b y : ℝ} (hy : y ∈ Set.Icc a b) :
    boxIndicator a b y = 0 := by
  rw [boxIndicator_def]
  exact ite_eq_left hy

@[simp]
theorem boxIndicator_of_notMem {a b y : ℝ} (hy : y ∉ Set.Icc a b) :
    boxIndicator a b y = ⊤ := by
  rw [boxIndicator_def]
  exact ite_eq_right hy

@[simp]
theorem boxIndicator_ne_bot (a b y : ℝ) : boxIndicator a b y ≠ ⊥ := by
  by_cases hy : y ∈ Set.Icc a b <;> simp [hy]

/-- Extended-real indicator function of the nonnegative box `[0, C]`. -/
def nonnegBoxIndicator (C y : ℝ) : EReal :=
  boxIndicator 0 C y

/-- Definitional unfolding of `Optimization.nonnegBoxIndicator` to `Optimization.boxIndicator`. -/
theorem nonnegBoxIndicator_def (C y : ℝ) :
    nonnegBoxIndicator C y = boxIndicator 0 C y :=
  rfl

/-- Explicit conditional formula for `Optimization.nonnegBoxIndicator`. -/
theorem nonnegBoxIndicator_eq (C y : ℝ) :
    nonnegBoxIndicator C y = @ite EReal (y ∈ Set.Icc 0 C) (Classical.propDecidable _) 0 ⊤ :=
  rfl

@[simp]
theorem nonnegBoxIndicator_of_mem {C y : ℝ} (hy : y ∈ Set.Icc 0 C) :
    nonnegBoxIndicator C y = 0 :=
  boxIndicator_of_mem hy

@[simp]
theorem nonnegBoxIndicator_of_notMem {C y : ℝ} (hy : y ∉ Set.Icc 0 C) :
    nonnegBoxIndicator C y = ⊤ :=
  boxIndicator_of_notMem hy

@[simp]
theorem nonnegBoxIndicator_ne_bot (C y : ℝ) : nonnegBoxIndicator C y ≠ ⊥ :=
  boxIndicator_ne_bot 0 C y

/-- One-dimensional Fenchel conjugate of `f : ℝ → EReal` restricted to nonnegative primal values
`y ≥ 0`. -/
def nonnegFenchelConjugate (f : ℝ → EReal) (p : ℝ) : EReal :=
  ⨆ y : {y : ℝ // 0 ≤ y}, ((y.val * p : ℝ) : EReal) - f y.val

/-- Definitional unfolding of `Optimization.nonnegFenchelConjugate`. -/
theorem nonnegFenchelConjugate_def (f : ℝ → EReal) (p : ℝ) :
    nonnegFenchelConjugate f p = ⨆ y : {y : ℝ // 0 ≤ y}, ((y.val * p : ℝ) : EReal) - f y.val :=
  rfl

/-- Every nonnegative point `y ≥ 0` bounds `nonnegFenchelConjugate f p` from below. -/
theorem le_nonnegFenchelConjugate (f : ℝ → EReal) {y : ℝ} (hy : 0 ≤ y) (p : ℝ) :
    ((y * p : ℝ) : EReal) - f y ≤ nonnegFenchelConjugate f p :=
  le_iSup (fun z : {z : ℝ // 0 ≤ z} ↦ ((z.val * p : ℝ) : EReal) - f z.val) ⟨y, hy⟩

/-- An upper bound for `nonnegFenchelConjugate f p` is equivalent to a pointwise bound over all
`y ≥ 0`. -/
theorem nonnegFenchelConjugate_le_iff {f : ℝ → EReal} {p : ℝ} {a : EReal} :
    nonnegFenchelConjugate f p ≤ a ↔ ∀ y : ℝ, 0 ≤ y → ((y * p : ℝ) : EReal) - f y ≤ a :=
  iSup_le_iff.trans ⟨fun h y hy ↦ h ⟨y, hy⟩, fun h z ↦ h z.val z.property⟩

/-- A bound valid for every `y ≥ 0` bounds `nonnegFenchelConjugate f p`. -/
theorem nonnegFenchelConjugate_le {f : ℝ → EReal} {p : ℝ} {a : EReal}
    (h : ∀ y : ℝ, 0 ≤ y → ((y * p : ℝ) : EReal) - f y ≤ a) :
    nonnegFenchelConjugate f p ≤ a :=
  nonnegFenchelConjugate_le_iff.2 h

/-- The nonnegative Fenchel conjugate never exceeds the unrestricted Fenchel conjugate. -/
theorem nonnegFenchelConjugate_le_fenchelConjugate (f : ℝ → EReal) (p : ℝ) :
    nonnegFenchelConjugate f p ≤ TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) f p :=
  nonnegFenchelConjugate_le fun y _ ↦ by
    simpa [LinearMap.mul_apply'] using
      TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) f y p

/-- For `a ≤ b` and `p ≥ 0`, the Fenchel conjugate of `boxIndicator a b` at `p` equals `b * p`. -/
theorem fenchelConjugate_boxIndicator_of_nonneg {a b p : ℝ} (hab : a ≤ b) (hp : 0 ≤ p) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (boxIndicator a b) p = ((b * p : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun y ↦ ?_
    rw [LinearMap.mul_apply']
    by_cases hy : y ∈ Set.Icc a b
    · rw [boxIndicator_of_mem hy, sub_zero, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_right hy.2 hp
    · rw [boxIndicator_of_notMem hy, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
      exact bot_le
  · have hsub := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (boxIndicator a b) b p
    rwa [LinearMap.mul_apply', boxIndicator_of_mem ⟨hab, le_rfl⟩, sub_zero] at hsub

/-- For `a ≤ b` and `p ≤ 0`, the Fenchel conjugate of `boxIndicator a b` at `p` equals `a * p`. -/
theorem fenchelConjugate_boxIndicator_of_nonpos {a b p : ℝ} (hab : a ≤ b) (hp : p ≤ 0) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (boxIndicator a b) p = ((a * p : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun y ↦ ?_
    rw [LinearMap.mul_apply']
    by_cases hy : y ∈ Set.Icc a b
    · rw [boxIndicator_of_mem hy, sub_zero, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonpos_right hy.1 hp
    · rw [boxIndicator_of_notMem hy, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
      exact bot_le
  · have hsub := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (boxIndicator a b) a p
    rwa [LinearMap.mul_apply', boxIndicator_of_mem ⟨le_rfl, hab⟩, sub_zero] at hsub

/-- For `C ≥ 0` and `p ≥ 0`, the Fenchel conjugate of `nonnegBoxIndicator C` at `p` equals
`C * p`. -/
theorem fenchelConjugate_nonnegBoxIndicator {C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (nonnegBoxIndicator C) p =
      ((C * p : ℝ) : EReal) :=
  fenchelConjugate_boxIndicator_of_nonneg hC hp

/-- For `a ≤ 0 ≤ b` and `p ≥ 0`, the nonnegative-domain Fenchel conjugate of `boxIndicator a b`
at `p` equals `b * p`. -/
theorem nonnegFenchelConjugate_boxIndicator {a b p : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    nonnegFenchelConjugate (boxIndicator a b) p = ((b * p : ℝ) : EReal) := by
  have hab : a ≤ b := ha.trans hb
  refine le_antisymm ?_ ?_
  · refine nonnegFenchelConjugate_le fun y _ ↦ ?_
    by_cases hy : y ∈ Set.Icc a b
    · rw [boxIndicator_of_mem hy, sub_zero, EReal.coe_le_coe_iff]
      exact mul_le_mul_of_nonneg_right hy.2 hp
    · rw [boxIndicator_of_notMem hy, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
      exact bot_le
  · have hsub := le_nonnegFenchelConjugate (boxIndicator a b) hb p
    rwa [boxIndicator_of_mem ⟨hab, le_rfl⟩, sub_zero] at hsub

end BoxConjugate

/-! ### Exponential posted-price function -/

section ExpPostedPrice

private lemma six_mul_div_gt_one {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U) : 1 < 6 * U / L := by
  have h1 : 1 ≤ U / L := (one_le_div hL).2 hLU
  have h2 : 6 ≤ 6 * (U / L) := by linarith
  simpa [mul_div_assoc] using (by norm_num : (1 : ℝ) < 6).trans_le h2

private lemma log_six_mul_div_pos {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U) :
    0 < Real.log (6 * U / L) :=
  Real.log_pos (six_mul_div_gt_one hL hLU)

/-- Exponential posted-price function `(L / 6) * (6 * U / L) ^ (y / cap)` parameterized by lower
and upper value bounds `L`, `U` and capacity `cap`. -/
def expPostedPrice (L U cap y : ℝ) : ℝ :=
  (L / 6) * (6 * U / L) ^ (y / cap)

/-- Definitional unfolding of `Optimization.expPostedPrice`. -/
theorem expPostedPrice_def (L U cap y : ℝ) :
    expPostedPrice L U cap y = (L / 6) * (6 * U / L) ^ (y / cap) :=
  rfl

/-- Evaluation of `Optimization.expPostedPrice` at `y = 0` gives `L / 6`. -/
@[simp]
theorem expPostedPrice_zero {L U cap : ℝ} (hL : 0 < L) (hLU : L ≤ U) (hcap : cap ≠ 0) :
    expPostedPrice L U cap 0 = L / 6 := by
  have hr : 0 < 6 * U / L := zero_lt_one.trans (six_mul_div_gt_one hL hLU)
  have hdiv : (0 : ℝ) / cap = 0 := (eq_div_of_mul_eq hcap (zero_mul cap)).symm
  rw [expPostedPrice_def, hdiv, Real.rpow_def_of_pos hr, mul_zero, Real.exp_zero, mul_one]

/-- Evaluation of `Optimization.expPostedPrice` at full capacity `y = cap` gives `U`. -/
theorem expPostedPrice_cap {L U cap : ℝ} (hL : 0 < L) (hLU : L ≤ U) (hcap : 0 < cap) :
    expPostedPrice L U cap cap = U := by
  have hU : 0 < U := hL.trans_le hLU
  rw [expPostedPrice_def, div_self hcap.ne', Real.rpow_one]
  field_simp [hL.ne', hU.ne']

/-- Positivity of `Optimization.expPostedPrice` whenever `0 < L ≤ U`. -/
theorem expPostedPrice_pos {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U) (cap y : ℝ) :
    0 < expPostedPrice L U cap y := by
  rw [expPostedPrice_def]
  have hr : 0 < 6 * U / L := zero_lt_one.trans (six_mul_div_gt_one hL hLU)
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos hr _)

/-- Monotonicity of `Optimization.expPostedPrice` in `y` when `0 < L ≤ U` and `0 < cap`. -/
theorem expPostedPrice_mono {L U cap : ℝ} (hL : 0 < L) (hLU : L ≤ U) (hcap : 0 < cap) :
    Monotone (expPostedPrice L U cap) := by
  intro y₁ y₂ hy
  rw [expPostedPrice_def, expPostedPrice_def]
  have hr : 1 ≤ 6 * U / L := (six_mul_div_gt_one hL hLU).le
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr (div_le_div_of_nonneg_right hy hcap.le))
    (by positivity)

/-- Strict monotonicity of `Optimization.expPostedPrice` in `y` when `0 < L ≤ U` and `0 < cap`. -/
theorem expPostedPrice_strictMono {L U cap : ℝ} (hL : 0 < L) (hLU : L ≤ U) (hcap : 0 < cap) :
    StrictMono (expPostedPrice L U cap) := by
  intro y₁ y₂ hy
  rw [expPostedPrice_def, expPostedPrice_def]
  have hr : 1 < 6 * U / L := six_mul_div_gt_one hL hLU
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_lt hr (div_lt_div_of_pos_right hy hcap))
    (by positivity)

/-- Antitonicity of `y ↦ Optimization.expPostedPrice L U cap (-y)` when `0 < L ≤ U` and
`0 < cap`. -/
theorem expPostedPrice_antitone_neg {L U cap : ℝ} (hL : 0 < L) (hLU : L ≤ U) (hcap : 0 < cap) :
    Antitone (fun y ↦ expPostedPrice L U cap (-y)) :=
  fun _ _ hy ↦ expPostedPrice_mono hL hLU hcap (neg_le_neg hy)

/-- Exact derivative `HasDerivAt` of `Optimization.expPostedPrice` with respect to `y`. -/
theorem hasDerivAt_expPostedPrice {L U cap : ℝ} (hL : 0 < L) (hLU : L ≤ U) (hcap : cap ≠ 0)
    (y : ℝ) :
    HasDerivAt (fun t ↦ expPostedPrice L U cap t)
      ((Real.log (6 * U / L) / cap) * expPostedPrice L U cap y) y := by
  have hr : 0 < 6 * U / L := zero_lt_one.trans (six_mul_div_gt_one hL hLU)
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / cap) (1 / cap) y := by
    have hq := (hasDerivAt_id y).div (hasDerivAt_const y cap) hcap
    have hval : (1 * cap - id y * 0) / cap ^ 2 = 1 / cap := by
      field_simp [hcap]
      ring
    rwa [hval] at hq
  have hpow : HasDerivAt (fun t : ℝ ↦ (6 * U / L) ^ (t / cap))
      ((6 * U / L) ^ (y / cap) * Real.log (6 * U / L) * (1 / cap)) y :=
    (Real.hasStrictDerivAt_const_rpow hr (y / cap)).hasDerivAt.comp y hdiv
  have hmul : HasDerivAt (fun t : ℝ ↦ (L / 6) * (6 * U / L) ^ (t / cap))
      ((L / 6) * ((6 * U / L) ^ (y / cap) * Real.log (6 * U / L) * (1 / cap))) y :=
    hpow.const_mul (L / 6)
  convert hmul using 1
  · ext t
    rw [expPostedPrice_def]
  · rw [expPostedPrice_def]
    ring

/-- Explicit `deriv` formula for `Optimization.expPostedPrice`. -/
theorem deriv_expPostedPrice {L U cap : ℝ} (hL : 0 < L) (hLU : L ≤ U) (hcap : cap ≠ 0) (y : ℝ) :
    deriv (fun t ↦ expPostedPrice L U cap t) y =
      (Real.log (6 * U / L) / cap) * expPostedPrice L U cap y :=
  (hasDerivAt_expPostedPrice hL hLU hcap y).deriv

end ExpPostedPrice

/-! ### Infinitesimal differential allocation-payment relationships -/

section DiffAllocPayment

/-- Infinitesimal differential allocation-payment inequality for a posted price curve `p`, primal
marginal utility `f'`, conjugate marginal cost `fStar'`, competitive ratio `α`, state `y`, and
increment `dy`. -/
def HasDiffAllocPayment (p f' fStar' : ℝ → ℝ) (α y dy : ℝ) : Prop :=
  (p y - f' y) * dy ≥ (1 / α) * fStar' (p y) * (deriv p y * dy)

/-- Definitional unfolding of `Optimization.HasDiffAllocPayment`. -/
theorem hasDiffAllocPayment_def (p f' fStar' : ℝ → ℝ) (α y dy : ℝ) :
    HasDiffAllocPayment p f' fStar' α y dy ↔
      (p y - f' y) * dy ≥ (1 / α) * fStar' (p y) * (deriv p y * dy) :=
  Iff.rfl

/-- Logical characterization of `Optimization.HasDiffAllocPayment`. -/
@[simp, grind =]
theorem hasDiffAllocPayment_iff {p f' fStar' : ℝ → ℝ} {α y dy : ℝ} :
    HasDiffAllocPayment p f' fStar' α y dy ↔
      (p y - f' y) * dy ≥ (1 / α) * fStar' (p y) * (deriv p y * dy) :=
  Iff.rfl

/-- Coupled infinitesimal differential allocation-payment inequality across two constraints
`(pa, fa', faStar')` and `(pb, fb', fbStar')`. -/
def HasCoupledDiffAllocPayment (pa fa' faStar' pb fb' fbStar' : ℝ → ℝ)
    (α ya yb dya dyb : ℝ) : Prop :=
  (pa ya - fa' ya) * dya + (pb yb - fb' yb) * dyb ≥
    (1 / α) * (faStar' (pa ya) * deriv pa ya * dya + fbStar' (pb yb) * deriv pb yb * dyb)

/-- Definitional unfolding of `Optimization.HasCoupledDiffAllocPayment`. -/
theorem hasCoupledDiffAllocPayment_def (pa fa' faStar' pb fb' fbStar' : ℝ → ℝ)
    (α ya yb dya dyb : ℝ) :
    HasCoupledDiffAllocPayment pa fa' faStar' pb fb' fbStar' α ya yb dya dyb ↔
      (pa ya - fa' ya) * dya + (pb yb - fb' yb) * dyb ≥
        (1 / α) * (faStar' (pa ya) * deriv pa ya * dya + fbStar' (pb yb) * deriv pb yb * dyb) :=
  Iff.rfl

/-- Logical characterization of `Optimization.HasCoupledDiffAllocPayment`. -/
@[simp, grind =]
theorem hasCoupledDiffAllocPayment_iff {pa fa' faStar' pb fb' fbStar' : ℝ → ℝ}
    {α ya yb dya dyb : ℝ} :
    HasCoupledDiffAllocPayment pa fa' faStar' pb fb' fbStar' α ya yb dya dyb ↔
      (pa ya - fa' ya) * dya + (pb yb - fb' yb) * dyb ≥
        (1 / α) * (faStar' (pa ya) * deriv pa ya * dya + fbStar' (pb yb) * deriv pb yb * dyb) :=
  Iff.rfl

/-- Under `0 < L ≤ U`, `0 < cap`, `0 < dy`, `0 < α`, `f' y = 0`, and `fStar' (p y) = cap`, the
exponential posted price satisfies `HasDiffAllocPayment` if and only if
`Real.log (6 * U / L) ≤ α`. -/
theorem hasDiffAllocPayment_expPostedPrice_iff
    {L U cap α y dy : ℝ} {f' fStar' : ℝ → ℝ}
    (hL : 0 < L) (hLU : L ≤ U) (hcap : 0 < cap) (hdy : 0 < dy) (hα : 0 < α)
    (hf' : f' y = 0) (hfStar' : fStar' (expPostedPrice L U cap y) = cap) :
    HasDiffAllocPayment (expPostedPrice L U cap) f' fStar' α y dy ↔
      Real.log (6 * U / L) ≤ α := by
  have hp : 0 < expPostedPrice L U cap y := expPostedPrice_pos hL hLU cap y
  have hpdy : 0 < expPostedPrice L U cap y * dy := mul_pos hp hdy
  have hderiv : deriv (expPostedPrice L U cap) y =
      (Real.log (6 * U / L) / cap) * expPostedPrice L U cap y :=
    deriv_expPostedPrice hL hLU hcap.ne' y
  have hrhs : (1 / α) * fStar' (expPostedPrice L U cap y) *
        (deriv (expPostedPrice L U cap) y * dy) =
      (Real.log (6 * U / L) / α) * (expPostedPrice L U cap y * dy) := by
    rw [hfStar', hderiv]
    field_simp [hcap.ne', hα.ne']
  rw [hasDiffAllocPayment_def, hf', sub_zero, hrhs]
  constructor
  · intro h
    have hdiv : Real.log (6 * U / L) / α ≤ 1 := by
      nlinarith [hpdy]
    exact (div_le_one hα).1 hdiv
  · intro hlog
    have hdiv : Real.log (6 * U / L) / α ≤ 1 := (div_le_one hα).2 hlog
    nlinarith [hpdy]

/-- Capacity-weighted derivative identities for coupled exponential posted-price curves sharing the
value ratio `U₁ / L₁ = U₂ / L₂`. -/
theorem coupledExpPostedPrice_diff_identities
    {L₁ U₁ cap₁ L₂ U₂ cap₂ : ℝ}
    (hL₁ : 0 < L₁) (hLU₁ : L₁ ≤ U₁) (hcap₁ : 0 < cap₁)
    (hL₂ : 0 < L₂) (hLU₂ : L₂ ≤ U₂) (hcap₂ : 0 < cap₂)
    (hratio : U₁ / L₁ = U₂ / L₂) (ya dya : ℝ) :
    cap₁ * deriv (expPostedPrice L₁ U₁ cap₁) ya =
        Real.log (6 * U₁ / L₁) * expPostedPrice L₁ U₁ cap₁ ya ∧
      cap₂ * deriv (expPostedPrice L₂ U₂ cap₂) (-ya) =
        Real.log (6 * U₁ / L₁) * expPostedPrice L₂ U₂ cap₂ (-ya) ∧
      cap₁ * deriv (expPostedPrice L₁ U₁ cap₁) ya * dya +
          cap₂ * deriv (expPostedPrice L₂ U₂ cap₂) (-ya) * (-dya) =
        Real.log (6 * U₁ / L₁) *
          ((expPostedPrice L₁ U₁ cap₁ ya - expPostedPrice L₂ U₂ cap₂ (-ya)) * dya) := by
  have h₆ : 6 * U₂ / L₂ = 6 * U₁ / L₁ := by
    calc
      6 * U₂ / L₂ = 6 * (U₂ / L₂) := by ring
      _ = 6 * (U₁ / L₁) := by rw [hratio]
      _ = 6 * U₁ / L₁ := by ring
  have hd₁ : cap₁ * deriv (expPostedPrice L₁ U₁ cap₁) ya =
      Real.log (6 * U₁ / L₁) * expPostedPrice L₁ U₁ cap₁ ya := by
    rw [deriv_expPostedPrice hL₁ hLU₁ hcap₁.ne' ya]
    field_simp [hcap₁.ne']
  have hd₂ : cap₂ * deriv (expPostedPrice L₂ U₂ cap₂) (-ya) =
      Real.log (6 * U₁ / L₁) * expPostedPrice L₂ U₂ cap₂ (-ya) := by
    rw [deriv_expPostedPrice hL₂ hLU₂ hcap₂.ne' (-ya), h₆]
    field_simp [hcap₂.ne']
  refine ⟨hd₁, hd₂, ?_⟩
  rw [hd₁, hd₂]
  ring

/-- Along coupled increments `(ya, -ya)` and `(dya, -dya)`, `HasCoupledDiffAllocPayment` holds with
exact equality at `α = Real.log (6 * U₁ / L₁)` for all `ya dya : ℝ`. -/
theorem hasCoupledDiffAllocPayment_expPostedPrice_eq
    {L₁ U₁ cap₁ L₂ U₂ cap₂ : ℝ} {fa' faStar' fb' fbStar' : ℝ → ℝ}
    (hL₁ : 0 < L₁) (hLU₁ : L₁ ≤ U₁) (hcap₁ : 0 < cap₁)
    (hL₂ : 0 < L₂) (hLU₂ : L₂ ≤ U₂) (hcap₂ : 0 < cap₂)
    (hratio : U₁ / L₁ = U₂ / L₂) (ya dya : ℝ)
    (hfa' : fa' ya = 0) (hfb' : fb' (-ya) = 0)
    (hfaStar' : faStar' (expPostedPrice L₁ U₁ cap₁ ya) = cap₁)
    (hfbStar' : fbStar' (expPostedPrice L₂ U₂ cap₂ (-ya)) = cap₂) :
    (expPostedPrice L₁ U₁ cap₁ ya - fa' ya) * dya +
        (expPostedPrice L₂ U₂ cap₂ (-ya) - fb' (-ya)) * (-dya) =
      (1 / Real.log (6 * U₁ / L₁)) *
        (faStar' (expPostedPrice L₁ U₁ cap₁ ya) * deriv (expPostedPrice L₁ U₁ cap₁) ya * dya +
          fbStar' (expPostedPrice L₂ U₂ cap₂ (-ya)) *
            deriv (expPostedPrice L₂ U₂ cap₂) (-ya) * (-dya)) := by
  have hid := (coupledExpPostedPrice_diff_identities hL₁ hLU₁ hcap₁ hL₂ hLU₂ hcap₂
    hratio ya dya).2.2
  have hlog : Real.log (6 * U₁ / L₁) ≠ 0 := (log_six_mul_div_pos hL₁ hLU₁).ne'
  rw [hfa', hfb', sub_zero, sub_zero, hfaStar', hfbStar', hid]
  field_simp [hlog]
  ring

/-- Coupled differential allocation-payment holds at `α = Real.log (6 * U₁ / L₁)` for all
`ya dya : ℝ`. -/
theorem hasCoupledDiffAllocPayment_expPostedPrice_of_eq_log
    {L₁ U₁ cap₁ L₂ U₂ cap₂ : ℝ} {fa' faStar' fb' fbStar' : ℝ → ℝ}
    (hL₁ : 0 < L₁) (hLU₁ : L₁ ≤ U₁) (hcap₁ : 0 < cap₁)
    (hL₂ : 0 < L₂) (hLU₂ : L₂ ≤ U₂) (hcap₂ : 0 < cap₂)
    (hratio : U₁ / L₁ = U₂ / L₂) (ya dya : ℝ)
    (hfa' : fa' ya = 0) (hfb' : fb' (-ya) = 0)
    (hfaStar' : faStar' (expPostedPrice L₁ U₁ cap₁ ya) = cap₁)
    (hfbStar' : fbStar' (expPostedPrice L₂ U₂ cap₂ (-ya)) = cap₂) :
    HasCoupledDiffAllocPayment (expPostedPrice L₁ U₁ cap₁) fa' faStar'
      (expPostedPrice L₂ U₂ cap₂) fb' fbStar' (Real.log (6 * U₁ / L₁)) ya (-ya) dya (-dya) :=
  ge_of_eq (hasCoupledDiffAllocPayment_expPostedPrice_eq hL₁ hLU₁ hcap₁ hL₂ hLU₂ hcap₂
    hratio ya dya hfa' hfb' hfaStar' hfbStar')

private lemma coupledExpPostedPrice_iff_mul_le
    {L₁ U₁ cap₁ L₂ U₂ cap₂ α ya dya : ℝ} {fa' faStar' fb' fbStar' : ℝ → ℝ}
    (hL₁ : 0 < L₁) (hLU₁ : L₁ ≤ U₁) (hcap₁ : 0 < cap₁)
    (hL₂ : 0 < L₂) (hLU₂ : L₂ ≤ U₂) (hcap₂ : 0 < cap₂)
    (hratio : U₁ / L₁ = U₂ / L₂)
    (hfa' : fa' ya = 0) (hfb' : fb' (-ya) = 0)
    (hfaStar' : faStar' (expPostedPrice L₁ U₁ cap₁ ya) = cap₁)
    (hfbStar' : fbStar' (expPostedPrice L₂ U₂ cap₂ (-ya)) = cap₂) :
    HasCoupledDiffAllocPayment (expPostedPrice L₁ U₁ cap₁) fa' faStar'
        (expPostedPrice L₂ U₂ cap₂) fb' fbStar' α ya (-ya) dya (-dya) ↔
      (Real.log (6 * U₁ / L₁) / α) *
          ((expPostedPrice L₁ U₁ cap₁ ya - expPostedPrice L₂ U₂ cap₂ (-ya)) * dya) ≤
        (expPostedPrice L₁ U₁ cap₁ ya - expPostedPrice L₂ U₂ cap₂ (-ya)) * dya := by
  have hid := (coupledExpPostedPrice_diff_identities hL₁ hLU₁ hcap₁ hL₂ hLU₂ hcap₂
    hratio ya dya).2.2
  rw [hasCoupledDiffAllocPayment_def, hfa', hfb', sub_zero, sub_zero, hfaStar', hfbStar', hid]
  have hlhs : expPostedPrice L₁ U₁ cap₁ ya * dya +
        expPostedPrice L₂ U₂ cap₂ (-ya) * (-dya) =
      (expPostedPrice L₁ U₁ cap₁ ya - expPostedPrice L₂ U₂ cap₂ (-ya)) * dya := by ring
  have hrhs : (1 / α) * (Real.log (6 * U₁ / L₁) *
        ((expPostedPrice L₁ U₁ cap₁ ya - expPostedPrice L₂ U₂ cap₂ (-ya)) * dya)) =
      (Real.log (6 * U₁ / L₁) / α) *
        ((expPostedPrice L₁ U₁ cap₁ ya - expPostedPrice L₂ U₂ cap₂ (-ya)) * dya) := by ring
  rw [hlhs, hrhs]

/-- When `(pa ya - pb (-ya)) * dya > 0` and `0 < α`, `HasCoupledDiffAllocPayment` holds if and
only if `Real.log (6 * U₁ / L₁) ≤ α`. -/
theorem hasCoupledDiffAllocPayment_expPostedPrice_of_pos_iff
    {L₁ U₁ cap₁ L₂ U₂ cap₂ α ya dya : ℝ} {fa' faStar' fb' fbStar' : ℝ → ℝ}
    (hL₁ : 0 < L₁) (hLU₁ : L₁ ≤ U₁) (hcap₁ : 0 < cap₁)
    (hL₂ : 0 < L₂) (hLU₂ : L₂ ≤ U₂) (hcap₂ : 0 < cap₂)
    (hratio : U₁ / L₁ = U₂ / L₂) (hα : 0 < α)
    (hfa' : fa' ya = 0) (hfb' : fb' (-ya) = 0)
    (hfaStar' : faStar' (expPostedPrice L₁ U₁ cap₁ ya) = cap₁)
    (hfbStar' : fbStar' (expPostedPrice L₂ U₂ cap₂ (-ya)) = cap₂)
    (hpos : 0 < (expPostedPrice L₁ U₁ cap₁ ya - expPostedPrice L₂ U₂ cap₂ (-ya)) * dya) :
    HasCoupledDiffAllocPayment (expPostedPrice L₁ U₁ cap₁) fa' faStar'
        (expPostedPrice L₂ U₂ cap₂) fb' fbStar' α ya (-ya) dya (-dya) ↔
      Real.log (6 * U₁ / L₁) ≤ α := by
  rw [coupledExpPostedPrice_iff_mul_le hL₁ hLU₁ hcap₁ hL₂ hLU₂ hcap₂ hratio
    hfa' hfb' hfaStar' hfbStar']
  constructor
  · intro h
    have hdiv : Real.log (6 * U₁ / L₁) / α ≤ 1 := by nlinarith [hpos]
    exact (div_le_one hα).1 hdiv
  · intro hlog
    have hdiv : Real.log (6 * U₁ / L₁) / α ≤ 1 := (div_le_one hα).2 hlog
    nlinarith [hpos]

/-- When `(pa ya - pb (-ya)) * dya < 0` and `0 < α`, `HasCoupledDiffAllocPayment` holds if and
only if `α ≤ Real.log (6 * U₁ / L₁)`. -/
theorem hasCoupledDiffAllocPayment_expPostedPrice_of_neg_iff
    {L₁ U₁ cap₁ L₂ U₂ cap₂ α ya dya : ℝ} {fa' faStar' fb' fbStar' : ℝ → ℝ}
    (hL₁ : 0 < L₁) (hLU₁ : L₁ ≤ U₁) (hcap₁ : 0 < cap₁)
    (hL₂ : 0 < L₂) (hLU₂ : L₂ ≤ U₂) (hcap₂ : 0 < cap₂)
    (hratio : U₁ / L₁ = U₂ / L₂) (hα : 0 < α)
    (hfa' : fa' ya = 0) (hfb' : fb' (-ya) = 0)
    (hfaStar' : faStar' (expPostedPrice L₁ U₁ cap₁ ya) = cap₁)
    (hfbStar' : fbStar' (expPostedPrice L₂ U₂ cap₂ (-ya)) = cap₂)
    (hneg : (expPostedPrice L₁ U₁ cap₁ ya - expPostedPrice L₂ U₂ cap₂ (-ya)) * dya < 0) :
    HasCoupledDiffAllocPayment (expPostedPrice L₁ U₁ cap₁) fa' faStar'
        (expPostedPrice L₂ U₂ cap₂) fb' fbStar' α ya (-ya) dya (-dya) ↔
      α ≤ Real.log (6 * U₁ / L₁) := by
  rw [coupledExpPostedPrice_iff_mul_le hL₁ hLU₁ hcap₁ hL₂ hLU₂ hcap₂ hratio
    hfa' hfb' hfaStar' hfbStar']
  constructor
  · intro h
    have hdiv : 1 ≤ Real.log (6 * U₁ / L₁) / α := by nlinarith [hneg]
    exact (one_le_div hα).1 hdiv
  · intro hlog
    have hdiv : 1 ≤ Real.log (6 * U₁ / L₁) / α := (one_le_div hα).2 hlog
    nlinarith [hneg]

/-- When `(pa ya - pb (-ya)) * dya < 0` (with arbitrary `α : ℝ`), `HasCoupledDiffAllocPayment`
holds if and only if `0 < α ∧ α ≤ Real.log (6 * U₁ / L₁)`. -/
theorem hasCoupledDiffAllocPayment_expPostedPrice_of_neg_iff_pos_and
    {L₁ U₁ cap₁ L₂ U₂ cap₂ α ya dya : ℝ} {fa' faStar' fb' fbStar' : ℝ → ℝ}
    (hL₁ : 0 < L₁) (hLU₁ : L₁ ≤ U₁) (hcap₁ : 0 < cap₁)
    (hL₂ : 0 < L₂) (hLU₂ : L₂ ≤ U₂) (hcap₂ : 0 < cap₂)
    (hratio : U₁ / L₁ = U₂ / L₂)
    (hfa' : fa' ya = 0) (hfb' : fb' (-ya) = 0)
    (hfaStar' : faStar' (expPostedPrice L₁ U₁ cap₁ ya) = cap₁)
    (hfbStar' : fbStar' (expPostedPrice L₂ U₂ cap₂ (-ya)) = cap₂)
    (hneg : (expPostedPrice L₁ U₁ cap₁ ya - expPostedPrice L₂ U₂ cap₂ (-ya)) * dya < 0) :
    HasCoupledDiffAllocPayment (expPostedPrice L₁ U₁ cap₁) fa' faStar'
        (expPostedPrice L₂ U₂ cap₂) fb' fbStar' α ya (-ya) dya (-dya) ↔
      0 < α ∧ α ≤ Real.log (6 * U₁ / L₁) := by
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · rw [coupledExpPostedPrice_iff_mul_le hL₁ hLU₁ hcap₁ hL₂ hLU₂ hcap₂ hratio
      hfa' hfb' hfaStar' hfbStar']
    have hlog : 0 < Real.log (6 * U₁ / L₁) := log_six_mul_div_pos hL₁ hLU₁
    have hdiv_neg : Real.log (6 * U₁ / L₁) / α < 0 := div_neg_of_pos_of_neg hlog hα_neg
    have hfalse : ¬ (Real.log (6 * U₁ / L₁) / α) *
          ((expPostedPrice L₁ U₁ cap₁ ya - expPostedPrice L₂ U₂ cap₂ (-ya)) * dya) ≤
        (expPostedPrice L₁ U₁ cap₁ ya - expPostedPrice L₂ U₂ cap₂ (-ya)) * dya := by
      nlinarith [mul_pos_of_neg_of_neg hdiv_neg hneg]
    simp [hfalse, hα_neg.not_gt]
  · rw [coupledExpPostedPrice_iff_mul_le hL₁ hLU₁ hcap₁ hL₂ hLU₂ hcap₂ hratio
      hfa' hfb' hfaStar' hfbStar']
    simp [div_zero, zero_mul, hneg.not_ge]
  · rw [hasCoupledDiffAllocPayment_expPostedPrice_of_neg_iff hL₁ hLU₁ hcap₁ hL₂ hLU₂ hcap₂
      hratio hα_pos hfa' hfb' hfaStar' hfbStar' hneg]
    exact ⟨fun h ↦ ⟨hα_pos, h⟩, fun h ↦ h.2⟩

end DiffAllocPayment

/-! ### Discrete exponential step factor -/

section DiscreteStepFactor

/-- Discrete exponential step factor `(r ^ δ - 1) / δ`. -/
def expStepFactor (r δ : ℝ) : ℝ :=
  (r ^ δ - 1) / δ

/-- Definitional unfolding of `Optimization.expStepFactor`. -/
theorem expStepFactor_def (r δ : ℝ) :
    expStepFactor r δ = (r ^ δ - 1) / δ :=
  rfl

/-- By convexity of `t ↦ r ^ t`, `expStepFactor r` is monotone on `(0, +∞)` for `r > 0`. -/
theorem expStepFactor_mono {r t δ : ℝ} (hr : 0 < r) (ht : 0 < t) (hδ : 0 < δ) (htδ : t ≤ δ) :
    expStepFactor r t ≤ expStepFactor r δ := by
  have hconv : ConvexOn ℝ Set.univ (fun s : ℝ ↦ r ^ s) := convexOn_rpow_left hr
  have hsec := hconv.secant_mono (Set.mem_univ (0 : ℝ)) (Set.mem_univ t) (Set.mem_univ δ)
    ht.ne' hδ.ne' htδ
  simpa [expStepFactor_def, Real.rpow_zero, sub_zero] using hsec

/-- Discrete exponential price increment bound: for `0 < L ≤ U`, `0 < cap`, `0 < δ`, and
`0 ≤ dy ≤ δ * cap`, `cap * (p (y + dy) - p y) ≤ expStepFactor (6 * U / L) δ * p y * dy`. -/
theorem expPostedPrice_discrete_diff_le
    {L U cap δ y dy : ℝ}
    (hL : 0 < L) (hLU : L ≤ U) (hcap : 0 < cap) (hδ : 0 < δ)
    (hdy0 : 0 ≤ dy) (hdy : dy ≤ δ * cap) :
    cap * (expPostedPrice L U cap (y + dy) - expPostedPrice L U cap y) ≤
      expStepFactor (6 * U / L) δ * expPostedPrice L U cap y * dy := by
  rcases hdy0.eq_or_lt with rfl | hdy_pos
  · simp
  have hr : 0 < 6 * U / L := zero_lt_one.trans (six_mul_div_gt_one hL hLU)
  have hp : 0 < expPostedPrice L U cap y := expPostedPrice_pos hL hLU cap y
  have ht_pos : 0 < dy / cap := div_pos hdy_pos hcap
  have ht_le : dy / cap ≤ δ := (div_le_iff₀ hcap).2 hdy
  have hfac : expStepFactor (6 * U / L) (dy / cap) ≤ expStepFactor (6 * U / L) δ :=
    expStepFactor_mono hr ht_pos hδ ht_le
  have hid : expPostedPrice L U cap (y + dy) - expPostedPrice L U cap y =
      expPostedPrice L U cap y * ((6 * U / L) ^ (dy / cap) - 1) := by
    rw [expPostedPrice_def, expPostedPrice_def, add_div, Real.rpow_add hr]
    ring
  have hlhs : cap * (expPostedPrice L U cap (y + dy) - expPostedPrice L U cap y) =
      expStepFactor (6 * U / L) (dy / cap) * expPostedPrice L U cap y * dy := by
    rw [hid, expStepFactor_def]
    field_simp [hcap.ne', hdy_pos.ne']
  rw [hlhs]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfac hp.le) hdy0

/-- Strict inequality `Real.log r < expStepFactor r δ` for all `1 < r` and `0 < δ`. -/
theorem log_lt_expStepFactor {r δ : ℝ} (hr : 1 < r) (hδ : 0 < δ) :
    Real.log r < expStepFactor r δ := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlog : 0 < Real.log r := Real.log_pos hr
  have hx : δ * Real.log r ≠ 0 := (mul_pos hδ hlog).ne'
  have hexp : δ * Real.log r + 1 < Real.exp (δ * Real.log r) := Real.add_one_lt_exp hx
  rw [mul_comm δ (Real.log r), ← Real.rpow_def_of_pos hr0] at hexp
  rw [expStepFactor_def, lt_div_iff₀ hδ]
  linarith

/-- Strict discrete gap above `Real.log`: for every positive increment `0 < dy`, the discrete
price increase strictly exceeds the logarithmic infinitesimal rate. -/
theorem expPostedPrice_discrete_diff_gt_log
    {L U cap y dy : ℝ}
    (hL : 0 < L) (hLU : L ≤ U) (hcap : 0 < cap) (hdy : 0 < dy) :
    expPostedPrice L U cap y * dy <
      (1 / Real.log (6 * U / L)) * cap *
        (expPostedPrice L U cap (y + dy) - expPostedPrice L U cap y) := by
  have hr1 : 1 < 6 * U / L := six_mul_div_gt_one hL hLU
  have hr0 : 0 < 6 * U / L := zero_lt_one.trans hr1
  have hlog : 0 < Real.log (6 * U / L) := Real.log_pos hr1
  have hp : 0 < expPostedPrice L U cap y := expPostedPrice_pos hL hLU cap y
  have hgap : Real.log (6 * U / L) < expStepFactor (6 * U / L) (dy / cap) :=
    log_lt_expStepFactor hr1 (div_pos hdy hcap)
  have hid : expPostedPrice L U cap (y + dy) - expPostedPrice L U cap y =
      expPostedPrice L U cap y * ((6 * U / L) ^ (dy / cap) - 1) := by
    rw [expPostedPrice_def, expPostedPrice_def, add_div, Real.rpow_add hr0]
    ring
  have hrhs : (1 / Real.log (6 * U / L)) * cap *
        (expPostedPrice L U cap (y + dy) - expPostedPrice L U cap y) =
      (expStepFactor (6 * U / L) (dy / cap) / Real.log (6 * U / L)) *
        (expPostedPrice L U cap y * dy) := by
    rw [hid, expStepFactor_def]
    field_simp [hlog.ne', hcap.ne', hdy.ne']
  rw [hrhs]
  have h1 : 1 < expStepFactor (6 * U / L) (dy / cap) / Real.log (6 * U / L) :=
    (one_lt_div hlog).2 hgap
  nlinarith [mul_pos hp hdy]

/-- As the step size `δ → 0⁺`, `expStepFactor r δ` converges to `Real.log r` for any `r > 0`. -/
theorem tendsto_expStepFactor_log {r : ℝ} (hr : 0 < r) :
    Tendsto (expStepFactor r) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log r)) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ r ^ t) (Real.log r) 0 := by
    simpa [Real.rpow_zero] using (Real.hasStrictDerivAt_const_rpow hr 0).hasDerivAt
  refine hderiv.tendsto_slope_zero_right.congr fun δ ↦ ?_
  simp only [expStepFactor_def, smul_eq_mul, zero_add, Real.rpow_zero]
  ring

/-- Lower bound on discrete exponential price decrements from `1 + x ≤ exp x`: for `0 < L ≤ U`,
`0 < cap`, and `0 ≤ dy`, `cap * (p (y - dy) - p y) ≥ -Real.log (6 * U / L) * p y * dy`. -/
theorem expPostedPrice_neg_discrete_diff_ge
    {L U cap y dy : ℝ}
    (hL : 0 < L) (hLU : L ≤ U) (hcap : 0 < cap) (hdy : 0 ≤ dy) :
    cap * (expPostedPrice L U cap (y - dy) - expPostedPrice L U cap y) ≥
      -Real.log (6 * U / L) * expPostedPrice L U cap y * dy := by
  rcases hdy.eq_or_lt with rfl | hdy_pos
  · simp
  have hr : 0 < 6 * U / L := zero_lt_one.trans (six_mul_div_gt_one hL hLU)
  have hp : 0 < expPostedPrice L U cap y := expPostedPrice_pos hL hLU cap y
  have hlog : 0 < Real.log (6 * U / L) := log_six_mul_div_pos hL hLU
  have harg : Real.log (6 * U / L) * (-dy / cap) ≠ 0 := by
    have hdiv : -dy / cap < 0 := div_neg_of_neg_of_pos (neg_lt_zero.2 hdy_pos) hcap
    exact (mul_neg_of_pos_of_neg hlog hdiv).ne
  have hexp : 1 + Real.log (6 * U / L) * (-dy / cap) ≤
      Real.exp (Real.log (6 * U / L) * (-dy / cap)) := by
    linarith [Real.add_one_lt_exp harg]
  rw [← Real.rpow_def_of_pos hr] at hexp
  have hid : expPostedPrice L U cap (y - dy) - expPostedPrice L U cap y =
      expPostedPrice L U cap y * ((6 * U / L) ^ (-dy / cap) - 1) := by
    rw [expPostedPrice_def, expPostedPrice_def, sub_div, sub_eq_add_neg (y / cap),
      Real.rpow_add hr, ← neg_div]
    ring
  have hlhs : cap * (expPostedPrice L U cap (y - dy) - expPostedPrice L U cap y) =
      (cap * expPostedPrice L U cap y) * ((6 * U / L) ^ (-dy / cap) - 1) := by
    rw [hid]
    ring
  have hrhs : -Real.log (6 * U / L) * expPostedPrice L U cap y * dy =
      (cap * expPostedPrice L U cap y) * (Real.log (6 * U / L) * (-dy / cap)) := by
    field_simp [hcap.ne']
  rw [ge_iff_le, hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_pos hcap hp).le

end DiscreteStepFactor

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Concrete positive witness for `Optimization.HasDiffAllocPayment` with `L = 1`, `U = 2`,
`cap = 3`, `y = 3`, `dy = 1`, and `α = Real.log 12`, where `expPostedPrice 1 2 3 3 = 2`. -/
theorem hasDiffAllocPayment_expPostedPrice_witness :
    expPostedPrice 1 2 3 3 = 2 ∧
      HasDiffAllocPayment (expPostedPrice 1 2 3) (fun _ ↦ 0) (fun _ ↦ 3)
        (Real.log 12) 3 1 := by
  refine ⟨?_, ?_⟩
  · simpa using expPostedPrice_cap (L := 1) (U := 2) (cap := 3)
      (by norm_num) (by norm_num) (by norm_num)
  · have hiff := hasDiffAllocPayment_expPostedPrice_iff
      (L := 1) (U := 2) (cap := 3) (α := Real.log 12) (y := 3) (dy := 1)
      (f' := fun _ ↦ 0) (fStar' := fun _ ↦ 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Real.log_pos (by norm_num)) rfl rfl
    exact hiff.2 (by rw [show (6 : ℝ) * 2 / 1 = 12 by norm_num])

/-- Concrete positive witness for `Optimization.HasCoupledDiffAllocPayment` with heterogeneous
parameters `L₁ = 1, U₁ = 2, cap₁ = 3` and `L₂ = 2, U₂ = 4, cap₂ = 5` sharing ratio `U / L = 2`. -/
theorem hasCoupledDiffAllocPayment_expPostedPrice_witness :
    HasCoupledDiffAllocPayment (expPostedPrice 1 2 3) (fun _ ↦ 0) (fun _ ↦ 3)
      (expPostedPrice 2 4 5) (fun _ ↦ 0) (fun _ ↦ 5) (Real.log 12) 1 (-1) 2 (-2) := by
  have h := hasCoupledDiffAllocPayment_expPostedPrice_of_eq_log
    (L₁ := 1) (U₁ := 2) (cap₁ := 3) (L₂ := 2) (U₂ := 4) (cap₂ := 5)
    (fa' := fun _ ↦ 0) (faStar' := fun _ ↦ 3) (fb' := fun _ ↦ 0) (fbStar' := fun _ ↦ 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 1 2 rfl rfl rfl rfl
  rw [show (6 : ℝ) * 2 / 1 = 12 by norm_num] at h
  exact h

/-- Sharpness theorem: whenever `(pa ya - pb (-ya)) * dya < 0` and `Real.log (6 * U₁ / L₁) < α`,
`HasCoupledDiffAllocPayment` fails. -/
theorem not_hasCoupledDiffAllocPayment_of_neg_gt_log
    {L₁ U₁ cap₁ L₂ U₂ cap₂ α ya dya : ℝ} {fa' faStar' fb' fbStar' : ℝ → ℝ}
    (hL₁ : 0 < L₁) (hLU₁ : L₁ ≤ U₁) (hcap₁ : 0 < cap₁)
    (hL₂ : 0 < L₂) (hLU₂ : L₂ ≤ U₂) (hcap₂ : 0 < cap₂)
    (hratio : U₁ / L₁ = U₂ / L₂) (hgt : Real.log (6 * U₁ / L₁) < α)
    (hfa' : fa' ya = 0) (hfb' : fb' (-ya) = 0)
    (hfaStar' : faStar' (expPostedPrice L₁ U₁ cap₁ ya) = cap₁)
    (hfbStar' : fbStar' (expPostedPrice L₂ U₂ cap₂ (-ya)) = cap₂)
    (hneg : (expPostedPrice L₁ U₁ cap₁ ya - expPostedPrice L₂ U₂ cap₂ (-ya)) * dya < 0) :
    ¬ HasCoupledDiffAllocPayment (expPostedPrice L₁ U₁ cap₁) fa' faStar'
        (expPostedPrice L₂ U₂ cap₂) fb' fbStar' α ya (-ya) dya (-dya) := by
  have hα : 0 < α := (log_six_mul_div_pos hL₁ hLU₁).trans hgt
  rw [hasCoupledDiffAllocPayment_expPostedPrice_of_neg_iff hL₁ hLU₁ hcap₁ hL₂ hLU₂ hcap₂
    hratio hα hfa' hfb' hfaStar' hfbStar' hneg]
  exact not_le_of_gt hgt

/-- Concrete sharpness witness showing failure of `HasCoupledDiffAllocPayment` when
`(pa 0 - pb 0) * 1 = -1 / 6 < 0` and `α = Real.log 12 + 1 > Real.log 12`. -/
theorem not_hasCoupledDiffAllocPayment_neg_witness :
    ¬ HasCoupledDiffAllocPayment (expPostedPrice 1 2 3) (fun _ ↦ 0) (fun _ ↦ 3)
        (expPostedPrice 2 4 5) (fun _ ↦ 0) (fun _ ↦ 5) (Real.log 12 + 1) 0 0 1 (-1) := by
  have hpa0 : expPostedPrice 1 2 3 0 = 1 / 6 :=
    expPostedPrice_zero (by norm_num) (by norm_num) (by norm_num)
  have hpb0 : expPostedPrice 2 4 5 0 = 1 / 3 := by
    rw [expPostedPrice_zero (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hneg : (expPostedPrice 1 2 3 0 - expPostedPrice 2 4 5 (-0)) * 1 < 0 := by
    rw [neg_zero, hpa0, hpb0]
    norm_num
  have hgt : Real.log (6 * 2 / 1) < Real.log 12 + 1 := by
    rw [show (6 : ℝ) * 2 / 1 = 12 by norm_num]
    linarith
  simpa only [neg_zero] using not_hasCoupledDiffAllocPayment_of_neg_gt_log
    (L₁ := 1) (U₁ := 2) (cap₁ := 3) (L₂ := 2) (U₂ := 4) (cap₂ := 5)
    (α := Real.log 12 + 1) (ya := 0) (dya := 1)
    (fa' := fun _ ↦ 0) (faStar' := fun _ ↦ 3) (fb' := fun _ ↦ 0) (fbStar' := fun _ ↦ 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hgt rfl rfl rfl rfl hneg

/-- Concrete witness for the strict discrete exponential pricing gap: at `L = 1`, `U = 2`,
`cap = 1`, `y = 0`, `dy = 1`, we have `Real.log 12 < expStepFactor 12 1 = 11` and a strict
excess of discrete price increase over the logarithmic rate. -/
theorem expPostedPrice_strict_discrete_gap_witness :
    expStepFactor 12 1 = 11 ∧ Real.log 12 < expStepFactor 12 1 ∧
      expPostedPrice 1 2 1 0 * 1 <
        (1 / Real.log 12) * 1 * (expPostedPrice 1 2 1 (0 + 1) - expPostedPrice 1 2 1 0) := by
  refine ⟨by rw [expStepFactor_def]; norm_num, log_lt_expStepFactor (by norm_num) (by norm_num), ?_⟩
  have h := expPostedPrice_discrete_diff_gt_log
    (L := 1) (U := 2) (cap := 1) (y := 0) (dy := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (6 : ℝ) * 2 / 1 = 12 by norm_num] at h
  exact h

/-- Sharpness witness distinguishing `nonnegFenchelConjugate` from `TauCeti.fenchelConjugate` at
negative dual price `p = -1` on `boxIndicator (-2) 3`. -/
theorem nonnegFenchelConjugate_boxIndicator_neg_price_witness :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (boxIndicator (-2) 3) (-1) = (2 : EReal) ∧
      nonnegFenchelConjugate (boxIndicator (-2) 3) (-1) = (0 : EReal) := by
  refine ⟨?_, ?_⟩
  · have h := fenchelConjugate_boxIndicator_of_nonpos
      (a := -2) (b := 3) (p := -1) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  · refine le_antisymm ?_ ?_
    · refine nonnegFenchelConjugate_le fun y hy ↦ ?_
      by_cases hym : y ∈ Set.Icc (-2 : ℝ) 3
      · rw [boxIndicator_of_mem hym, sub_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        linarith
      · rw [boxIndicator_of_notMem hym, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
        exact bot_le
    · have hsub := le_nonnegFenchelConjugate (boxIndicator (-2) 3) (y := 0) le_rfl (-1)
      have hmem : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 3 := by norm_num
      rwa [boxIndicator_of_mem hmem, zero_mul, sub_zero] at hsub

end Witnesses

end Optimization

end

end
