module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Order.Real

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete Birth--Death Stein Equations, Mills Ratios, and Brown--Xia Increment Bounds

Foundational Stein-method theory under standard Lean axioms on `ℕ` for unit-death birth--death
distributions `π : ℕ → ℝ`
with birth rates `b : ℕ → ℝ` satisfying detailed balance `b k * π k = (k + 1) * π (k + 1)`:

1. **Unit-death birth--death Stein operator & detailed balance**: `birthDeathSteinOp`,
   `IsBirthDeathDetailedBalance`, contiguous support propagation, birth-rate nonnegativity and
   positivity equivalence, and summability of bounded functions against `π`.
2. **Cumulative tails & discrete Mills ratios**: `discreteLowerTail` (`F_{k-1}`),
   `discreteUpperTail` (`Q_k`), tail complement and boundary-vanishing identities,
   `discreteLowerMills` (`M_k^-`), `discreteUpperMills` (`M_k^+`), and the interior Stein
   recurrences `b k * M_{k+1}^- - k * M_k^- = 1` and `b k * M_{k+1}^+ - k * M_k^+ = -1`.
3. **Canonical Stein solution, Stein equation & exact pointwise envelope**: `birthDeathSteinSol`,
   `birthDeathSteinSetSol`, exact Stein equation `birthDeathSteinOp b (birthDeathSteinSol π h) k =
   h k - ∑' j, h j * π j` on the support (including `k = 0` and finite-support upper boundaries),
   pointwise envelope `birthDeathEnvelope` (`H_k`), attainment by indicator and `[0, 1]`-valued
   test functions, global Stein factor `birthDeathSteinFactor` (`C_0(π)`), supremum interchange,
   and attainment of `C_0(π)` when `H_k → 0`.
4. **Brown--Xia first-increment characterization & condition (C4)**: equivalence between discrete
   Mills-ratio monotonicity (`M_{k+1}^- ≥ M_k^-` and `M_{k+1}^+ ≤ M_k^+`) and tail-ratio bounds
   (`F_k / F_{k-1} ≥ b k / k ≥ Q_{k+1} / Q_k`), exact supremum formula `F_{k-1} / k + Q_{k+1} / b k`
   for `sup_A |g_A(k + 1) - g_A(k)|`, Brown--Xia sufficient condition `b (j + 1) - b j ≤ 1`,
   and canonical Poisson, geometric, and finite-support witnesses.

## Main declarations

* `ProbabilityTheory.birthDeathSteinOp`, `ProbabilityTheory.IsBirthDeathDetailedBalance`:
  unit-death birth--death Stein difference operator and detailed-balance class.
* `ProbabilityTheory.discreteLowerTail`, `ProbabilityTheory.discreteUpperTail`,
  `ProbabilityTheory.discreteLowerMills`, `ProbabilityTheory.discreteUpperMills`,
  `ProbabilityTheory.birth_mul_lowerMills_succ_sub`,
  `ProbabilityTheory.birth_mul_upperMills_succ_sub`, `ProbabilityTheory.lowerMills_succ_eq`,
  `ProbabilityTheory.upperMills_succ_eq`: cumulative tails, discrete Mills ratios, and Stein
  recurrences.
* `ProbabilityTheory.birthDeathSteinSol`, `ProbabilityTheory.birthDeathSteinSetSol`,
  `ProbabilityTheory.birthDeathSteinOp_birthDeathSteinSol`,
  `ProbabilityTheory.birthDeathEnvelope`, `ProbabilityTheory.birthDeathEnvelope_eq_mills`,
  `ProbabilityTheory.abs_birthDeathSteinSol_le_envelope`,
  `ProbabilityTheory.iSup_abs_birthDeathSteinSetSol_eq_envelope`,
  `ProbabilityTheory.iSup_abs_birthDeathSteinSol_unit_eq_envelope`,
  `ProbabilityTheory.birthDeathSteinFactor`,
  `ProbabilityTheory.birthDeathSteinFactor_eq_iSup_setSol`,
  `ProbabilityTheory.exists_max_birthDeathEnvelope_of_tendsto_zero`: canonical Stein solution,
  exact Stein equation, pointwise envelope, and global Stein factor.
* `ProbabilityTheory.brownXia_mills_iff_ratio`, `ProbabilityTheory.brownXia_increment_eq`,
  `ProbabilityTheory.brownXia_of_birth_diff_le_one`,
  `ProbabilityTheory.geometricBirthDeathDetailedBalance`,
  `ProbabilityTheory.fourState_increment_and_shifted_counterexample`: Brown--Xia first-increment
  characterization, birth-increment sufficient condition, and canonical benchmark witnesses.

## References

* Peter Eichelsbacher, *Stein Solution Factors via Mills Ratios: Affine Birth Rates and
  Symmetric Potential Distributions*, arXiv:2609.25380 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Unit-Death Birth--Death Stein Operator and Detailed Balance -/

section OperatorAndDetailedBalance

/-- The unit-death birth--death Stein difference operator on `ℕ`:
`(birthDeathSteinOp b g) k = b k * g (k + 1) - k * g k`. -/
def birthDeathSteinOp (b : ℕ → ℝ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  b k * g (k + 1) - (k : ℝ) * g k

/-- Definitional equation for `birthDeathSteinOp`. -/
theorem birthDeathSteinOp_def (b g : ℕ → ℝ) :
    birthDeathSteinOp b g = fun k ↦ b k * g (k + 1) - (k : ℝ) * g k := by rfl

/-- Pointwise evaluation of `birthDeathSteinOp b g` at `k : ℕ`. -/
@[simp, grind =] theorem birthDeathSteinOp_apply (b g : ℕ → ℝ) (k : ℕ) :
    birthDeathSteinOp b g k = b k * g (k + 1) - (k : ℝ) * g k := by rfl

/-- `birthDeathSteinOp b` vanishes on the zero function. -/
@[simp] theorem birthDeathSteinOp_zero (b : ℕ → ℝ) : birthDeathSteinOp b 0 = 0 := by ext k; simp

/-- Additivity of `birthDeathSteinOp b` in the test function. -/
theorem birthDeathSteinOp_add (b g₁ g₂ : ℕ → ℝ) (k : ℕ) :
    birthDeathSteinOp b (g₁ + g₂) k = birthDeathSteinOp b g₁ k + birthDeathSteinOp b g₂ k := by
  simp only [birthDeathSteinOp_apply, Pi.add_apply]; ring

/-- Negation of the test function negates `birthDeathSteinOp b`. -/
theorem birthDeathSteinOp_neg (b g : ℕ → ℝ) (k : ℕ) :
    birthDeathSteinOp b (-g) k = -birthDeathSteinOp b g k := by
  simp only [birthDeathSteinOp_apply, Pi.neg_apply]; ring

/-- Subtraction in the test function for `birthDeathSteinOp b`. -/
theorem birthDeathSteinOp_sub (b g₁ g₂ : ℕ → ℝ) (k : ℕ) :
    birthDeathSteinOp b (g₁ - g₂) k = birthDeathSteinOp b g₁ k - birthDeathSteinOp b g₂ k := by
  simp only [birthDeathSteinOp_apply, Pi.sub_apply]; ring

/-- Scalar homogeneity of `birthDeathSteinOp b` in the test function. -/
theorem birthDeathSteinOp_const_mul (b : ℕ → ℝ) (c : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    birthDeathSteinOp b (fun n ↦ c * g n) k = c * birthDeathSteinOp b g k := by
  simp only [birthDeathSteinOp_apply]; ring

/-- Detailed-balance specification on `ℕ` for a probability mass function `π : ℕ → ℝ` and
birth rates `b : ℕ → ℝ` against unit death rates `d k = k`:
- `π 0 > 0`, `π k ≥ 0`, `∑' k, π k = 1`,
- contiguous support (`π (k + 1) ≠ 0 → π k ≠ 0`),
- detailed balance `b k * π k = (k + 1) * π (k + 1)`, and
- absorbing upper boundary `π (k + 1) = 0 → b k = 0`. -/
class IsBirthDeathDetailedBalance (π : ℕ → ℝ) (b : outParam (ℕ → ℝ)) : Prop where
  pi_zero_pos : 0 < π 0
  pi_nonneg : ∀ k : ℕ, 0 ≤ π k
  summable_pi : Summable π
  tsum_pi_eq_one : ∑' k : ℕ, π k = 1
  support_contiguous : ∀ k : ℕ, π (k + 1) ≠ 0 → π k ≠ 0
  detailed_balance : ∀ k : ℕ, b k * π k = (k + 1 : ℝ) * π (k + 1)
  birth_zero_of_succ_zero : ∀ k : ℕ, π (k + 1) = 0 → b k = 0

section DetailedBalanceProps

variable {π b : ℕ → ℝ} [IsBirthDeathDetailedBalance π b]
include π b

/-- Any state with nonzero mass has strictly positive mass. -/
theorem pi_pos_of_ne_zero {k : ℕ} (hk : π k ≠ 0) : 0 < π k :=
  lt_of_le_of_ne (IsBirthDeathDetailedBalance.pi_nonneg k) (Ne.symm hk)

/-- Contiguous support downward: if `j ≤ k` and `π k ≠ 0`, then `π j ≠ 0`. -/
theorem pi_ne_zero_of_le_of_ne_zero {j k : ℕ} (hjk : j ≤ k) (hk : π k ≠ 0) : π j ≠ 0 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjk
  subst hd
  induction d with
  | zero => simpa using hk
  | succ d ih =>
    exact ih (Nat.le_add_right j d)
      (IsBirthDeathDetailedBalance.support_contiguous (j + d) (by rwa [add_assoc]))

/-- Contiguous support positivity: if `j ≤ k` and `π k ≠ 0`, then `0 < π j`. -/
theorem pi_pos_of_le_of_ne_zero {j k : ℕ} (hjk : j ≤ k) (hk : π k ≠ 0) : 0 < π j :=
  pi_pos_of_ne_zero (b := b) (pi_ne_zero_of_le_of_ne_zero (b := b) hjk hk)

/-- Contiguous support vanishing upward: if `j ≤ k` and `π j = 0`, then `π k = 0`. -/
theorem pi_eq_zero_of_le_of_eq_zero {j k : ℕ} (hjk : j ≤ k) (hj : π j = 0) : π k = 0 := by
  by_contra hk
  exact pi_ne_zero_of_le_of_ne_zero (b := b) hjk hk hj

/-- Every state probability satisfies `π k ≤ 1`. -/
theorem pi_le_one (k : ℕ) : π k ≤ 1 := by
  calc π k = ∑ j ∈ ({k} : Finset ℕ), π j := by simp
    _ ≤ ∑' j : ℕ, π j :=
      (IsBirthDeathDetailedBalance.summable_pi (π := π)).sum_le_tsum {k}
        (fun j _ ↦ IsBirthDeathDetailedBalance.pi_nonneg j)
    _ = 1 := IsBirthDeathDetailedBalance.tsum_pi_eq_one

/-- All birth rates `b k` are nonnegative. -/
theorem birth_nonneg (k : ℕ) : 0 ≤ b k := by
  by_cases hk1 : π (k + 1) = 0
  · rw [IsBirthDeathDetailedBalance.birth_zero_of_succ_zero k hk1]
  · have hk0 : 0 < π k :=
      pi_pos_of_ne_zero (b := b) (IsBirthDeathDetailedBalance.support_contiguous k hk1)
    have hk1_pos : 0 < π (k + 1) := pi_pos_of_ne_zero (b := b) hk1
    have hdb : b k * π k = (k + 1 : ℝ) * π (k + 1) :=
      IsBirthDeathDetailedBalance.detailed_balance k
    nlinarith

/-- On the support (`π k ≠ 0`), `0 < b k ↔ π (k + 1) ≠ 0`. -/
theorem birth_pos_iff {k : ℕ} (hk : π k ≠ 0) : 0 < b k ↔ π (k + 1) ≠ 0 := by
  constructor
  · intro hb hk1
    rw [IsBirthDeathDetailedBalance.birth_zero_of_succ_zero k hk1] at hb
    exact lt_irrefl 0 hb
  · intro hk1
    have hk0 : 0 < π k := pi_pos_of_ne_zero (b := b) hk
    have hk1_pos : 0 < π (k + 1) := pi_pos_of_ne_zero (b := b) hk1
    have hdb : b k * π k = (k + 1 : ℝ) * π (k + 1) :=
      IsBirthDeathDetailedBalance.detailed_balance k
    nlinarith

/-- Explicit ratio formula `b k = (k + 1) * π (k + 1) / π k` when `π k ≠ 0`. -/
theorem birth_eq_div {k : ℕ} (hk : π k ≠ 0) :
    b k = (k + 1 : ℝ) * π (k + 1) / π k := by
  rw [eq_div_iff hk]
  exact IsBirthDeathDetailedBalance.detailed_balance k

/-- Any bounded function `h : ℕ → ℝ` is summable against `π`. -/
theorem summable_mul_pi_of_bounded {h : ℕ → ℝ} (hb : ∃ B, ∀ j, |h j| ≤ B) :
    Summable (fun j ↦ h j * π j) := by
  obtain ⟨B, hB⟩ := hb
  refine Summable.of_abs ?_
  refine Summable.of_nonneg_of_le (fun j ↦ abs_nonneg _) (fun j ↦ ?_)
    ((IsBirthDeathDetailedBalance.summable_pi (π := π)).mul_left B)
  rw [abs_mul, abs_of_nonneg (IsBirthDeathDetailedBalance.pi_nonneg (π := π) j)]
  exact mul_le_mul_of_nonneg_right (hB j) (IsBirthDeathDetailedBalance.pi_nonneg (π := π) j)

/-- Shifted stationary weights `j ↦ π (k + j)` are summable. -/
theorem summable_pi_shift (k : ℕ) : Summable (fun j ↦ π (k + j)) := by
  simpa [add_comm] using
    (summable_nat_add_iff k).mpr (IsBirthDeathDetailedBalance.summable_pi (π := π))

private lemma summable_mul_pi_shift_of_bounded {h : ℕ → ℝ} (hb : ∃ B, ∀ j, |h j| ≤ B) (k : ℕ) :
    Summable (fun j ↦ h (k + j) * π (k + j)) := by
  simpa [add_comm] using (summable_nat_add_iff k).mpr (summable_mul_pi_of_bounded (b := b) hb)

end DetailedBalanceProps

end OperatorAndDetailedBalance

/-! ### 2. Cumulative Tails and Discrete Mills Ratios -/

section TailsAndMills

/-- The discrete lower cumulative tail `F_{k-1} = ∑ j ∈ Finset.range k, π j`. -/
def discreteLowerTail (π : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, π j

/-- The discrete upper cumulative tail `Q_k = ∑' j : ℕ, π (k + j)`. -/
def discreteUpperTail (π : ℕ → ℝ) (k : ℕ) : ℝ := ∑' j : ℕ, π (k + j)

/-- Definitional equation for `discreteLowerTail`. -/
theorem discreteLowerTail_def (π : ℕ → ℝ) :
    discreteLowerTail π = fun k ↦ ∑ j ∈ Finset.range k, π j := by rfl

/-- Pointwise evaluation of `discreteLowerTail π k`. -/
@[simp, grind =] theorem discreteLowerTail_apply (π : ℕ → ℝ) (k : ℕ) :
    discreteLowerTail π k = ∑ j ∈ Finset.range k, π j := by rfl

/-- Definitional equation for `discreteUpperTail`. -/
theorem discreteUpperTail_def (π : ℕ → ℝ) :
    discreteUpperTail π = fun k ↦ ∑' j : ℕ, π (k + j) := by rfl

/-- Pointwise evaluation of `discreteUpperTail π k`. -/
@[simp, grind =] theorem discreteUpperTail_apply (π : ℕ → ℝ) (k : ℕ) :
    discreteUpperTail π k = ∑' j : ℕ, π (k + j) := by rfl

/-- At `k = 0`, `discreteLowerTail π 0 = 0`. -/
theorem discreteLowerTail_zero (π : ℕ → ℝ) : discreteLowerTail π 0 = 0 := by simp

/-- Step recurrence `discreteLowerTail π (k + 1) = discreteLowerTail π k + π k`. -/
theorem discreteLowerTail_succ (π : ℕ → ℝ) (k : ℕ) :
    discreteLowerTail π (k + 1) = discreteLowerTail π k + π k := by
  simp [Finset.sum_range_succ]

section TailProps

variable {π b : ℕ → ℝ} [IsBirthDeathDetailedBalance π b]
include π b

/-- Monotonicity of `discreteLowerTail π`. -/
theorem discreteLowerTail_mono {j k : ℕ} (hjk : j ≤ k) :
    discreteLowerTail π j ≤ discreteLowerTail π k := by
  simp only [discreteLowerTail_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk)
    (fun i _ _ ↦ IsBirthDeathDetailedBalance.pi_nonneg i)

/-- At `k = 0`, `discreteUpperTail π 0 = 1`. -/
theorem discreteUpperTail_zero : discreteUpperTail π 0 = 1 := by
  simpa [discreteUpperTail_apply] using IsBirthDeathDetailedBalance.tsum_pi_eq_one (π := π)

/-- Step recurrence `discreteUpperTail π k = π k + discreteUpperTail π (k + 1)`. -/
theorem discreteUpperTail_eq_succ_add (k : ℕ) :
    discreteUpperTail π k = π k + discreteUpperTail π (k + 1) := by
  rw [discreteUpperTail_apply, (summable_pi_shift (b := b) k).tsum_eq_zero_add, add_zero,
    discreteUpperTail_apply]
  congr 1; exact tsum_congr fun j ↦ by rw [add_assoc, add_comm 1 j]

/-- Tail complement identity `discreteLowerTail π k + discreteUpperTail π k = 1`. -/
theorem discreteLowerTail_add_discreteUpperTail (k : ℕ) :
    discreteLowerTail π k + discreteUpperTail π k = 1 := by
  rw [discreteLowerTail_apply, discreteUpperTail_apply,
    ← IsBirthDeathDetailedBalance.tsum_pi_eq_one (π := π)]
  have h := (IsBirthDeathDetailedBalance.summable_pi (π := π)).sum_add_tsum_nat_add k
  simpa [add_comm] using h

/-- Nonnegativity of `discreteLowerTail π k`. -/
theorem discreteLowerTail_nonneg (k : ℕ) : 0 ≤ discreteLowerTail π k := by
  rw [discreteLowerTail_apply]
  exact Finset.sum_nonneg fun j _ ↦ IsBirthDeathDetailedBalance.pi_nonneg j

/-- Nonnegativity of `discreteUpperTail π k`. -/
theorem discreteUpperTail_nonneg (k : ℕ) : 0 ≤ discreteUpperTail π k := by
  rw [discreteUpperTail_apply]
  exact tsum_nonneg fun j ↦ IsBirthDeathDetailedBalance.pi_nonneg (k + j)

/-- Upper bound `discreteLowerTail π k ≤ 1`. -/
theorem discreteLowerTail_le_one (k : ℕ) : discreteLowerTail π k ≤ 1 := by
  linarith [discreteLowerTail_add_discreteUpperTail (π := π) (b := b) k,
    discreteUpperTail_nonneg (π := π) (b := b) k]

/-- Upper bound `discreteUpperTail π k ≤ 1`. -/
theorem discreteUpperTail_le_one (k : ℕ) : discreteUpperTail π k ≤ 1 := by
  linarith [discreteLowerTail_add_discreteUpperTail (π := π) (b := b) k,
    discreteLowerTail_nonneg (π := π) (b := b) k]

/-- Strict positivity of `discreteLowerTail π k` for `1 ≤ k`. -/
theorem discreteLowerTail_pos {k : ℕ} (hk : 1 ≤ k) : 0 < discreteLowerTail π k := by
  calc (0 : ℝ) < π 0 := IsBirthDeathDetailedBalance.pi_zero_pos
    _ = ∑ j ∈ ({0} : Finset ℕ), π j := by simp
    _ ≤ ∑ j ∈ Finset.range k, π j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hk))
        (fun j _ _ ↦ IsBirthDeathDetailedBalance.pi_nonneg j)
    _ = discreteLowerTail π k := rfl

/-- Strict positivity of `discreteUpperTail π k` when `π k ≠ 0`. -/
theorem discreteUpperTail_pos_of_ne_zero {k : ℕ} (hk : π k ≠ 0) : 0 < discreteUpperTail π k := by
  rw [discreteUpperTail_eq_succ_add (b := b)]
  linarith [pi_pos_of_ne_zero (b := b) hk,
    discreteUpperTail_nonneg (π := π) (b := b) (k + 1)]

/-- Vanishing of `discreteUpperTail π k` when `π k = 0` (by contiguous support). -/
theorem discreteUpperTail_eq_zero_of_pi_eq_zero {k : ℕ} (hk : π k = 0) :
    discreteUpperTail π k = 0 := by
  rw [discreteUpperTail_apply]
  simp [pi_eq_zero_of_le_of_eq_zero (b := b) (Nat.le_add_right k _) hk]

end TailProps

/-- The discrete lower Mills ratio `M_k^- = F_{k-1} / (k * π k)`. -/
def discreteLowerMills (π : ℕ → ℝ) (k : ℕ) : ℝ := discreteLowerTail π k / ((k : ℝ) * π k)

/-- The discrete upper Mills ratio `M_k^+ = Q_k / (k * π k)`. -/
def discreteUpperMills (π : ℕ → ℝ) (k : ℕ) : ℝ := discreteUpperTail π k / ((k : ℝ) * π k)

/-- Definitional equation for `discreteLowerMills`. -/
theorem discreteLowerMills_def (π : ℕ → ℝ) :
    discreteLowerMills π = fun k ↦ discreteLowerTail π k / ((k : ℝ) * π k) := by rfl

/-- Pointwise evaluation of `discreteLowerMills π k`. -/
@[simp, grind =] theorem discreteLowerMills_apply (π : ℕ → ℝ) (k : ℕ) :
    discreteLowerMills π k = discreteLowerTail π k / ((k : ℝ) * π k) := by rfl

/-- Definitional equation for `discreteUpperMills`. -/
theorem discreteUpperMills_def (π : ℕ → ℝ) :
    discreteUpperMills π = fun k ↦ discreteUpperTail π k / ((k : ℝ) * π k) := by rfl

/-- Pointwise evaluation of `discreteUpperMills π k`. -/
@[simp, grind =] theorem discreteUpperMills_apply (π : ℕ → ℝ) (k : ℕ) :
    discreteUpperMills π k = discreteUpperTail π k / ((k : ℝ) * π k) := by rfl

/-- At `k = 0`, `discreteLowerMills π 0 = 0`. -/
theorem discreteLowerMills_zero (π : ℕ → ℝ) : discreteLowerMills π 0 = 0 := by simp

/-- At `k = 0`, `discreteUpperMills π 0 = 0`. -/
theorem discreteUpperMills_zero (π : ℕ → ℝ) : discreteUpperMills π 0 = 0 := by simp

section MillsProps

variable {π b : ℕ → ℝ} [IsBirthDeathDetailedBalance π b]
include π b

/-- Nonnegativity of `discreteLowerMills π k`. -/
theorem discreteLowerMills_nonneg (k : ℕ) : 0 ≤ discreteLowerMills π k := by
  rw [discreteLowerMills_apply]
  exact div_nonneg (discreteLowerTail_nonneg (b := b) k)
    (mul_nonneg (Nat.cast_nonneg k) (IsBirthDeathDetailedBalance.pi_nonneg k))

/-- Nonnegativity of `discreteUpperMills π k`. -/
theorem discreteUpperMills_nonneg (k : ℕ) : 0 ≤ discreteUpperMills π k := by
  rw [discreteUpperMills_apply]
  exact div_nonneg (discreteUpperTail_nonneg (b := b) k)
    (mul_nonneg (Nat.cast_nonneg k) (IsBirthDeathDetailedBalance.pi_nonneg k))

/-- Strict positivity of `discreteLowerMills π k` on the positive support (`1 ≤ k`, `π k ≠ 0`). -/
theorem discreteLowerMills_pos {k : ℕ} (hk : 1 ≤ k) (hπ : π k ≠ 0) :
    0 < discreteLowerMills π k := by
  rw [discreteLowerMills_apply]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact div_pos (discreteLowerTail_pos (b := b) hk)
    (mul_pos hk_pos (pi_pos_of_ne_zero (b := b) hπ))

/-- Strict positivity of `discreteUpperMills π k` on the positive support (`1 ≤ k`, `π k ≠ 0`). -/
theorem discreteUpperMills_pos {k : ℕ} (hk : 1 ≤ k) (hπ : π k ≠ 0) :
    0 < discreteUpperMills π k := by
  rw [discreteUpperMills_apply]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact div_pos (discreteUpperTail_pos_of_ne_zero (b := b) hπ)
    (mul_pos hk_pos (pi_pos_of_ne_zero (b := b) hπ))

/-- Interior Stein recurrence for lower Mills ratios:
`b k * discreteLowerMills π (k + 1) - k * discreteLowerMills π k = 1`. -/
theorem birth_mul_lowerMills_succ_sub {k : ℕ} (hk : 1 ≤ k) (hπ : π (k + 1) ≠ 0) :
    b k * discreteLowerMills π (k + 1) - (k : ℝ) * discreteLowerMills π k = 1 := by
  have hk0 : 0 < π k := pi_pos_of_le_of_ne_zero (b := b) (Nat.le_succ k) hπ
  have hb : 0 < b k := (birth_pos_iff hk0.ne').mpr hπ
  have hdb : ((k + 1 : ℕ) : ℝ) * π (k + 1) = b k * π k := by
    push_cast; exact (IsBirthDeathDetailedBalance.detailed_balance k).symm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [discreteLowerMills_apply, discreteLowerMills_apply, hdb, discreteLowerTail_succ]
  field_simp; ring

/-- Interior Stein recurrence for upper Mills ratios:
`b k * discreteUpperMills π (k + 1) - k * discreteUpperMills π k = -1`. -/
theorem birth_mul_upperMills_succ_sub {k : ℕ} (hk : 1 ≤ k) (hπ : π (k + 1) ≠ 0) :
    b k * discreteUpperMills π (k + 1) - (k : ℝ) * discreteUpperMills π k = -1 := by
  have hk0 : 0 < π k := pi_pos_of_le_of_ne_zero (b := b) (Nat.le_succ k) hπ
  have hb : 0 < b k := (birth_pos_iff hk0.ne').mpr hπ
  have hdb : ((k + 1 : ℕ) : ℝ) * π (k + 1) = b k * π k := by
    push_cast; exact (IsBirthDeathDetailedBalance.detailed_balance k).symm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [discreteUpperMills_apply, discreteUpperMills_apply, hdb,
    discreteUpperTail_eq_succ_add (b := b) k]
  field_simp; ring

/-- Forward recurrence for `discreteLowerMills π (k + 1)` at interior points. -/
theorem lowerMills_succ_eq {k : ℕ} (hk : 1 ≤ k) (hπ : π (k + 1) ≠ 0) :
    discreteLowerMills π (k + 1) = ((k : ℝ) * discreteLowerMills π k + 1) / b k := by
  have hk0 : 0 < π k := pi_pos_of_le_of_ne_zero (b := b) (Nat.le_succ k) hπ
  have hb : 0 < b k := (birth_pos_iff hk0.ne').mpr hπ
  rw [eq_div_iff hb.ne', mul_comm _ (b k)]
  linarith [birth_mul_lowerMills_succ_sub (b := b) hk hπ]

/-- Forward recurrence for `discreteUpperMills π (k + 1)` at interior points. -/
theorem upperMills_succ_eq {k : ℕ} (hk : 1 ≤ k) (hπ : π (k + 1) ≠ 0) :
    discreteUpperMills π (k + 1) = ((k : ℝ) * discreteUpperMills π k - 1) / b k := by
  have hk0 : 0 < π k := pi_pos_of_le_of_ne_zero (b := b) (Nat.le_succ k) hπ
  have hb : 0 < b k := (birth_pos_iff hk0.ne').mpr hπ
  rw [eq_div_iff hb.ne', mul_comm _ (b k)]
  linarith [birth_mul_upperMills_succ_sub (b := b) hk hπ]

end MillsProps

end TailsAndMills

/-! ### 3. Canonical Stein Solution, Stein Equation, and Exact Pointwise Envelope -/

section SteinSolutionAndEnvelope

/-- Canonical birth--death Stein solution `g_h : ℕ → ℝ` normalized by `g_h 0 = 0` and
`g_h (k + 1) = M_{k+1}^+ ∑_{j ≤ k} h j * π j - M_{k+1}^- ∑_{j ≥ k+1} h j * π j`. -/
def birthDeathSteinSol (π : ℕ → ℝ) (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    discreteUpperMills π (k + 1) * (∑ j ∈ Finset.range (k + 1), h j * π j) -
      discreteLowerMills π (k + 1) * (∑' j : ℕ, h (k + 1 + j) * π (k + 1 + j))

/-- Definitional equation for `birthDeathSteinSol`. -/
theorem birthDeathSteinSol_def (π h : ℕ → ℝ) (n : ℕ) :
    birthDeathSteinSol π h n = match n with
      | 0 => 0
      | k + 1 =>
        discreteUpperMills π (k + 1) * (∑ j ∈ Finset.range (k + 1), h j * π j) -
          discreteLowerMills π (k + 1) * (∑' j : ℕ, h (k + 1 + j) * π (k + 1 + j)) := by
  cases n <;> rfl

/-- Normalization `birthDeathSteinSol π h 0 = 0`. -/
@[simp, grind =] theorem birthDeathSteinSol_zero (π h : ℕ → ℝ) :
    birthDeathSteinSol π h 0 = 0 := by rfl

/-- Explicit successor evaluation of `birthDeathSteinSol π h (k + 1)`. -/
theorem birthDeathSteinSol_succ (π h : ℕ → ℝ) (k : ℕ) :
    birthDeathSteinSol π h (k + 1) =
      discreteUpperMills π (k + 1) * (∑ j ∈ Finset.range (k + 1), h j * π j) -
        discreteLowerMills π (k + 1) * (∑' j : ℕ, h (k + 1 + j) * π (k + 1 + j)) := by rfl

/-- Scalar homogeneity of `birthDeathSteinSol π` in the test function. -/
theorem birthDeathSteinSol_const_mul (π : ℕ → ℝ) (c : ℝ) (h : ℕ → ℝ) (k : ℕ) :
    birthDeathSteinSol π (fun j ↦ c * h j) k = c * birthDeathSteinSol π h k := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [birthDeathSteinSol_succ]
    have h1 : ∑ j ∈ Finset.range (k + 1), (c * h j) * π j =
        c * ∑ j ∈ Finset.range (k + 1), h j * π j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have h2 : ∑' j : ℕ, (c * h (k + 1 + j)) * π (k + 1 + j) =
        c * ∑' j : ℕ, h (k + 1 + j) * π (k + 1 + j) := by
      rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_; ring
    rw [h1, h2]; ring

/-- Negating the test function negates `birthDeathSteinSol π`. -/
theorem birthDeathSteinSol_neg (π h : ℕ → ℝ) (k : ℕ) :
    birthDeathSteinSol π (fun j ↦ -h j) k = -birthDeathSteinSol π h k := by
  simpa [neg_one_mul] using birthDeathSteinSol_const_mul π (-1) h k

/-- The canonical birth--death Stein solution vanishes on constant functions. -/
@[simp] theorem birthDeathSteinSol_const (π : ℕ → ℝ) (c : ℝ) (k : ℕ) :
    birthDeathSteinSol π (fun _ ↦ c) k = 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [birthDeathSteinSol_succ]
    have h1 : ∑ j ∈ Finset.range (k + 1), c * π j = c * discreteLowerTail π (k + 1) := by
      rw [discreteLowerTail_apply, Finset.mul_sum]
    have h2 : ∑' j : ℕ, c * π (k + 1 + j) = c * discreteUpperTail π (k + 1) := by
      rw [discreteUpperTail_apply, tsum_mul_left]
    rw [h1, h2, discreteUpperMills_apply, discreteLowerMills_apply]
    ring

/-- The indicator birth--death Stein solution `g_A := g_{1_A}` for `A : Set ℕ`. -/
def birthDeathSteinSetSol (π : ℕ → ℝ) (A : Set ℕ) : ℕ → ℝ :=
  birthDeathSteinSol π (A.indicator fun _ ↦ (1 : ℝ))

/-- Definitional equation for `birthDeathSteinSetSol`. -/
theorem birthDeathSteinSetSol_def (π : ℕ → ℝ) (A : Set ℕ) :
    birthDeathSteinSetSol π A = birthDeathSteinSol π (A.indicator fun _ ↦ (1 : ℝ)) := by rfl

/-- Pointwise evaluation of `birthDeathSteinSetSol π A k`. -/
@[simp, grind =] theorem birthDeathSteinSetSol_apply (π : ℕ → ℝ) (A : Set ℕ) (k : ℕ) :
    birthDeathSteinSetSol π A k =
      birthDeathSteinSol π (A.indicator fun _ ↦ (1 : ℝ)) k := by rfl

/-- At `k = 0`, `birthDeathSteinSetSol π A 0 = 0`. -/
theorem birthDeathSteinSetSol_zero (π : ℕ → ℝ) (A : Set ℕ) :
    birthDeathSteinSetSol π A 0 = 0 := by rfl

/-- The indicator birth--death Stein solution for `∅` vanishes identically. -/
@[simp] theorem birthDeathSteinSetSol_empty (π : ℕ → ℝ) :
    birthDeathSteinSetSol π ∅ = 0 := by
  ext k
  cases k <;> simp [birthDeathSteinSetSol, birthDeathSteinSol]

/-- The indicator birth--death Stein solution for `Set.univ` vanishes identically. -/
@[simp] theorem birthDeathSteinSetSol_univ (π : ℕ → ℝ) :
    birthDeathSteinSetSol π Set.univ = 0 := by
  ext k
  simp [birthDeathSteinSetSol]

private lemma birthDeathSteinSol_succ_eq_centered {π b : ℕ → ℝ} [IsBirthDeathDetailedBalance π b]
    {h : ℕ → ℝ} (hb : ∃ B, ∀ j, |h j| ≤ B) (m : ℕ) :
    birthDeathSteinSol π h (m + 1) =
      ((∑ j ∈ Finset.range (m + 1), h j * π j) -
        discreteLowerTail π (m + 1) * ∑' j : ℕ, h j * π j) /
          (((m + 1 : ℕ) : ℝ) * π (m + 1)) := by
  have hsplit := (summable_mul_pi_of_bounded (π := π) (b := b) hb).sum_add_tsum_nat_add (m + 1)
  have htsum : ∑' j : ℕ, h (m + 1 + j) * π (m + 1 + j) =
      (∑' j : ℕ, h j * π j) - ∑ j ∈ Finset.range (m + 1), h j * π j := by
    have hcomm : ∑' j : ℕ, h (m + 1 + j) * π (m + 1 + j) =
        ∑' j : ℕ, h (j + (m + 1)) * π (j + (m + 1)) :=
      tsum_congr fun j ↦ by rw [add_comm]
    linarith
  have htail : discreteUpperTail π (m + 1) = 1 - discreteLowerTail π (m + 1) := by
    linarith [discreteLowerTail_add_discreteUpperTail (π := π) (b := b) (m + 1)]
  rw [birthDeathSteinSol_succ, discreteUpperMills_apply, discreteLowerMills_apply, htsum, htail]
  ring

/-- Exact birth--death Stein equation on the support: for any bounded `h : ℕ → ℝ` and any `k : ℕ`
with `π k ≠ 0`, `birthDeathSteinOp b (birthDeathSteinSol π h) k = h k - ∑' j : ℕ, h j * π j`. -/
theorem birthDeathSteinOp_birthDeathSteinSol {π b : ℕ → ℝ} [IsBirthDeathDetailedBalance π b]
    {h : ℕ → ℝ} (hb : ∃ B, ∀ j, |h j| ≤ B) {k : ℕ} (hk : π k ≠ 0) :
    birthDeathSteinOp b (birthDeathSteinSol π h) k = h k - ∑' j : ℕ, h j * π j := by
  set μ : ℝ := ∑' j : ℕ, h j * π j
  cases k with
  | zero =>
    rw [birthDeathSteinOp_apply, Nat.cast_zero, zero_mul, sub_zero]
    by_cases hπ1 : π 1 = 0
    · rw [IsBirthDeathDetailedBalance.birth_zero_of_succ_zero 0 hπ1, zero_mul]
      have htsum1 : ∑' j : ℕ, h (j + 1) * π (j + 1) = 0 := by
        have hz : ∀ j : ℕ, h (j + 1) * π (j + 1) = 0 := fun j ↦ by
          rw [pi_eq_zero_of_le_of_eq_zero (b := b) (by omega : 1 ≤ j + 1) hπ1, mul_zero]
        rw [tsum_congr hz, tsum_zero]
      have hsplit := (summable_mul_pi_of_bounded (π := π) (b := b) hb).sum_add_tsum_nat_add 1
      have hμ : μ = h 0 * π 0 := by
        simpa [μ, htsum1] using hsplit.symm
      have hq1 : discreteUpperTail π 1 = 0 :=
        discreteUpperTail_eq_zero_of_pi_eq_zero (b := b) hπ1
      have hpi0 : π 0 = 1 := by
        have hcomp := discreteLowerTail_add_discreteUpperTail (π := π) (b := b) 1
        rw [hq1, add_zero, discreteLowerTail_apply, Finset.sum_range_one] at hcomp
        exact hcomp
      rw [hμ, hpi0]; ring
    · rw [birthDeathSteinSol_succ_eq_centered (b := b) hb 0]
      have hdb : b 0 * π 0 = π 1 := by
        simpa using IsBirthDeathDetailedBalance.detailed_balance (π := π) (b := b) 0
      simp only [Finset.sum_range_one, discreteLowerTail_apply, zero_add, Nat.cast_one, one_mul]
      have hmul : b 0 * ((h 0 * π 0 - π 0 * μ) / π 1) =
          (b 0 * π 0) * (h 0 - μ) / π 1 := by ring
      rw [hmul, hdb, mul_div_cancel_left₀ _ hπ1]
  | succ m =>
    rw [birthDeathSteinOp_apply]
    by_cases hπ2 : π (m + 2) = 0
    · rw [IsBirthDeathDetailedBalance.birth_zero_of_succ_zero (m + 1) hπ2, zero_mul, zero_sub]
      rw [birthDeathSteinSol_succ_eq_centered (b := b) hb m]
      have hsplit :=
        (summable_mul_pi_of_bounded (π := π) (b := b) hb).sum_add_tsum_nat_add (m + 1)
      have htsum_tail : ∑' j : ℕ, h (j + (m + 1)) * π (j + (m + 1)) =
          h (m + 1) * π (m + 1) := by
        have hs : Summable (fun j : ℕ ↦ h (j + (m + 1)) * π (j + (m + 1))) :=
          (summable_nat_add_iff (m + 1)).mpr (summable_mul_pi_of_bounded (b := b) hb)
        rw [hs.tsum_eq_zero_add, zero_add]
        have hz : ∀ j : ℕ, h (j + 1 + (m + 1)) * π (j + 1 + (m + 1)) = 0 := fun j ↦ by
          rw [pi_eq_zero_of_le_of_eq_zero (b := b) (by omega : m + 2 ≤ j + 1 + (m + 1)) hπ2,
            mul_zero]
        rw [tsum_congr hz, tsum_zero, add_zero]
      have hS : ∑ j ∈ Finset.range (m + 1), h j * π j = μ - h (m + 1) * π (m + 1) := by
        linarith
      have hq2 : discreteUpperTail π (m + 2) = 0 :=
        discreteUpperTail_eq_zero_of_pi_eq_zero (b := b) hπ2
      have hq1 : discreteUpperTail π (m + 1) = π (m + 1) := by
        rw [discreteUpperTail_eq_succ_add (b := b) (m + 1), hq2, add_zero]
      have hF : discreteLowerTail π (m + 1) = 1 - π (m + 1) := by
        linarith [discreteLowerTail_add_discreteUpperTail (π := π) (b := b) (m + 1)]
      rw [hS, hF]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      field_simp; ring
    · rw [birthDeathSteinSol_succ_eq_centered (b := b) hb (m + 1),
        birthDeathSteinSol_succ_eq_centered (b := b) hb m]
      have hdb : ((m + 2 : ℕ) : ℝ) * π (m + 2) = b (m + 1) * π (m + 1) := by
        have h := (IsBirthDeathDetailedBalance.detailed_balance (π := π) (b := b) (m + 1)).symm
        rw [show m + 1 + 1 = m + 2 from rfl] at h
        push_cast at h ⊢
        linarith
      have hb_pos : 0 < b (m + 1) := (birth_pos_iff (b := b) hk).mpr hπ2
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      rw [hdb, Finset.sum_range_succ, discreteLowerTail_succ]
      field_simp; ring

/-- Exact birth--death Stein equation for indicator test functions `A.indicator 1`. -/
theorem birthDeathSteinOp_birthDeathSteinSetSol {π b : ℕ → ℝ} [IsBirthDeathDetailedBalance π b]
    (A : Set ℕ) {k : ℕ} (hk : π k ≠ 0) :
    birthDeathSteinOp b (birthDeathSteinSetSol π A) k =
      A.indicator (fun _ ↦ (1 : ℝ)) k -
        ∑' j : ℕ, A.indicator (fun _ ↦ (1 : ℝ)) j * π j := by
  refine birthDeathSteinOp_birthDeathSteinSol (b := b) ⟨1, fun j ↦ ?_⟩ hk
  by_cases hj : j ∈ A <;> simp [hj]

/-- Pointwise birth--death Stein envelope `H_k = F_{k-1} * Q_k / (k * π k)`. -/
def birthDeathEnvelope (π : ℕ → ℝ) (k : ℕ) : ℝ :=
  discreteLowerTail π k * discreteUpperTail π k / ((k : ℝ) * π k)

/-- Definitional equation for `birthDeathEnvelope`. -/
theorem birthDeathEnvelope_def (π : ℕ → ℝ) :
    birthDeathEnvelope π =
      fun k ↦ discreteLowerTail π k * discreteUpperTail π k / ((k : ℝ) * π k) := by rfl

/-- Pointwise evaluation of `birthDeathEnvelope π k`. -/
@[simp, grind =] theorem birthDeathEnvelope_apply (π : ℕ → ℝ) (k : ℕ) :
    birthDeathEnvelope π k =
      discreteLowerTail π k * discreteUpperTail π k / ((k : ℝ) * π k) := by rfl

/-- At `k = 0`, `birthDeathEnvelope π 0 = 0`. -/
theorem birthDeathEnvelope_zero (π : ℕ → ℝ) :
    birthDeathEnvelope π 0 = 0 := by simp

section EnvelopeProps

variable {π b : ℕ → ℝ} [IsBirthDeathDetailedBalance π b]
include π b

/-- Nonnegativity of `birthDeathEnvelope π k`. -/
theorem birthDeathEnvelope_nonneg (k : ℕ) : 0 ≤ birthDeathEnvelope π k := by
  rw [birthDeathEnvelope_apply]
  exact div_nonneg
    (mul_nonneg (discreteLowerTail_nonneg (b := b) k) (discreteUpperTail_nonneg (b := b) k))
    (mul_nonneg (Nat.cast_nonneg k) (IsBirthDeathDetailedBalance.pi_nonneg k))

/-- Strict positivity of `birthDeathEnvelope π k` on the positive support (`1 ≤ k`, `π k ≠ 0`). -/
theorem birthDeathEnvelope_pos {k : ℕ} (hk : 1 ≤ k) (hπ : π k ≠ 0) :
    0 < birthDeathEnvelope π k := by
  rw [birthDeathEnvelope_apply]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact div_pos
    (mul_pos (discreteLowerTail_pos (b := b) hk) (discreteUpperTail_pos_of_ne_zero (b := b) hπ))
    (mul_pos hk_pos (pi_pos_of_ne_zero (b := b) hπ))

/-- Harmonic-mean identity `H_k = M_k^- * M_k^+ / (M_k^- + M_k^+)`. -/
theorem birthDeathEnvelope_eq_mills (k : ℕ) :
    birthDeathEnvelope π k =
      discreteLowerMills π k * discreteUpperMills π k /
        (discreteLowerMills π k + discreteUpperMills π k) := by
  by_cases hden : (k : ℝ) * π k = 0
  · simp [birthDeathEnvelope_apply, discreteLowerMills_apply, discreteUpperMills_apply, hden]
  · rw [birthDeathEnvelope_apply, discreteLowerMills_apply, discreteUpperMills_apply,
      ← add_div, discreteLowerTail_add_discreteUpperTail (b := b) k]
    field_simp

/-- Sharp pointwise bound `|birthDeathSteinSol π h k| ≤ birthDeathEnvelope π k` for `[0, 1]`-valued
test functions `h`. -/
theorem abs_birthDeathSteinSol_le_envelope {h : ℕ → ℝ} (hh : ∀ j, h j ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) :
    |birthDeathSteinSol π h k| ≤ birthDeathEnvelope π k := by
  cases k with
  | zero => simp
  | succ m =>
    have hb : ∃ B : ℝ, ∀ j, |h j| ≤ B :=
      ⟨1, fun j ↦ abs_le.mpr ⟨by linarith [(hh j).1], (hh j).2⟩⟩
    set S : ℝ := ∑ j ∈ Finset.range (m + 1), h j * π j
    set T : ℝ := ∑' j : ℕ, h (m + 1 + j) * π (m + 1 + j)
    have hS0 : 0 ≤ S :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hh j).1 (IsBirthDeathDetailedBalance.pi_nonneg j)
    have hS1 : S ≤ discreteLowerTail π (m + 1) := by
      rw [discreteLowerTail_apply]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_of_le_one_left (IsBirthDeathDetailedBalance.pi_nonneg j) (hh j).2
    have hT0 : 0 ≤ T :=
      tsum_nonneg fun j ↦
        mul_nonneg (hh (m + 1 + j)).1 (IsBirthDeathDetailedBalance.pi_nonneg (m + 1 + j))
    have hT1 : T ≤ discreteUpperTail π (m + 1) := by
      rw [discreteUpperTail_apply]
      exact (summable_mul_pi_shift_of_bounded (b := b) hb (m + 1)).tsum_le_tsum
        (fun j ↦ mul_le_of_le_one_left
          (IsBirthDeathDetailedBalance.pi_nonneg (m + 1 + j)) (hh (m + 1 + j)).2)
        (summable_pi_shift (b := b) (m + 1))
    have hMp : 0 ≤ discreteUpperMills π (m + 1) := discreteUpperMills_nonneg (b := b) (m + 1)
    have hMm : 0 ≤ discreteLowerMills π (m + 1) := discreteLowerMills_nonneg (b := b) (m + 1)
    have hupper_eq : discreteUpperMills π (m + 1) * discreteLowerTail π (m + 1) =
        birthDeathEnvelope π (m + 1) := by
      rw [discreteUpperMills_apply, birthDeathEnvelope_apply]; ring
    have hlower_eq : discreteLowerMills π (m + 1) * discreteUpperTail π (m + 1) =
        birthDeathEnvelope π (m + 1) := by
      rw [discreteLowerMills_apply, birthDeathEnvelope_apply]; ring
    rw [birthDeathSteinSol_succ]
    refine abs_le.mpr ⟨?_, ?_⟩
    · nlinarith
    · nlinarith

omit [IsBirthDeathDetailedBalance π b] b in
private lemma birthDeathSteinSetSol_lt_eq_envelope (m : ℕ) :
    birthDeathSteinSetSol π {j : ℕ | j < m + 1} (m + 1) = birthDeathEnvelope π (m + 1) := by
  rw [birthDeathSteinSetSol_apply, birthDeathSteinSol_succ]
  have hS : ∑ j ∈ Finset.range (m + 1),
      ({j : ℕ | j < m + 1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) j * π j =
      discreteLowerTail π (m + 1) := by
    rw [discreteLowerTail_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Set.indicator_of_mem (Finset.mem_range.mp hj), one_mul]
  have hT : ∑' j : ℕ,
      ({j : ℕ | j < m + 1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (m + 1 + j) *
        π (m + 1 + j) = 0 := by
    have hzero : ∀ j : ℕ,
        ({j : ℕ | j < m + 1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (m + 1 + j) *
          π (m + 1 + j) = 0 := fun j ↦ by
      rw [Set.indicator_of_notMem (by dsimp; omega), zero_mul]
    rw [tsum_congr hzero, tsum_zero]
  rw [hS, hT, mul_zero, sub_zero, discreteUpperMills_apply, birthDeathEnvelope_apply]
  ring

/-- Pointwise envelope attainment over indicator test functions `A : Set ℕ`:
`sSup ((fun A : Set ℕ ↦ |birthDeathSteinSetSol π A k|) '' Set.univ) = birthDeathEnvelope π k`. -/
theorem iSup_abs_birthDeathSteinSetSol_eq_envelope (k : ℕ) :
    sSup ((fun A : Set ℕ ↦ |birthDeathSteinSetSol π A k|) '' Set.univ) =
      birthDeathEnvelope π k := by
  have hne : ((fun A : Set ℕ ↦ |birthDeathSteinSetSol π A k|) '' Set.univ).Nonempty :=
    ⟨_, ⟨∅, Set.mem_univ _, rfl⟩⟩
  have hbdd : BddAbove ((fun A : Set ℕ ↦ |birthDeathSteinSetSol π A k|) '' Set.univ) := by
    refine ⟨birthDeathEnvelope π k, ?_⟩
    rintro _ ⟨A, -, rfl⟩
    exact abs_birthDeathSteinSol_le_envelope (b := b)
      (fun j ↦ by by_cases hj : j ∈ A <;> simp [hj]) k
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨A, -, rfl⟩
    exact abs_birthDeathSteinSol_le_envelope (b := b)
      (fun j ↦ by by_cases hj : j ∈ A <;> simp [hj]) k
  · cases k with
    | zero =>
      rw [birthDeathEnvelope_zero]
      exact le_csSup hbdd ⟨∅, Set.mem_univ _, by simp⟩
    | succ m =>
      have hmem : birthDeathEnvelope π (m + 1) ∈
          (fun A : Set ℕ ↦ |birthDeathSteinSetSol π A (m + 1)|) '' Set.univ := by
        refine ⟨{j : ℕ | j < m + 1}, Set.mem_univ _, ?_⟩
        dsimp only
        rw [birthDeathSteinSetSol_lt_eq_envelope (π := π) m,
          abs_of_nonneg (birthDeathEnvelope_nonneg (b := b) (m + 1))]
      exact le_csSup hbdd hmem

/-- Pointwise envelope attainment over `[0, 1]`-valued test functions:
`sSup ((fun h : {h : ℕ → ℝ // ∀ j, h j ∈ Set.Icc (0 : ℝ) 1} ↦ |birthDeathSteinSol π h.1 k|) ''
Set.univ) = birthDeathEnvelope π k`. -/
theorem iSup_abs_birthDeathSteinSol_unit_eq_envelope (k : ℕ) :
    sSup ((fun h : {h : ℕ → ℝ // ∀ j, h j ∈ Set.Icc (0 : ℝ) 1} ↦
        |birthDeathSteinSol π h.val k|) '' Set.univ) =
      birthDeathEnvelope π k := by
  let U := {h : ℕ → ℝ // ∀ j, h j ∈ Set.Icc (0 : ℝ) 1}
  have h0_mem : (0 : ℕ → ℝ) ∈ {h : ℕ → ℝ | ∀ j, h j ∈ Set.Icc (0 : ℝ) 1} :=
    fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hne : ((fun h : U ↦ |birthDeathSteinSol π h.val k|) '' Set.univ).Nonempty :=
    ⟨_, ⟨⟨0, h0_mem⟩, Set.mem_univ _, rfl⟩⟩
  have hbdd : BddAbove ((fun h : U ↦ |birthDeathSteinSol π h.val k|) '' Set.univ) := by
    refine ⟨birthDeathEnvelope π k, ?_⟩
    rintro _ ⟨⟨h, hh⟩, -, rfl⟩
    exact abs_birthDeathSteinSol_le_envelope (b := b) hh k
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨⟨h, hh⟩, -, rfl⟩
    exact abs_birthDeathSteinSol_le_envelope (b := b) hh k
  · cases k with
    | zero =>
      rw [birthDeathEnvelope_zero]
      exact le_csSup hbdd ⟨⟨0, h0_mem⟩, Set.mem_univ _, by simp⟩
    | succ m =>
      let hA : U := ⟨({j : ℕ | j < m + 1} : Set ℕ).indicator fun _ ↦ (1 : ℝ), by
        intro j
        by_cases hj : j < m + 1
        · rw [Set.indicator_of_mem hj]; exact ⟨zero_le_one, le_rfl⟩
        · rw [Set.indicator_of_notMem hj]; exact ⟨le_rfl, zero_le_one⟩⟩
      have hmem : birthDeathEnvelope π (m + 1) ∈
          (fun h : U ↦ |birthDeathSteinSol π h.val (m + 1)|) '' Set.univ := by
        refine ⟨hA, Set.mem_univ _, ?_⟩
        change |birthDeathSteinSetSol π {j : ℕ | j < m + 1} (m + 1)| = _
        rw [birthDeathSteinSetSol_lt_eq_envelope (π := π) m,
          abs_of_nonneg (birthDeathEnvelope_nonneg (b := b) (m + 1))]
      exact le_csSup hbdd hmem

end EnvelopeProps

/-- Global birth--death Stein factor `C_0(π) = sup_{k ≥ 1, π k ≠ 0} H_k`. -/
def birthDeathSteinFactor (π : ℕ → ℝ) : ℝ :=
  sSup ((fun k : {k : ℕ // 1 ≤ k ∧ π k ≠ 0} ↦ birthDeathEnvelope π k.val) '' Set.univ)

/-- Definitional equation for `birthDeathSteinFactor`. -/
theorem birthDeathSteinFactor_def (π : ℕ → ℝ) :
    birthDeathSteinFactor π =
      sSup ((fun k : {k : ℕ // 1 ≤ k ∧ π k ≠ 0} ↦ birthDeathEnvelope π k.val) '' Set.univ) := by
  rfl

section SteinFactorProps

variable {π b : ℕ → ℝ} [IsBirthDeathDetailedBalance π b]
include π b

/-- Nonnegativity of `birthDeathSteinFactor π`. -/
theorem birthDeathSteinFactor_nonneg : 0 ≤ birthDeathSteinFactor π := by
  rw [birthDeathSteinFactor_def]
  by_cases hne : ((fun k : {k : ℕ // 1 ≤ k ∧ π k ≠ 0} ↦
      birthDeathEnvelope π k.val) '' Set.univ).Nonempty
  · by_cases hbdd : BddAbove ((fun k : {k : ℕ // 1 ≤ k ∧ π k ≠ 0} ↦
        birthDeathEnvelope π k.val) '' Set.univ)
    · obtain ⟨_, ⟨k, -, rfl⟩⟩ := hne
      exact (birthDeathEnvelope_nonneg (b :=
        b) k.val).trans (le_csSup hbdd ⟨k, Set.mem_univ _, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

private lemma bddAbove_support_birthDeathEnvelope_of_tendsto_zero
    (htend : Tendsto (birthDeathEnvelope π) atTop (𝓝 0)) :
    BddAbove ((fun k : {k : ℕ // 1 ≤ k ∧ π k ≠ 0} ↦ birthDeathEnvelope π k.val) '' Set.univ) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  refine ⟨max 1 (Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (birthDeathEnvelope π)), ?_⟩
  rintro _ ⟨i, -, rfl⟩
  by_cases hi : i.val < N
  · exact (Finset.le_sup' (birthDeathEnvelope π)
      (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  · have hd := hN i.val (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (birthDeathEnvelope_nonneg (b := b) i.val)] at hd
    exact hd.le.trans (le_max_left _ _)

/-- If `birthDeathEnvelope π k → 0` as `k → ∞`, then `Set.range (birthDeathEnvelope π)` is
bounded above. -/
theorem bddAbove_range_birthDeathEnvelope_of_tendsto_zero
    (htend : Tendsto (birthDeathEnvelope π) atTop (𝓝 0)) :
    BddAbove (Set.range (birthDeathEnvelope π)) := by
  by_cases hπ1 : π 1 = 0
  · refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    cases k with
    | zero => simp
    | succ m =>
      have hm : π (m + 1) = 0 := pi_eq_zero_of_le_of_eq_zero (b := b) (Nat.succ_pos m) hπ1
      simp [birthDeathEnvelope_apply, hm]
  · have hbdd := bddAbove_support_birthDeathEnvelope_of_tendsto_zero (b := b) htend
    refine ⟨birthDeathSteinFactor π, ?_⟩
    rintro _ ⟨k, rfl⟩
    cases k with
    | zero => simp [birthDeathSteinFactor_nonneg (b := b)]
    | succ m =>
      by_cases hm : π (m + 1) = 0
      · simp [birthDeathEnvelope_apply, hm, birthDeathSteinFactor_nonneg (b := b)]
      · rw [birthDeathSteinFactor_def]
        exact le_csSup hbdd ⟨⟨m + 1, Nat.succ_pos m, hm⟩, Set.mem_univ _, rfl⟩

/-- When `birthDeathEnvelope π k → 0` as `k → ∞` and `π 1 ≠ 0`, `birthDeathSteinFactor π` is
attained at some state `k ≥ 1` with `π k ≠ 0`. -/
theorem exists_max_birthDeathEnvelope_of_tendsto_zero
    (htend : Tendsto (birthDeathEnvelope π) atTop (𝓝 0)) (hπ1 : π 1 ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ π k ≠ 0 ∧ birthDeathEnvelope π k = birthDeathSteinFactor π := by
  have h1_pos : 0 < birthDeathEnvelope π 1 := birthDeathEnvelope_pos (b := b) le_rfl hπ1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (birthDeathEnvelope π 1) h1_pos
  have hN_lt : ∀ k : ℕ, N ≤ k → birthDeathEnvelope π k < birthDeathEnvelope π 1 := by
    intro k hk
    have hd := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (birthDeathEnvelope_nonneg (b := b) k)] at hd
    exact hd
  have h1_lt_N : 1 < N := by
    by_contra hle
    exact (lt_irrefl (birthDeathEnvelope π 1)) (hN_lt 1 (by omega))
  let s : Finset ℕ := (Finset.Ico 1 N).filter (fun k ↦ π k ≠ 0)
  have h1_mem : 1 ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, h1_lt_N⟩, hπ1⟩
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image s (birthDeathEnvelope π) ⟨1, h1_mem⟩
  rcases Finset.mem_filter.mp hk₀_mem with ⟨hk₀_ico, hk₀_π⟩
  rcases Finset.mem_Ico.mp hk₀_ico with ⟨hk₀_1, _⟩
  refine ⟨k₀, hk₀_1, hk₀_π, ?_⟩
  let S₁ := (fun k : {k : ℕ // 1 ≤ k ∧ π k ≠ 0} ↦ birthDeathEnvelope π k.val) '' Set.univ
  have hS₁_ne : S₁.Nonempty := ⟨_, ⟨⟨k₀, hk₀_1, hk₀_π⟩, Set.mem_univ _, rfl⟩⟩
  have hS₁_le : ∀ x ∈ S₁, x ≤ birthDeathEnvelope π k₀ := by
    rintro _ ⟨⟨k, hk1, hkπ⟩, -, rfl⟩
    by_cases hkN : k < N
    · exact hk₀_max k (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk1, hkN⟩, hkπ⟩)
    · exact (hN_lt k (by omega)).le.trans (hk₀_max 1 h1_mem)
  have hS₁_bdd : BddAbove S₁ := ⟨birthDeathEnvelope π k₀, hS₁_le⟩
  rw [birthDeathSteinFactor_def]
  exact le_antisymm (le_csSup hS₁_bdd ⟨⟨k₀, hk₀_1, hk₀_π⟩, Set.mem_univ _, rfl⟩)
    (csSup_le hS₁_ne hS₁_le)

/-- Interchange identity between `birthDeathSteinFactor π` and the supremum of
`sSup (Set.range fun k ↦ |birthDeathSteinSetSol π A k|)` over `A : Set ℕ` when `π 1 ≠ 0` and
the envelope is bounded above. -/
theorem birthDeathSteinFactor_eq_iSup_setSol (hπ1 : π 1 ≠ 0)
    (hbdd : BddAbove (Set.range (birthDeathEnvelope π))) :
    birthDeathSteinFactor π =
      sSup ((fun A : Set ℕ ↦ sSup (Set.range fun k ↦ |birthDeathSteinSetSol π A k|)) ''
        Set.univ) := by
  obtain ⟨M, hM⟩ := hbdd
  have hMk : ∀ k : ℕ, birthDeathEnvelope π k ≤ M := fun k ↦ hM ⟨k, rfl⟩
  let S₁ := (fun k : {k : ℕ // 1 ≤ k ∧ π k ≠ 0} ↦ birthDeathEnvelope π k.val) '' Set.univ
  let S₂ := (fun A : Set ℕ ↦ sSup (Set.range fun k ↦ |birthDeathSteinSetSol π A k|)) ''
    Set.univ
  have hS₁_ne : S₁.Nonempty := ⟨_, ⟨⟨1, le_rfl, hπ1⟩, Set.mem_univ _, rfl⟩⟩
  have hS₁_bdd : BddAbove S₁ := ⟨M, by rintro _ ⟨k, -, rfl⟩; exact hMk k.val⟩
  have hA_bdd : ∀ A : Set ℕ, BddAbove (Set.range fun k ↦ |birthDeathSteinSetSol π A k|) := by
    intro A
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (abs_birthDeathSteinSol_le_envelope (b := b)
      (fun j ↦ by by_cases hj : j ∈ A <;> simp [hj]) k).trans (hMk k)
  have hS₂_ne : S₂.Nonempty := ⟨_, ⟨∅, Set.mem_univ _, rfl⟩⟩
  have hS₂_bdd : BddAbove S₂ := by
    refine ⟨M, ?_⟩
    rintro _ ⟨A, -, rfl⟩
    exact csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨k, rfl⟩
      exact (abs_birthDeathSteinSol_le_envelope (b := b)
        (fun j ↦ by by_cases hj : j ∈ A <;> simp [hj]) k).trans (hMk k))
  rw [birthDeathSteinFactor_def]
  refine le_antisymm (csSup_le hS₁_ne ?_) (csSup_le hS₂_ne ?_)
  · rintro _ ⟨⟨k, hk1, _⟩, -, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
    let A : Set ℕ := {j : ℕ | j < m + 1}
    calc birthDeathEnvelope π (m + 1)
      _ = |birthDeathSteinSetSol π A (m + 1)| := by
        rw [birthDeathSteinSetSol_lt_eq_envelope (π := π) m,
          abs_of_nonneg (birthDeathEnvelope_nonneg (b := b) (m + 1))]
      _ ≤ sSup (Set.range fun n ↦ |birthDeathSteinSetSol π A n|) :=
        le_csSup (hA_bdd A) ⟨m + 1, rfl⟩
      _ ≤ sSup S₂ := le_csSup hS₂_bdd ⟨A, Set.mem_univ _, rfl⟩
  · rintro _ ⟨A, -, rfl⟩
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    refine (abs_birthDeathSteinSol_le_envelope (b := b)
      (fun j ↦ by by_cases hj : j ∈ A <;> simp [hj]) k).trans ?_
    cases k with
    | zero =>
      rw [birthDeathEnvelope_zero]
      exact (birthDeathEnvelope_nonneg (b := b) 1).trans
        (le_csSup hS₁_bdd ⟨⟨1, le_rfl, hπ1⟩, Set.mem_univ _, rfl⟩)
    | succ m =>
      by_cases hm : π (m + 1) = 0
      · simp only [birthDeathEnvelope_apply, hm, mul_zero, div_zero]
        exact (birthDeathEnvelope_nonneg (b := b) 1).trans
          (le_csSup hS₁_bdd ⟨⟨1, le_rfl, hπ1⟩, Set.mem_univ _, rfl⟩)
      · exact le_csSup hS₁_bdd ⟨⟨m + 1, Nat.succ_pos m, hm⟩, Set.mem_univ _, rfl⟩

/-- Supremum interchange for `birthDeathSteinFactor π` when `birthDeathEnvelope π k → 0`. -/
theorem birthDeathSteinFactor_eq_iSup_setSol_of_tendsto_zero (hπ1 : π 1 ≠ 0)
    (htend : Tendsto (birthDeathEnvelope π) atTop (𝓝 0)) :
    birthDeathSteinFactor π =
      sSup ((fun A : Set ℕ ↦ sSup (Set.range fun k ↦ |birthDeathSteinSetSol π A k|)) ''
        Set.univ) :=
  birthDeathSteinFactor_eq_iSup_setSol (b := b) hπ1
    (bddAbove_range_birthDeathEnvelope_of_tendsto_zero (b := b) htend)

end SteinFactorProps

end SteinSolutionAndEnvelope

/-! ### 4. Brown--Xia First-Increment Characterization and Condition (C4) -/

section BrownXiaIncrement

variable {π b : ℕ → ℝ} [IsBirthDeathDetailedBalance π b]
include π b

/-- Brown--Xia equivalence at interior states (`1 ≤ k`, `π (k + 1) ≠ 0`):
monotonicity of the discrete Mills ratios (`M_{k+1}^- ≥ M_k^-` and `M_{k+1}^+ ≤ M_k^+`) holds
if and only if `F_k / F_{k-1} ≥ b k / k ≥ Q_{k+1} / Q_k`. -/
theorem brownXia_mills_iff_ratio {k : ℕ} (hk : 1 ≤ k) (hπ : π (k + 1) ≠ 0) :
    (discreteLowerMills π (k + 1) - discreteLowerMills π k ≥ 0 ∧
      discreteUpperMills π (k + 1) - discreteUpperMills π k ≤ 0) ↔
    (discreteLowerTail π (k + 1) / discreteLowerTail π k ≥ b k / (k : ℝ) ∧
      b k / (k : ℝ) ≥ discreteUpperTail π (k + 1) / discreteUpperTail π k) := by
  have hk0 : 0 < π k := pi_pos_of_le_of_ne_zero (b := b) (Nat.le_succ k) hπ
  have hb : 0 < b k := (birth_pos_iff (b := b) hk0.ne').mpr hπ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hF_pos : 0 < discreteLowerTail π k := discreteLowerTail_pos (b := b) hk
  have hQ_pos : 0 < discreteUpperTail π k := discreteUpperTail_pos_of_ne_zero (b := b) hk0.ne'
  have hdb : ((k + 1 : ℕ) : ℝ) * π (k + 1) = b k * π k := by
    have h := (IsBirthDeathDetailedBalance.detailed_balance (π := π) (b := b) k).symm
    push_cast at h ⊢
    linarith
  refine and_congr ?_ ?_
  · simp only [ge_iff_le, sub_nonneg, discreteLowerMills_apply, hdb]
    rw [div_le_div_iff₀ (mul_pos hk_pos hk0) (mul_pos hb hk0),
      div_le_div_iff₀ hk_pos hF_pos]
    constructor <;> intro h <;> nlinarith
  · simp only [ge_iff_le, sub_nonpos, discreteUpperMills_apply, hdb]
    rw [div_le_div_iff₀ (mul_pos hb hk0) (mul_pos hk_pos hk0),
      div_le_div_iff₀ hQ_pos hk_pos]
    constructor <;> intro h <;> nlinarith

private lemma birthDeathSteinSol_succ_sub_succ_eq {h : ℕ → ℝ}
    (hb : ∃ B, ∀ j, |h j| ≤ B) (m : ℕ) :
    birthDeathSteinSol π h (m + 2) - birthDeathSteinSol π h (m + 1) =
      (discreteUpperMills π (m + 2) - discreteUpperMills π (m + 1)) *
          (∑ j ∈ Finset.range (m + 1), h j * π j) +
        (discreteUpperMills π (m + 2) + discreteLowerMills π (m + 1)) *
          (h (m + 1) * π (m + 1)) -
        (discreteLowerMills π (m + 2) - discreteLowerMills π (m + 1)) *
          (∑' j : ℕ, h (m + 2 + j) * π (m + 2 + j)) := by
  have hs := (summable_mul_pi_shift_of_bounded (π := π) (b := b) hb (m + 1)).tsum_eq_zero_add
  rw [add_zero] at hs
  have htsum : ∑' j : ℕ, h (m + 1 + j) * π (m + 1 + j) =
      h (m + 1) * π (m + 1) + ∑' j : ℕ, h (m + 2 + j) * π (m + 2 + j) := by
    rw [hs]; congr 1; exact tsum_congr fun j ↦ by ring_nf
  rw [birthDeathSteinSol_succ, birthDeathSteinSol_succ, Finset.sum_range_succ, htsum]
  ring

/-- Sharp first-increment bound for `[0, 1]`-valued test functions under the Brown--Xia Mills
monotonicity conditions at an interior state `k` (`1 ≤ k`, `π (k + 1) ≠ 0`). -/
theorem abs_birthDeathSteinSol_succ_sub_le {k : ℕ} (hk : 1 ≤ k) (hπ : π (k + 1) ≠ 0)
    (hlow : discreteLowerMills π (k + 1) - discreteLowerMills π k ≥ 0)
    (hupp : discreteUpperMills π (k + 1) - discreteUpperMills π k ≤ 0)
    {h : ℕ → ℝ} (hh : ∀ j, h j ∈ Set.Icc (0 : ℝ) 1) :
    |birthDeathSteinSol π h (k + 1) - birthDeathSteinSol π h k| ≤
      discreteLowerTail π k / (k : ℝ) + discreteUpperTail π (k + 1) / b k := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  subst hm
  have hb : ∃ B : ℝ, ∀ j, |h j| ≤ B :=
    ⟨1, fun j ↦ abs_le.mpr ⟨by linarith [(hh j).1], (hh j).2⟩⟩
  set S : ℝ := ∑ j ∈ Finset.range (m + 1), h j * π j
  set T : ℝ := ∑' j : ℕ, h (m + 2 + j) * π (m + 2 + j)
  have hS0 : 0 ≤ S :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hh j).1 (IsBirthDeathDetailedBalance.pi_nonneg j)
  have hS1 : S ≤ discreteLowerTail π (m + 1) := by
    rw [discreteLowerTail_apply]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_of_le_one_left (IsBirthDeathDetailedBalance.pi_nonneg j) (hh j).2
  have hT0 : 0 ≤ T :=
    tsum_nonneg fun j ↦
      mul_nonneg (hh (m + 2 + j)).1 (IsBirthDeathDetailedBalance.pi_nonneg (m + 2 + j))
  have hT1 : T ≤ discreteUpperTail π (m + 2) := by
    rw [discreteUpperTail_apply]
    exact (summable_mul_pi_shift_of_bounded (b := b) hb (m + 2)).tsum_le_tsum
      (fun j ↦ mul_le_of_le_one_left
        (IsBirthDeathDetailedBalance.pi_nonneg (m + 2 + j)) (hh (m + 2 + j)).2)
      (summable_pi_shift (b := b) (m + 2))
  have hupp' : discreteUpperMills π (m + 2) - discreteUpperMills π (m + 1) ≤ 0 := hupp
  have hlow' : 0 ≤ discreteLowerMills π (m + 2) - discreteLowerMills π (m + 1) := hlow
  have hT1_le : (discreteUpperMills π (m + 2) - discreteUpperMills π (m + 1)) * S ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hupp' hS0
  have hT1_ge : (discreteUpperMills π (m + 2) - discreteUpperMills π (m + 1)) *
      discreteLowerTail π (m + 1) ≤
      (discreteUpperMills π (m + 2) - discreteUpperMills π (m + 1)) * S :=
    mul_le_mul_of_nonpos_left hS1 hupp'
  have hmid_nn : 0 ≤ discreteUpperMills π (m + 2) + discreteLowerMills π (m + 1) :=
    add_nonneg (discreteUpperMills_nonneg (b := b) (m + 2))
      (discreteLowerMills_nonneg (b := b) (m + 1))
  have hT2_ge : 0 ≤ (discreteUpperMills π (m + 2) + discreteLowerMills π (m + 1)) *
      (h (m + 1) * π (m + 1)) :=
    mul_nonneg hmid_nn (mul_nonneg (hh (m + 1)).1 (IsBirthDeathDetailedBalance.pi_nonneg (m + 1)))
  have hT2_le : (discreteUpperMills π (m + 2) + discreteLowerMills π (m + 1)) *
      (h (m + 1) * π (m + 1)) ≤
      (discreteUpperMills π (m + 2) + discreteLowerMills π (m + 1)) * π (m + 1) :=
    mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (IsBirthDeathDetailedBalance.pi_nonneg (m + 1)) (hh (m + 1)).2)
      hmid_nn
  have hT3_ge : 0 ≤ (discreteLowerMills π (m + 2) - discreteLowerMills π (m + 1)) * T :=
    mul_nonneg hlow' hT0
  have hT3_le : (discreteLowerMills π (m + 2) - discreteLowerMills π (m + 1)) * T ≤
      (discreteLowerMills π (m + 2) - discreteLowerMills π (m + 1)) *
        discreteUpperTail π (m + 2) :=
    mul_le_mul_of_nonneg_left hT1 hlow'
  have huniv := birthDeathSteinSol_succ_sub_succ_eq (π := π) (b := b)
    (h := fun _ ↦ (1 : ℝ)) ⟨1, fun _ ↦ by norm_num⟩ m
  simp only [birthDeathSteinSol_const π 1, sub_self, one_mul] at huniv
  rw [← discreteLowerTail_apply, ← discreteUpperTail_apply] at huniv
  have hdecomp := birthDeathSteinSol_succ_sub_succ_eq (π := π) (b := b) hb m
  have hmid_eq : (discreteUpperMills π (m + 2) + discreteLowerMills π (m + 1)) * π (m + 1) =
      discreteLowerTail π (m + 1) / ((m + 1 : ℕ) : ℝ) +
        discreteUpperTail π (m + 2) / b (m + 1) := by
    have hk0 : 0 < π (m + 1) := pi_pos_of_le_of_ne_zero (b := b) (Nat.le_succ (m + 1)) hπ
    have hb_pos : 0 < b (m + 1) := (birth_pos_iff (b := b) hk0.ne').mpr hπ
    have hdb : ((m + 2 : ℕ) : ℝ) * π (m + 2) = b (m + 1) * π (m + 1) := by
      have h := (IsBirthDeathDetailedBalance.detailed_balance (π := π) (b := b) (m + 1)).symm
      rw [show m + 1 + 1 = m + 2 from rfl] at h
      push_cast at h ⊢
      linarith
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [discreteUpperMills_apply, discreteLowerMills_apply, hdb]
    field_simp; ring
  rw [hdecomp]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith
  · linarith

/-- Brown--Xia exact first-increment formula: for an interior state `k` (`1 ≤ k`, `π (k + 1) ≠ 0`)
satisfying the discrete Mills monotonicity conditions (`M_{k+1}^- ≥ M_k^-` and `M_{k+1}^+ ≤ M_k^+`),
`sSup ((fun A : Set ℕ ↦ |birthDeathSteinSetSol π A (k + 1) - birthDeathSteinSetSol π A k|) ''
Set.univ) = discreteLowerTail π k / k + discreteUpperTail π (k + 1) / b k`. -/
theorem brownXia_increment_eq {k : ℕ} (hk : 1 ≤ k) (hπ : π (k + 1) ≠ 0)
    (hlow : discreteLowerMills π (k + 1) - discreteLowerMills π k ≥ 0)
    (hupp : discreteUpperMills π (k + 1) - discreteUpperMills π k ≤ 0) :
    sSup ((fun A : Set ℕ ↦
        |birthDeathSteinSetSol π A (k + 1) - birthDeathSteinSetSol π A k|) '' Set.univ) =
      discreteLowerTail π k / (k : ℝ) + discreteUpperTail π (k + 1) / b k := by
  let R := discreteLowerTail π k / (k : ℝ) + discreteUpperTail π (k + 1) / b k
  have hne : ((fun A : Set ℕ ↦
      |birthDeathSteinSetSol π A (k + 1) - birthDeathSteinSetSol π A k|) '' Set.univ).Nonempty :=
    ⟨_, ⟨∅, Set.mem_univ _, rfl⟩⟩
  have hbdd : BddAbove ((fun A : Set ℕ ↦
      |birthDeathSteinSetSol π A (k + 1) - birthDeathSteinSetSol π A k|) '' Set.univ) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨A, -, rfl⟩
    exact abs_birthDeathSteinSol_succ_sub_le (b := b) hk hπ hlow hupp
      (fun j ↦ by by_cases hj : j ∈ A <;> simp [hj])
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨A, -, rfl⟩
    exact abs_birthDeathSteinSol_succ_sub_le (b := b) hk hπ hlow hupp
      (fun j ↦ by by_cases hj : j ∈ A <;> simp [hj])
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    subst hm
    have hb : ∃ B : ℝ, ∀ j, |({m + 1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) j| ≤ B :=
      ⟨1, fun j ↦ by by_cases hj : j = m + 1 <;> simp [hj]⟩
    have hdecomp := birthDeathSteinSol_succ_sub_succ_eq (π := π) (b := b) hb m
    have hS0 : ∑ j ∈ Finset.range (m + 1),
        ({m + 1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) j * π j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne_m : j ≠ m + 1 := Finset.mem_range.mp hj |>.ne
      rw [Set.indicator_of_notMem (by simp [hne_m]), zero_mul]
    have hT0 : ∑' j : ℕ,
        ({m + 1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (m + 2 + j) * π (m + 2 + j) = 0 := by
      have hz : ∀ j : ℕ,
          ({m + 1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (m + 2 + j) * π (m + 2 + j) = 0 :=
        fun j ↦ by rw [Set.indicator_of_notMem (by simp; omega), zero_mul]
      rw [tsum_congr hz, tsum_zero]
    have hk0 : 0 < π (m + 1) := pi_pos_of_le_of_ne_zero (b := b) (Nat.le_succ (m + 1)) hπ
    have hb_pos : 0 < b (m + 1) := (birth_pos_iff (b := b) hk0.ne').mpr hπ
    have hdb : ((m + 2 : ℕ) : ℝ) * π (m + 2) = b (m + 1) * π (m + 1) := by
      have h := (IsBirthDeathDetailedBalance.detailed_balance (π := π) (b := b) (m + 1)).symm
      rw [show m + 1 + 1 = m + 2 from rfl] at h
      push_cast at h ⊢
      linarith
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hval : birthDeathSteinSetSol π {m + 1} (m + 2) -
        birthDeathSteinSetSol π {m + 1} (m + 1) = R := by
      rw [birthDeathSteinSetSol_apply, birthDeathSteinSetSol_apply, hdecomp, hS0, hT0]
      simp only [Set.indicator_of_mem (Set.mem_singleton (m + 1)), one_mul, mul_zero,
        sub_zero, discreteUpperMills_apply, discreteLowerMills_apply, hdb]
      dsimp only [R]
      field_simp; ring
    have hR_nn : 0 ≤ R :=
      add_nonneg
        (div_nonneg (discreteLowerTail_nonneg (π := π) (b := b) (m + 1)) (Nat.cast_nonneg _))
        (div_nonneg (discreteUpperTail_nonneg (π := π) (b := b) (m + 2)) hb_pos.le)
    have hmem : R ∈ (fun A : Set ℕ ↦
        |birthDeathSteinSetSol π A (m + 2) - birthDeathSteinSetSol π A (m + 1)|) '' Set.univ :=
      ⟨{m + 1}, Set.mem_univ _, by dsimp only; rw [hval, abs_of_nonneg hR_nn]⟩
    exact le_csSup hbdd hmem

private lemma lowerMills_mono_of_birth_diff_le_one
    (hdiff : ∀ j : ℕ, π (j + 1) ≠ 0 → b (j + 1) - b j ≤ 1) :
    ∀ k : ℕ, 1 ≤ k → π (k + 1) ≠ 0 → discreteLowerMills π k ≤ discreteLowerMills π (k + 1) := by
  intro k hk hπ
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hπ1 : π 1 ≠ 0 := IsBirthDeathDetailedBalance.support_contiguous 1 hπ
      have hb1 : 0 < b 1 := (birth_pos_iff (b := b) hπ1).mpr hπ
      have hdb0 : b 0 * π 0 = π 1 := by
        simpa using IsBirthDeathDetailedBalance.detailed_balance (π := π) (b := b) 0
      have hM1 : b 0 * discreteLowerMills π 1 = 1 := by
        rw [discreteLowerMills_apply, Nat.cast_one, one_mul, discreteLowerTail_apply,
          Finset.sum_range_one]
        field_simp [hπ1]
        exact hdb0
      have hM2 : b 1 * discreteLowerMills π 2 = discreteLowerMills π 1 + 1 := by
        have h := birth_mul_lowerMills_succ_sub (b := b) (k := 1) le_rfl hπ
        rw [Nat.cast_one, one_mul] at h
        linarith
      have hd01 : b 1 - b 0 ≤ 1 := hdiff 0 hπ1
      have hM1_nn : 0 ≤ discreteLowerMills π 1 := discreteLowerMills_nonneg (b := b) 1
      have hmul : b 1 * discreteLowerMills π 1 ≤ b 1 * discreteLowerMills π 2 := by nlinarith
      exact le_of_mul_le_mul_left hmul hb1
    | succ r =>
      have hπ2 : π (r + 2) ≠ 0 := IsBirthDeathDetailedBalance.support_contiguous (r + 2) hπ
      have hIH : discreteLowerMills π (r + 1) ≤ discreteLowerMills π (r + 2) :=
        ih (by omega) hπ2
      have hrec1 := birth_mul_lowerMills_succ_sub (b := b) (k := r + 1) (by omega) hπ2
      have hrec2 := birth_mul_lowerMills_succ_sub (b := b) (k := r + 2) (by omega) hπ
      have hd : b (r + 2) - b (r + 1) ≤ 1 := hdiff (r + 1) hπ2
      have hM_nn : 0 ≤ discreteLowerMills π (r + 2) :=
        discreteLowerMills_nonneg (b := b) (r + 2)
      have hb2 : 0 < b (r + 2) := (birth_pos_iff (b := b) hπ2).mpr hπ
      have hr1_nn : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hcast : ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hmul : b (r + 2) * discreteLowerMills π (r + 2) ≤
          b (r + 2) * discreteLowerMills π (r + 3) := by
        nlinarith
      exact le_of_mul_le_mul_left hmul hb2

private lemma birth_le_birth_add_sub
    (hdiff : ∀ j : ℕ, π (j + 1) ≠ 0 → b (j + 1) - b j ≤ 1)
    {k j : ℕ} (hkj : k ≤ j) (hj : π j ≠ 0) :
    b j ≤ b k + ((j - k : ℕ) : ℝ) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkj
  subst hd
  induction d with
  | zero => simp
  | succ d ih =>
    have hj_add : π (k + d + 1) ≠ 0 := by rwa [add_assoc]
    have hjd : π (k + d) ≠ 0 := IsBirthDeathDetailedBalance.support_contiguous (k + d) hj_add
    have h1 := ih (Nat.le_add_right k d) hjd
    have h2 := hdiff (k + d) hj_add
    rw [show k + d - k = d by omega] at h1
    rw [show k + (d + 1) = k + d + 1 from (add_assoc k d 1).symm,
      show k + d + 1 - k = d + 1 by omega]
    push_cast
    linarith

private lemma succ_mul_pi_succ_le
    (hdiff : ∀ j : ℕ, π (j + 1) ≠ 0 → b (j + 1) - b j ≤ 1)
    {k j : ℕ} (hkj : k ≤ j) :
    ((j + 1 : ℕ) : ℝ) * π (j + 1) ≤ (b k + ((j - k : ℕ) : ℝ)) * π j := by
  by_cases hj1 : π (j + 1) = 0
  · rw [hj1, mul_zero]
    by_cases hj0 : π j = 0
    · rw [hj0, mul_zero]
    · have hbj0 : b j = 0 := IsBirthDeathDetailedBalance.birth_zero_of_succ_zero j hj1
      have hle : 0 ≤ b k + ((j - k : ℕ) : ℝ) := by
        linarith [birth_le_birth_add_sub (b := b) hdiff hkj hj0]
      exact mul_nonneg hle (IsBirthDeathDetailedBalance.pi_nonneg j)
  · have hj0 : π j ≠ 0 := IsBirthDeathDetailedBalance.support_contiguous j hj1
    have hdb := (IsBirthDeathDetailedBalance.detailed_balance (π := π) (b := b) j).symm
    push_cast at hdb ⊢
    rw [hdb]
    exact mul_le_mul_of_nonneg_right (birth_le_birth_add_sub (b := b) hdiff hkj hj0)
      (IsBirthDeathDetailedBalance.pi_nonneg j)

/-- Brown--Xia sufficient condition (C4): if `b (j + 1) - b j ≤ 1` for every `j` with
`π (j + 1) ≠ 0`, then at every interior state `k` (`1 ≤ k`, `π (k + 1) ≠ 0`),
`discreteLowerMills π (k + 1) - discreteLowerMills π k ≥ 0` and
`discreteUpperMills π (k + 1) - discreteUpperMills π k ≤ 0`. -/
theorem brownXia_of_birth_diff_le_one
    (hdiff : ∀ j : ℕ, π (j + 1) ≠ 0 → b (j + 1) - b j ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (hπ : π (k + 1) ≠ 0) :
    discreteLowerMills π (k + 1) - discreteLowerMills π k ≥ 0 ∧
      discreteUpperMills π (k + 1) - discreteUpperMills π k ≤ 0 := by
  refine ⟨sub_nonneg.mpr (lowerMills_mono_of_birth_diff_le_one (b := b) hdiff k hk hπ), ?_⟩
  have hfinite : ∀ N : ℕ, k ≤ N →
      -(k : ℝ) * π k ≤ (b k - (k : ℝ)) * (discreteLowerTail π (N + 1) - discreteLowerTail π k) := by
    intro N hkN
    let f : ℕ → ℝ := fun j ↦ (j : ℝ) * π j
    have hsum_f : ∑ j ∈ Finset.Ico k (N + 1), (f (j + 1) - f j) = f (N + 1) - f k := by
      rw [Finset.sum_Ico_eq_sub _ (by omega : k ≤ N + 1),
        Finset.sum_range_sub f (N + 1), Finset.sum_range_sub f k]
      ring
    have hsum_pi : ∑ j ∈ Finset.Ico k (N + 1), (b k - (k : ℝ)) * π j =
        (b k - (k : ℝ)) * (discreteLowerTail π (N + 1) - discreteLowerTail π k) := by
      rw [← Finset.mul_sum, Finset.sum_Ico_eq_sub π (by omega : k ≤ N + 1),
        discreteLowerTail_apply, discreteLowerTail_apply]
    have hterm : ∑ j ∈ Finset.Ico k (N + 1), (f (j + 1) - f j) ≤
        ∑ j ∈ Finset.Ico k (N + 1), (b k - (k : ℝ)) * π j := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hkj : k ≤ j := (Finset.mem_Ico.mp hj).1
      have hsub : ((j - k : ℕ) : ℝ) = (j : ℝ) - (k : ℝ) := Nat.cast_sub hkj
      have hle := succ_mul_pi_succ_le (b := b) hdiff hkj
      rw [hsub] at hle
      dsimp only [f]
      linarith
    rw [hsum_f, hsum_pi] at hterm
    have hfN : 0 ≤ f (N + 1) :=
      mul_nonneg (Nat.cast_nonneg _) (IsBirthDeathDetailedBalance.pi_nonneg (N + 1))
    dsimp only [f] at hterm hfN
    linarith
  have hhasSum : HasSum π 1 :=
    IsBirthDeathDetailedBalance.tsum_pi_eq_one (π := π) ▸
      (IsBirthDeathDetailedBalance.summable_pi (π := π)).hasSum
  have htend_tail : Tendsto (fun N : ℕ ↦ discreteLowerTail π (N + 1)) atTop (𝓝 1) := by
    simpa [discreteLowerTail_apply, Function.comp_def] using
      hhasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have htend_rhs : Tendsto
      (fun N : ℕ ↦ (b k - (k : ℝ)) * (discreteLowerTail π (N + 1) - discreteLowerTail π k))
      atTop (𝓝 ((b k - (k : ℝ)) * (1 - discreteLowerTail π k))) :=
    tendsto_const_nhds.mul (htend_tail.sub tendsto_const_nhds)
  have hlim : -(k : ℝ) * π k ≤ (b k - (k : ℝ)) * (1 - discreteLowerTail π k) :=
    ge_of_tendsto htend_rhs (eventually_atTop.mpr ⟨k, fun N hkN ↦ hfinite N hkN⟩)
  have hQ : 1 - discreteLowerTail π k = π k + discreteUpperTail π (k + 1) := by
    linarith [discreteLowerTail_add_discreteUpperTail (π := π) (b := b) k,
      discreteUpperTail_eq_succ_add (π := π) (b := b) k]
  rw [hQ] at hlim
  have hk0 : 0 < π k := pi_pos_of_le_of_ne_zero (b := b) (Nat.le_succ k) hπ
  have hb : 0 < b k := (birth_pos_iff (b := b) hk0.ne').mpr hπ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdb : ((k + 1 : ℕ) : ℝ) * π (k + 1) = b k * π k := by
    have h := (IsBirthDeathDetailedBalance.detailed_balance (π := π) (b := b) k).symm
    push_cast at h ⊢
    linarith
  rw [sub_nonpos, discreteUpperMills_apply, discreteUpperMills_apply, hdb,
    discreteUpperTail_eq_succ_add (π := π) (b := b) k,
    div_le_div_iff₀ (mul_pos hb hk0) (mul_pos hk_pos hk0)]
  nlinarith

end BrownXiaIncrement

/-! ### 5. Canonical Benchmark Instances and Shifted-Index Witness -/

section BenchmarksAndWitnesses

/-- Geometric probability weights `π k = (1 - p) * p ^ k` on `ℕ`. -/
def geometricWeights (p : ℝ) (k : ℕ) : ℝ := (1 - p) * p ^ k

/-- Linear birth rates `b k = (k + 1) * p` corresponding to `geometricWeights p`. -/
def geometricBirthRate (p : ℝ) (k : ℕ) : ℝ := (k + 1 : ℝ) * p

/-- Definitional equation for `geometricWeights`. -/
theorem geometricWeights_def (p : ℝ) :
    geometricWeights p = fun k : ℕ ↦ (1 - p) * p ^ k := by rfl

/-- Pointwise evaluation of `geometricWeights p k`. -/
@[simp, grind =] theorem geometricWeights_apply (p : ℝ) (k : ℕ) :
    geometricWeights p k = (1 - p) * p ^ k := by rfl

/-- Definitional equation for `geometricBirthRate`. -/
theorem geometricBirthRate_def (p : ℝ) :
    geometricBirthRate p = fun k : ℕ ↦ (k + 1 : ℝ) * p := by rfl

/-- Pointwise evaluation of `geometricBirthRate p k`. -/
@[simp, grind =] theorem geometricBirthRate_apply (p : ℝ) (k : ℕ) :
    geometricBirthRate p k = (k + 1 : ℝ) * p := by rfl

/-- Geometric distributions with parameter `p ∈ (0, 1)` satisfy `IsBirthDeathDetailedBalance`. -/
theorem geometricBirthDeathDetailedBalance {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsBirthDeathDetailedBalance (geometricWeights p) (geometricBirthRate p) where
  pi_zero_pos := by simp only [geometricWeights_apply, pow_zero, mul_one]; linarith
  pi_nonneg k := mul_nonneg (by linarith) (pow_nonneg hp0.le k)
  summable_pi := (summable_geometric_of_lt_one hp0.le hp1).mul_left (1 - p)
  tsum_pi_eq_one := by
    simp only [geometricWeights_apply, tsum_mul_left, tsum_geometric_of_lt_one hp0.le hp1]
    have h1p : (1 - p) ≠ 0 := by linarith
    field_simp
  support_contiguous k _ := mul_ne_zero (by linarith) (pow_ne_zero k hp0.ne')
  detailed_balance k := by simp only [geometricBirthRate_apply, geometricWeights_apply]; ring
  birth_zero_of_succ_zero k hk := by
    exfalso
    rw [geometricWeights_apply] at hk
    exact mul_ne_zero (by linarith) (pow_ne_zero (k + 1) hp0.ne') hk

/-- Geometric birth rates satisfy the Brown--Xia condition `b (j + 1) - b j ≤ 1` and have
vanishing envelope `birthDeathEnvelope (geometricWeights p) k → 0` as `k → ∞`. -/
theorem geometric_brownXia_and_tendsto {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ j : ℕ, geometricWeights p (j + 1) ≠ 0 →
        geometricBirthRate p (j + 1) - geometricBirthRate p j ≤ 1) ∧
      Tendsto (birthDeathEnvelope (geometricWeights p)) atTop (𝓝 0) := by
  have := geometricBirthDeathDetailedBalance hp0 hp1
  refine ⟨fun j _ ↦ by simp only [geometricBirthRate_apply]; push_cast; linarith, ?_⟩
  have hle : ∀ k : ℕ, 1 ≤ k →
      birthDeathEnvelope (geometricWeights p) k ≤ 1 / ((k : ℝ) * (1 - p)) := by
    intro k hk
    have hQ : discreteUpperTail (geometricWeights p) k = p ^ k := by
      rw [discreteUpperTail_apply]
      have hrew : (fun j : ℕ ↦ geometricWeights p (k + j)) =
          fun j : ℕ ↦ ((1 - p) * p ^ k) * p ^ j := by
        funext j; simp only [geometricWeights_apply, pow_add]; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hp0.le hp1]
      have h1p : (1 - p) ≠ 0 := by linarith
      field_simp
    rw [birthDeathEnvelope_apply, hQ, geometricWeights_apply]
    have hF1 : discreteLowerTail (geometricWeights p) k ≤ 1 :=
      discreteLowerTail_le_one (b := geometricBirthRate p) k
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have h1p : (0 : ℝ) < 1 - p := by linarith
    have hpk : p ^ k ≠ 0 := pow_ne_zero k hp0.ne'
    rw [show discreteLowerTail (geometricWeights p) k * p ^ k /
        ((k : ℝ) * ((1 - p) * p ^ k)) =
        discreteLowerTail (geometricWeights p) k / ((k : ℝ) * (1 - p)) by field_simp]
    exact div_le_div_of_nonneg_right hF1 (mul_pos hk_pos h1p).le
  have htend_rhs : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) * (1 - p))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (eventually_atTop.mpr ⟨1, fun k _ ↦
      birthDeathEnvelope_nonneg (b := geometricBirthRate p) k⟩)
    (eventually_atTop.mpr ⟨1, hle⟩)

/-- Concrete non-vacuity witness at `p = 1 / 2`: `IsBirthDeathDetailedBalance` and global
envelope attainment. -/
theorem geometric_half_witness :
    ∃ k : ℕ, 1 ≤ k ∧ geometricWeights (1 / 2) k ≠ 0 ∧
      birthDeathEnvelope (geometricWeights (1 / 2)) k =
        birthDeathSteinFactor (geometricWeights (1 / 2)) := by
  have := geometricBirthDeathDetailedBalance (p := 1 / 2) (by norm_num) (by norm_num)
  have htend := (geometric_brownXia_and_tendsto (p := 1 / 2) (by norm_num) (by norm_num)).2
  exact exists_max_birthDeathEnvelope_of_tendsto_zero (b := geometricBirthRate (1 / 2)) htend
    (by norm_num [geometricWeights])

/-- Four-state finite-support stationary distribution `(20/44, 20/44, 2/44, 2/44, 0, ...)`. -/
def fourStatePi : ℕ → ℝ
  | 0 => 20 / 44
  | 1 => 20 / 44
  | 2 => 2 / 44
  | 3 => 2 / 44
  | _ + 4 => 0

/-- Birth rates `(1, 1/5, 3, 0, ...)` in detailed balance with `fourStatePi`. -/
def fourStateBirth : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 5
  | 2 => 3
  | _ + 3 => 0

/-- `fourStatePi` and `fourStateBirth` satisfy `IsBirthDeathDetailedBalance`. -/
instance fourStateBirthDeathDetailedBalance :
    IsBirthDeathDetailedBalance fourStatePi fourStateBirth where
  pi_zero_pos := by norm_num [fourStatePi]
  pi_nonneg k := by rcases k with _ | _ | _ | _ | k <;> norm_num [fourStatePi]
  summable_pi := by
    refine summable_of_ne_finset_zero (s := Finset.range 4) fun k hk ↦ ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by simp at hk; omega⟩
    rfl
  tsum_pi_eq_one := by
    rw [tsum_eq_sum (s := Finset.range 4) fun k hk ↦ by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by simp at hk; omega⟩
      rfl]
    norm_num [Finset.sum_range_succ, fourStatePi]
  support_contiguous k hk := by
    rcases k with _ | _ | _ | k <;> simp [fourStatePi] at hk ⊢
  detailed_balance k := by
    rcases k with _ | _ | _ | k <;> norm_num [fourStatePi, fourStateBirth]
  birth_zero_of_succ_zero k hk := by
    rcases k with _ | _ | _ | k <;> simp [fourStatePi, fourStateBirth] at hk ⊢

/-- Finite-support witness showing that at `k = 1`, `M_2^- ≥ M_1^-` and `M_2^+ ≤ M_1^+` hold,
and the exact Brown--Xia indicator increment supremum equals `10 / 11` (whereas replacing
`discreteUpperTail π (k + 1)` by `discreteUpperTail π (k + 2)` yields `30 / 44 ≠ 10 / 11` and
`b 1 / 1 = 1 / 5 < 1 / 2 = discreteUpperTail π 3 / discreteUpperTail π 2`). -/
theorem fourState_increment_and_shifted_counterexample :
    (discreteLowerMills fourStatePi 2 - discreteLowerMills fourStatePi 1 ≥ 0 ∧
      discreteUpperMills fourStatePi 2 - discreteUpperMills fourStatePi 1 ≤ 0) ∧
    sSup ((fun A : Set ℕ ↦
        |birthDeathSteinSetSol fourStatePi A 2 - birthDeathSteinSetSol fourStatePi A 1|) ''
      Set.univ) = 10 / 11 ∧
    discreteLowerTail fourStatePi 1 / (1 : ℝ) +
      discreteUpperTail fourStatePi 3 / fourStateBirth 1 = 30 / 44 ∧
    ¬ (fourStateBirth 1 / (1 : ℝ) ≥
      discreteUpperTail fourStatePi 3 / discreteUpperTail fourStatePi 2) := by
  have := fourStateBirthDeathDetailedBalance
  have hQ : ∀ k : ℕ, discreteUpperTail fourStatePi k = 1 - discreteLowerTail fourStatePi k := by
    intro k
    have h := discreteLowerTail_add_discreteUpperTail (π := fourStatePi) (b := fourStateBirth) k
    linarith
  have hmills : discreteLowerMills fourStatePi 2 - discreteLowerMills fourStatePi 1 ≥ 0 ∧
      discreteUpperMills fourStatePi 2 - discreteUpperMills fourStatePi 1 ≤ 0 := by
    rw [discreteLowerMills_apply, discreteLowerMills_apply,
      discreteUpperMills_apply, discreteUpperMills_apply, hQ 1, hQ 2]
    norm_num [discreteLowerTail_apply, Finset.sum_range_succ, fourStatePi]
  refine ⟨hmills, ?_, ?_, ?_⟩
  · rw [brownXia_increment_eq (b := fourStateBirth) (k := 1) le_rfl
      (by norm_num [fourStatePi]) hmills.1 hmills.2, hQ 2]
    norm_num [discreteLowerTail_apply, Finset.sum_range_succ, fourStatePi, fourStateBirth]
  · rw [hQ 3]
    norm_num [discreteLowerTail_apply, Finset.sum_range_succ, fourStatePi, fourStateBirth]
  · rw [hQ 2, hQ 3]
    norm_num [discreteLowerTail_apply, Finset.sum_range_succ, fourStatePi, fourStateBirth]

end BenchmarksAndWitnesses

end ProbabilityTheory
