/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.Magnus
public import TauCeti.Geometry.Lie.Exponential.Matrix.Compatibility
public import TauCeti.Geometry.Lie.Subgroup.Units

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Geometric Lie-Group Integrators: `dexp⁻¹` Truncations, Permanence, and Magnus Quadratures

Numerical time-integration theory for differential equations `Y'(t) = A(t) * Y(t)`
evolving on the units `Rˣ` of a normed real algebra `R` (or a matrix Lie group `G ≤ GL(n, ℝ)`),
and on a state manifold or set `N` acted on by `Rˣ`:

* Finite-order Bernoulli truncations `dexpInvTrunc` of `LieGroup.magnusDexpInv`, unconditionally
  preserving arbitrary real Lie subalgebras without topological closedness, together with geometric
  truncation error bounds on `‖x‖ ≤ r < π`.
* Right-incremental exponential propagators `lieGroupExpStep`, `lieGroupExpRollout`, and
  `lieGroupActionRollout`, proving unconditional closed-subgroup permanence via
  `TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff` as well as orbit and
  invariant preservation under any left group action.
* Blanes–Casas–Ros second-order midpoint Magnus (`magnus2Gen`, `magnus2Step`) and fourth-order
  Magnus (`magnus4Gen`, `magnus4Step`) integrators, closed Lie-subalgebra invariance, $O(h^3)$
  one-step local truncation error, and $O(h^2)$ global convergence against
  `LieGroup.dysonSeries`.

## Main declarations

- `NumericalAnalysis.dexpInvTrunc`, `NumericalAnalysis.dexpInvTrunc_mem`,
  `NumericalAnalysis.norm_magnusDexpInv_sub_dexpInvTrunc_le`: truncated inverse differential
  exponential, arbitrary Lie-subalgebra invariance, and geometric truncation remainder estimate.
- `NumericalAnalysis.lieGroupExpStep`, `NumericalAnalysis.lieGroupExpUnitStep`,
  `NumericalAnalysis.lieGroupExpRollout`, `NumericalAnalysis.lieGroupActionRollout`,
  `NumericalAnalysis.lieGroupExpRollout_mem_of_mem_lieSubalgebra`,
  `NumericalAnalysis.lieGroupActionRollout_invariant`: right-incremental exponential propagators,
  closed Lie-subgroup permanence, and group-orbit / invariant preservation.
- `NumericalAnalysis.magnus2Gen`, `NumericalAnalysis.magnus4Gen`, `NumericalAnalysis.magnus2Step`,
  `NumericalAnalysis.magnus4Step`, `NumericalAnalysis.magnus2Gen_mem`,
  `NumericalAnalysis.magnus4Gen_mem_of_isClosed`, `NumericalAnalysis.norm_magnus2Step_local_le`,
  `NumericalAnalysis.norm_magnus2Rollout_sub_dysonSeries_le`: Blanes–Casas–Ros second- and
  fourth-order Magnus schemes, closed-subalgebra invariance, local defect $O(h^3)$, and global
  convergence $O(h^2)$.

## References

* L. Blanco, F. Jiménez Alburquerque, J. de Lucas, C. Sardón, *Geometry preserving numerical
  methods for physical systems with finite-dimensional Lie algebras*, arXiv:2308.00820 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Manifold MeasureTheory Metric Nat Set Topology
open scoped BigOperators ContDiff Interval LieGroup Manifold NNReal Topology

noncomputable section

/-! ### 1. Truncated Inverse Differential Exponential -/

namespace NumericalAnalysis

section TruncatedDexpInv

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- The `N`-term truncated inverse differential exponential operator
`∑ j ∈ range N, (B_j / j!) • (ad x)^j` on a normed real algebra `R`. -/
def dexpInvTrunc (N : ℕ) (x : R) : R →L[ℝ] R :=
  ∑ j ∈ Finset.range N,
    ((bernoulli j / j.factorial : ℚ) : ℝ) • (TauCeti.Lie.continuousCommutator ℝ x) ^ j

/-- Definitional unfolding of `dexpInvTrunc`. -/
lemma dexpInvTrunc_def (N : ℕ) (x : R) :
    dexpInvTrunc N x =
      ∑ j ∈ Finset.range N,
        ((bernoulli j / j.factorial : ℚ) : ℝ) • (TauCeti.Lie.continuousCommutator ℝ x) ^ j :=
  rfl

/-- Evaluation formula for `dexpInvTrunc`. -/
@[grind =] lemma dexpInvTrunc_apply (N : ℕ) (x a : R) :
    dexpInvTrunc N x a =
      ∑ j ∈ Finset.range N,
        ((bernoulli j / j.factorial : ℚ) : ℝ) • ((TauCeti.Lie.continuousCommutator ℝ x) ^ j) a := by
  simp [dexpInvTrunc]

/-- Zeroth-order truncation vanishes identically. -/
@[simp] lemma dexpInvTrunc_zero_order (x a : R) : dexpInvTrunc 0 x a = 0 := by
  simp [dexpInvTrunc_apply]

/-- First-order truncation is the identity: `dexpInvTrunc 1 x a = a`. -/
@[simp] lemma dexpInvTrunc_one_order (x a : R) : dexpInvTrunc 1 x a = a := by
  simp [dexpInvTrunc_apply]

/-- Second-order truncation: `dexpInvTrunc 2 x a = a - (1 / 2) • (x * a - a * x)`. -/
theorem dexpInvTrunc_two_order (x a : R) :
    dexpInvTrunc 2 x a = a - (1 / 2 : ℝ) • (x * a - a * x) := by
  simp only [dexpInvTrunc_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, pow_one, bernoulli_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Rat.cast_one, one_smul, bernoulli_one, Nat.factorial_one,
    TauCeti.Lie.continuousCommutator_apply, one_apply_eq_self]
  push_cast
  norm_num
  module

/-- Third-order truncation (used in classical RKMK4):
`dexpInvTrunc 3 x a = a - (1 / 2) • [x, a] + (1 / 12) • [x, [x, a]]`. -/
theorem dexpInvTrunc_three_order (x a : R) :
    dexpInvTrunc 3 x a =
      a - (1 / 2 : ℝ) • (x * a - a * x) +
        (1 / 12 : ℝ) • (x * (x * a - a * x) - (x * a - a * x) * x) := by
  have hB2 : bernoulli 2 = 1 / 6 := by simp [bernoulli_two]
  simp only [dexpInvTrunc_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, pow_one, bernoulli_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Rat.cast_one, one_smul, bernoulli_one, Nat.factorial_one, hB2, Nat.factorial_two, pow_two,
    one_apply_eq_self, mul_apply_eq_comp, TauCeti.Lie.continuousCommutator_apply]
  push_cast
  norm_num
  module

private lemma continuousCommutator_pow_apply_eq_zero_of_commute {x a : R}
    (hcomm : Commute x a) : ∀ {j : ℕ}, 1 ≤ j →
      ((TauCeti.Lie.continuousCommutator ℝ x) ^ j) a = 0
  | 0, hj => absurd hj (by omega)
  | 1, _ => by simp [TauCeti.Lie.continuousCommutator_apply, sub_eq_zero.mpr hcomm.eq]
  | j + 2, _ => by
    have ih := continuousCommutator_pow_apply_eq_zero_of_commute hcomm (j := j + 1) (by omega)
    rw [_root_.pow_succ', mul_apply_eq_comp, ih, map_zero]

/-- Whenever `[x, a] = 0` and `1 ≤ N`, `dexpInvTrunc N x a = a`. -/
theorem dexpInvTrunc_of_commute {N : ℕ} (hN : 1 ≤ N) {x a : R} (hcomm : Commute x a) :
    dexpInvTrunc N x a = a := by
  rw [dexpInvTrunc_apply, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    rw [continuousCommutator_pow_apply_eq_zero_of_commute hcomm (Nat.one_le_iff_ne_zero.mpr hj0),
      smul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr hN) h0

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Unconditional Lie-subalgebra invariance of `dexpInvTrunc N x a` for every real Lie
subalgebra `g ≤ R` (requiring no topological closedness). -/
theorem dexpInvTrunc_mem (g : LieSubalgebra ℝ R) {N : ℕ} {x a : R} (hx : x ∈ g) (ha : a ∈ g) :
    dexpInvTrunc N x a ∈ g := by
  have had_pow : ∀ j : ℕ, ((TauCeti.Lie.continuousCommutator ℝ x) ^ j) a ∈ g := by
    intro j
    induction j with
    | zero => simpa using ha
    | succ j ih =>
      rw [_root_.pow_succ', mul_apply_eq_comp, TauCeti.Lie.continuousCommutator_apply]
      exact g.lie_mem hx ih
  rw [dexpInvTrunc_apply]
  exact g.toSubmodule.sum_mem fun j _ ↦ g.smul_mem _ (had_pow j)

/-- Geometric truncation error bound for `magnusDexpInv x a - dexpInvTrunc N x a` on any closed ball
`‖x‖ ≤ r < π` in a Banach algebra `R`:
`‖magnusDexpInv x a - dexpInvTrunc N x a‖ ≤ (4 / (1 - r / π)) * (‖x‖ / π) ^ N * ‖a‖`. -/
theorem norm_magnusDexpInv_sub_dexpInvTrunc_le [CompleteSpace R] {r : ℝ}
    (hr : r < Real.pi) {x : R} (hx : ‖x‖ ≤ r) (N : ℕ) (a : R) :
    ‖LieGroup.magnusDexpInv x a - dexpInvTrunc N x a‖ ≤
      (4 / (1 - r / Real.pi)) * (‖x‖ / Real.pi) ^ N * ‖a‖ := by
  have had : ‖TauCeti.Lie.continuousCommutator ℝ x‖ < 2 * Real.pi :=
    (LieGroup.norm_continuousCommutator_le x).trans_lt (by linarith)
  have hsum_op := NormedSpace.summable_bernoulliDivExpSubOne had
  have hsum : Summable fun j : ℕ ↦ ((bernoulli j / j.factorial : ℚ) : ℝ) •
      ((TauCeti.Lie.continuousCommutator ℝ x) ^ j) a :=
    hsum_op.mapL (ContinuousLinearMap.apply ℝ R a)
  have hdiff : LieGroup.magnusDexpInv x a - dexpInvTrunc N x a =
      ∑' n : ℕ, ((bernoulli (n + N) / (n + N).factorial : ℚ) : ℝ) •
        ((TauCeti.Lie.continuousCommutator ℝ x) ^ (n + N)) a := by
    rw [LieGroup.magnusDexpInv_def, NormedSpace.bernoulliDivExpSubOne_def]
    change (ContinuousLinearMap.apply ℝ R a)
        (∑' j : ℕ, ((bernoulli j / j.factorial : ℚ) : ℝ) •
          (TauCeti.Lie.continuousCommutator ℝ x) ^ j) - dexpInvTrunc N x a = _
    rw [(ContinuousLinearMap.apply ℝ R a).map_tsum hsum_op, dexpInvTrunc_apply]
    simp_rw [ContinuousLinearMap.apply_apply, smul_apply]
    rw [← hsum.sum_add_tsum_nat_add N]
    abel
  have hq : ‖‖x‖ / Real.pi‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_lt_one Real.pi_pos]
    exact hx.trans_lt hr
  have hgeom : HasSum (fun n : ℕ ↦ 4 * (‖x‖ / Real.pi) ^ N * ‖a‖ * (‖x‖ / Real.pi) ^ n)
      (4 * (‖x‖ / Real.pi) ^ N * ‖a‖ * (1 - ‖x‖ / Real.pi)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hq).mul_left _
  have hpow_le : ∀ k : ℕ,
      ‖((TauCeti.Lie.continuousCommutator ℝ x) ^ k) a‖ ≤ (2 * ‖x‖) ^ k * ‖a‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [_root_.pow_succ', mul_apply_eq_comp, _root_.pow_succ']
      refine ((TauCeti.Lie.continuousCommutator ℝ x).le_opNorm _).trans ?_
      calc
        ‖TauCeti.Lie.continuousCommutator ℝ x‖ *
            ‖((TauCeti.Lie.continuousCommutator ℝ x) ^ k) a‖
            ≤ (2 * ‖x‖) * ((2 * ‖x‖) ^ k * ‖a‖) :=
          mul_le_mul (LieGroup.norm_continuousCommutator_le x) ih (norm_nonneg _)
            (by positivity)
        _ = 2 * ‖x‖ * (2 * ‖x‖) ^ k * ‖a‖ := by ring
  have hterm (n : ℕ) :
      ‖((bernoulli (n + N) / (n + N).factorial : ℚ) : ℝ) •
          ((TauCeti.Lie.continuousCommutator ℝ x) ^ (n + N)) a‖ ≤
        4 * (‖x‖ / Real.pi) ^ N * ‖a‖ * (‖x‖ / Real.pi) ^ n := by
    rw [norm_smul, Real.norm_eq_abs]
    have hB : |((bernoulli (n + N) / (n + N).factorial : ℚ) : ℝ)| ≤
        4 / (2 * Real.pi) ^ (n + N) := by
      have hb := NormedSpace.abs_bernoulli_div_factorial_le (n + N)
      rw [inv_pow, ← div_eq_mul_inv] at hb
      simpa only [Rat.cast_div, Rat.cast_natCast] using hb
    have hpow := hpow_le (n + N)
    calc
      |((bernoulli (n + N) / (n + N).factorial : ℚ) : ℝ)| *
          ‖((TauCeti.Lie.continuousCommutator ℝ x) ^ (n + N)) a‖
          ≤ (4 / (2 * Real.pi) ^ (n + N)) * ((2 * ‖x‖) ^ (n + N) * ‖a‖) :=
        mul_le_mul hB hpow (norm_nonneg _) (by positivity)
      _ = 4 * (‖x‖ / Real.pi) ^ (n + N) * ‖a‖ := by
        rw [div_pow, mul_pow, mul_pow]
        have hpi0 : Real.pi ^ (n + N) ≠ 0 := (pow_pos Real.pi_pos _).ne'
        have h20 : (2 : ℝ) ^ (n + N) ≠ 0 := by positivity
        field_simp [hpi0, h20]
      _ = 4 * (‖x‖ / Real.pi) ^ N * ‖a‖ * (‖x‖ / Real.pi) ^ n := by
        rw [add_comm n N, pow_add]; ring
  rw [hdiff]
  refine (tsum_of_norm_bounded hgeom hterm).trans ?_
  have hden_pos : 0 < 1 - r / Real.pi := by
    linarith [div_lt_one Real.pi_pos |>.mpr hr]
  have hden_le : 1 - r / Real.pi ≤ 1 - ‖x‖ / Real.pi := by
    have : ‖x‖ / Real.pi ≤ r / Real.pi := div_le_div_of_nonneg_right hx Real.pi_pos.le
    linarith
  calc
    4 * (‖x‖ / Real.pi) ^ N * ‖a‖ * (1 - ‖x‖ / Real.pi)⁻¹
        ≤ 4 * (‖x‖ / Real.pi) ^ N * ‖a‖ * (1 - r / Real.pi)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (inv_anti₀ hden_pos hden_le)
    _ = 4 / (1 - r / Real.pi) * (‖x‖ / Real.pi) ^ N * ‖a‖ := by
          rw [div_eq_mul_inv]; ring

end TruncatedDexpInv

/-! ### 2. Geometric Exponential Group Propagators and Subgroup Permanence -/

section GeometricStep

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- Right-incremental exponential group propagator `Y ↦ exp(Ω t h) * Y` on `R`. -/
def lieGroupExpStep (Ω : ℝ → ℝ → R) (t h : ℝ) (Y : R) : R :=
  NormedSpace.exp (Ω t h) * Y

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
@[simp, grind =] lemma lieGroupExpStep_apply (Ω : ℝ → ℝ → R) (t h : ℝ) (Y : R) :
    lieGroupExpStep Ω t h Y = NormedSpace.exp (Ω t h) * Y := rfl

/-- Right-incremental exponential group propagator lifted to the unit group `Rˣ`. -/
def lieGroupExpUnitStep (Ω : ℝ → ℝ → R) (t h : ℝ) (Y : Rˣ) : Rˣ :=
  TauCeti.expUnit (Ω t h) * Y

@[simp, grind =] lemma lieGroupExpUnitStep_coe (Ω : ℝ → ℝ → R) (t h : ℝ) (Y : Rˣ) :
    ((lieGroupExpUnitStep Ω t h Y : Rˣ) : R) = lieGroupExpStep Ω t h (Y : R) := by
  simp [lieGroupExpUnitStep, lieGroupExpStep]

/-- Fixed-step rollout on `Rˣ` generated by `Y_{k+1} = expUnit (Ω (t₀ + k h) h) * Y_k`. -/
def lieGroupExpRollout (Ω : ℝ → ℝ → R) (t₀ h : ℝ) (Y₀ : Rˣ) : ℕ → Rˣ
  | 0 => Y₀
  | k + 1 => lieGroupExpUnitStep Ω (t₀ + k * h) h (lieGroupExpRollout Ω t₀ h Y₀ k)

@[simp, grind =] lemma lieGroupExpRollout_zero (Ω : ℝ → ℝ → R) (t₀ h : ℝ) (Y₀ : Rˣ) :
    lieGroupExpRollout Ω t₀ h Y₀ 0 = Y₀ := rfl

@[simp, grind =] lemma lieGroupExpRollout_succ (Ω : ℝ → ℝ → R) (t₀ h : ℝ) (Y₀ : Rˣ) (k : ℕ) :
    lieGroupExpRollout Ω t₀ h Y₀ (k + 1) =
      TauCeti.expUnit (Ω (t₀ + k * h) h) * lieGroupExpRollout Ω t₀ h Y₀ k := rfl

/-- State-space rollout on `N` generated by `x_{k+1} = act (expUnit (Ω (t₀ + k h) h)) x_k`. -/
def lieGroupActionRollout (Ω : ℝ → ℝ → R) (t₀ h : ℝ) {N : Type*}
    (act : Rˣ → N → N) (x₀ : N) : ℕ → N
  | 0 => x₀
  | k + 1 => act (TauCeti.expUnit (Ω (t₀ + k * h) h)) (lieGroupActionRollout Ω t₀ h act x₀ k)

@[simp, grind =] lemma lieGroupActionRollout_zero (Ω : ℝ → ℝ → R) (t₀ h : ℝ) {N : Type*}
    (act : Rˣ → N → N) (x₀ : N) :
    lieGroupActionRollout Ω t₀ h act x₀ 0 = x₀ := rfl

@[simp, grind =] lemma lieGroupActionRollout_succ (Ω : ℝ → ℝ → R) (t₀ h : ℝ) {N : Type*}
    (act : Rˣ → N → N) (x₀ : N) (k : ℕ) :
    lieGroupActionRollout Ω t₀ h act x₀ (k + 1) =
      act (TauCeti.expUnit (Ω (t₀ + k * h) h)) (lieGroupActionRollout Ω t₀ h act x₀ k) := rfl

/-- Under a left `Rˣ`-action `[MulAction Rˣ N]`, `lieGroupActionRollout` coincides with the group
rollout acting on the initial point `x₀`. -/
theorem lieGroupActionRollout_eq_smul {N : Type*} [MulAction Rˣ N]
    (Ω : ℝ → ℝ → R) (t₀ h : ℝ) (x₀ : N) : ∀ k : ℕ,
      lieGroupActionRollout Ω t₀ h (· • ·) x₀ k = (lieGroupExpRollout Ω t₀ h 1 k) • x₀
  | 0 => by rw [lieGroupActionRollout_zero, lieGroupExpRollout_zero, one_smul]
  | k + 1 => by
    rw [lieGroupActionRollout_succ, lieGroupActionRollout_eq_smul Ω t₀ h x₀ k,
      ← mul_smul, lieGroupExpRollout_succ]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Closed Lie-Subgroup Permanence**: if `K ≤ Rˣ` is a closed subgroup of units of a
finite-dimensional normed real algebra and every increment `Ω (t₀ + k h) h` (`k < M`) lies in
`lieSubalgebraOfSubgroup K`, then every iterate `Y_k` (`k ≤ M`) stays in `K`. -/
theorem lieGroupExpRollout_mem_of_mem_lieSubalgebra [FiniteDimensional ℝ R]
    {K : Subgroup Rˣ} (hK : IsClosed (K : Set Rˣ))
    {Ω : ℝ → ℝ → R} {t₀ h : ℝ} {Y₀ : Rˣ} {M : ℕ} (hY₀ : Y₀ ∈ K)
    (hΩ : ∀ k < M,
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm (Ω (t₀ + k * h) h) ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) K) :
    ∀ k ≤ M, lieGroupExpRollout Ω t₀ h Y₀ k ∈ K := by
  intro k hk
  induction k with
  | zero => exact hY₀
  | succ m ih =>
    rw [lieGroupExpRollout_succ]
    have hstep : TauCeti.expUnit (Ω (t₀ + m * h) h) ∈ K := by
      have hmem := (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
        (K := K) hK (Ω (t₀ + m * h) h)).mp (hΩ m (Nat.lt_of_succ_le hk))
      simpa using hmem 1
    exact K.mul_mem hstep (ih (Nat.le_of_succ_le hk))

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Group-Orbit and Invariant Preservation**: if `Y_k ∈ K` for all `k ≤ M`, then the action
rollout stays in the `K`-orbit of `x₀` and preserves every `K`-invariant functional `I : N → Z`. -/
theorem lieGroupActionRollout_invariant [FiniteDimensional ℝ R]
    {K : Subgroup Rˣ} (hK : IsClosed (K : Set Rˣ))
    {N Z : Type*} [MulAction Rˣ N] {x₀ : N} (I : N → Z) (hI : ∀ g ∈ K, I (g • x₀) = I x₀)
    {Ω : ℝ → ℝ → R} {t₀ h : ℝ} {M : ℕ}
    (hΩ : ∀ k < M,
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := R)).symm (Ω (t₀ + k * h) h) ∈
        TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, R)) K) :
    ∀ k ≤ M,
      (∃ g ∈ K, lieGroupActionRollout Ω t₀ h (· • ·) x₀ k = g • x₀) ∧
        I (lieGroupActionRollout Ω t₀ h (· • ·) x₀ k) = I x₀ := by
  intro k hk
  have hgK : lieGroupExpRollout Ω t₀ h 1 k ∈ K :=
    lieGroupExpRollout_mem_of_mem_lieSubalgebra hK K.one_mem hΩ k hk
  refine ⟨⟨lieGroupExpRollout Ω t₀ h 1 k, hgK,
    lieGroupActionRollout_eq_smul Ω t₀ h x₀ k⟩, ?_⟩
  rw [lieGroupActionRollout_eq_smul Ω t₀ h x₀ k]
  exact hI _ hgK

end GeometricStep

section MatrixSubgroupPermanence

open scoped Matrix Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Matrix Lie-group specialization on `GL(n, ℝ)`: if a closed subgroup `K ≤ GL(n, ℝ)` contains all
one-parameter exponentials generated by `Ω (t₀ + k h) h`, every rollout starting in `K` remains
inside `K`. -/
theorem lieGroupExpRollout_mem_matrixSubgroup {n : Type*} [Fintype n] [DecidableEq n]
    {K : Subgroup (Matrix.GeneralLinearGroup n ℝ)}
    (hK : IsClosed (K : Set (Matrix.GeneralLinearGroup n ℝ)))
    {Ω : ℝ → ℝ → Matrix n n ℝ} {t₀ h : ℝ} {Y₀ : Matrix.GeneralLinearGroup n ℝ} {M : ℕ}
    (hY₀ : Y₀ ∈ K)
    (hΩ : ∀ k < M, ∀ s : ℝ,
      ((lieExp ((unitsLieAlgebraEquiv (R := Matrix n n ℝ)).symm
        (s • Ω (t₀ + k * h) h)) : Matrix.GeneralLinearGroup n ℝ)) ∈ K) :
    ∀ k ≤ M, lieGroupExpRollout Ω t₀ h Y₀ k ∈ K := by
  let _ : CompleteSpace (Matrix n n ℝ) := FiniteDimensional.completeSpace ℝ _
  refine lieGroupExpRollout_mem_of_mem_lieSubalgebra hK hY₀ (fun k hk ↦ ?_)
  rw [TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff (K := K) hK]
  intro s
  have hcoe : (TauCeti.expUnit (s • Ω (t₀ + k * h) h) : Matrix.GeneralLinearGroup n ℝ) =
      lieExp ((unitsLieAlgebraEquiv (R := Matrix n n ℝ)).symm (s • Ω (t₀ + k * h) h)) := by
    ext i j
    rw [TauCeti.expUnit_coe, lieExp_generalLinearGroup_coe]
    rfl
  rw [hcoe]
  exact hΩ k hk s

end MatrixSubgroupPermanence

/-! ### 3. Blanes–Casas–Ros Magnus Integrators and Global Order-2 Convergence -/

section MagnusIntegrators

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- Blanes–Casas–Ros second-order midpoint Magnus generator `Ω^{[2]}(t, h) = h • A(t + h / 2)`. -/
def magnus2Gen (A : ℝ → R) (t h : ℝ) : R :=
  h • A (t + h / 2)

omit [CompleteSpace R] in
@[simp, grind =] lemma magnus2Gen_apply (A : ℝ → R) (t h : ℝ) :
    magnus2Gen A t h = h • A (t + h / 2) := rfl

/-- Blanes–Casas–Ros fourth-order Magnus generator
`h • A(t + h/2) + (h^3 / 24) • A''(t + h/2) - (h^3 / 12) • [A(t + h/2), A'(t + h/2)]`. -/
def magnus4Gen (A A' A'' : ℝ → R) (t h : ℝ) : R :=
  let t₂ := t + h / 2
  h • A t₂ + (h ^ 3 / 24) • A'' t₂ - (h ^ 3 / 12) • (A t₂ * A' t₂ - A' t₂ * A t₂)

omit [CompleteSpace R] in
lemma magnus4Gen_def (A A' A'' : ℝ → R) (t h : ℝ) :
    magnus4Gen A A' A'' t h =
      h • A (t + h / 2) + (h ^ 3 / 24) • A'' (t + h / 2) -
        (h ^ 3 / 12) • (A (t + h / 2) * A' (t + h / 2) - A' (t + h / 2) * A (t + h / 2)) :=
  rfl

/-- One-step midpoint Magnus update `Y ↦ exp (h • A(t + h / 2)) * Y`. -/
def magnus2Step (A : ℝ → R) (t h : ℝ) (Y : R) : R :=
  lieGroupExpStep (magnus2Gen A) t h Y

omit [CompleteSpace R] in
@[simp, grind =] lemma magnus2Step_apply (A : ℝ → R) (t h : ℝ) (Y : R) :
    magnus2Step A t h Y = NormedSpace.exp (h • A (t + h / 2)) * Y := rfl

/-- Fixed-step rollout of the second-order midpoint Magnus method in `R`. -/
def magnus2Rollout (A : ℝ → R) (t₀ h : ℝ) (Y₀ : R) : ℕ → R
  | 0 => Y₀
  | k + 1 => magnus2Step A (t₀ + k * h) h (magnus2Rollout A t₀ h Y₀ k)

omit [CompleteSpace R] in
@[simp, grind =] lemma magnus2Rollout_zero (A : ℝ → R) (t₀ h : ℝ) (Y₀ : R) :
    magnus2Rollout A t₀ h Y₀ 0 = Y₀ := rfl

omit [CompleteSpace R] in
@[simp, grind =] lemma magnus2Rollout_succ (A : ℝ → R) (t₀ h : ℝ) (Y₀ : R) (k : ℕ) :
    magnus2Rollout A t₀ h Y₀ (k + 1) =
      magnus2Step A (t₀ + k * h) h (magnus2Rollout A t₀ h Y₀ k) := rfl

/-- One-step fourth-order Blanes–Casas–Ros Magnus update. -/
def magnus4Step (A A' A'' : ℝ → R) (t h : ℝ) (Y : R) : R :=
  lieGroupExpStep (magnus4Gen A A' A'') t h Y

omit [CompleteSpace R] in
@[simp, grind =] lemma magnus4Step_apply (A A' A'' : ℝ → R) (t h : ℝ) (Y : R) :
    magnus4Step A A' A'' t h Y = NormedSpace.exp (magnus4Gen A A' A'' t h) * Y := rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
omit [CompleteSpace R] in
/-- The midpoint Magnus generator lies in any real Lie subalgebra containing `A(t + h / 2)`. -/
theorem magnus2Gen_mem (g : LieSubalgebra ℝ R) {A : ℝ → R} {t h : ℝ} (hA : A (t + h / 2) ∈ g) :
    magnus2Gen A t h ∈ g :=
  g.smul_mem h hA

attribute [local instance 100] LieRing.ofAssociativeRing in
omit [CompleteSpace R] in
private lemma hasDerivAt_mem_of_isClosed (g : LieSubalgebra ℝ R) (hg : IsClosed (g : Set R))
    {f : ℝ → R} {f' : R} {t : ℝ} (hf : ∀ s : ℝ, f s ∈ g) (hd : HasDerivAt f f' t) :
    f' ∈ g := by
  have htend := hd.tendsto_slope_zero_right
  have hmem : ∀ᶠ s : ℝ in 𝓝[>] 0, s⁻¹ • (f (t + s) - f t) ∈ (g : Set R) :=
    Eventually.of_forall fun s ↦ g.smul_mem s⁻¹ (g.sub_mem (hf (t + s)) (hf t))
  exact hg.mem_of_tendsto htend hmem

attribute [local instance 100] LieRing.ofAssociativeRing in
omit [CompleteSpace R] in
/-- The fourth-order Blanes–Casas–Ros generator lies in any closed real Lie subalgebra `g ≤ R`
containing `A(s)` everywhere on `ℝ`. -/
theorem magnus4Gen_mem_of_isClosed (g : LieSubalgebra ℝ R) (hg : IsClosed (g : Set R))
    {A A' A'' : ℝ → R} (hA : ∀ s : ℝ, A s ∈ g)
    (hA' : ∀ s : ℝ, HasDerivAt A (A' s) s) (t h : ℝ)
    (hA'' : HasDerivAt A' (A'' (t + h / 2)) (t + h / 2)) :
    magnus4Gen A A' A'' t h ∈ g := by
  have h0 : A (t + h / 2) ∈ g := hA (t + h / 2)
  have h1_all : ∀ s : ℝ, A' s ∈ g := fun s ↦ hasDerivAt_mem_of_isClosed g hg hA (hA' s)
  have h1 : A' (t + h / 2) ∈ g := h1_all (t + h / 2)
  have h2 : A'' (t + h / 2) ∈ g := hasDerivAt_mem_of_isClosed g hg h1_all hA''
  rw [magnus4Gen_def]
  exact g.sub_mem (g.add_mem (g.smul_mem _ h0) (g.smul_mem _ h2))
    (g.smul_mem _ (g.lie_mem h0 h1))

/-- Closed-ball Lipschitz estimate `‖exp u - exp v‖ ≤ exp r * ‖u - v‖` for `‖u‖ ≤ r, ‖v‖ ≤ r`. -/
theorem norm_exp_sub_exp_le {u v : R} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖NormedSpace.exp u - NormedSpace.exp v‖ ≤ Real.exp r * ‖u - v‖ := by
  have hr : 0 ≤ r := (norm_nonneg u).trans hu
  have hsum_u := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) u
  have hsum_v := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) v
  have hsub := hsum_u.sub hsum_v
  have hterm : ∀ n : ℕ, ‖(n ! : ℝ)⁻¹ • u ^ n - (n ! : ℝ)⁻¹ • v ^ n‖ ≤
      ((n : ℝ) * r ^ (n - 1) / (n ! : ℝ)) * ‖u - v‖ := by
    intro n
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow : ‖u ^ n - v ^ n‖ ≤ (n : ℝ) * r ^ (n - 1) * ‖u - v‖ := by
      cases n with
      | zero => simp
      | succ k =>
        have htel : u ^ (k + 1) - v ^ (k + 1) =
            ∑ i ∈ Finset.range (k + 1), u ^ i * (u - v) * v ^ (k - i) := by
          clear * -
          induction k with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, _root_.pow_succ u, _root_.pow_succ v]
            calc
              u ^ (m + 1) * u - v ^ (m + 1) * v
                  = u ^ (m + 1) * (u - v) + (u ^ (m + 1) - v ^ (m + 1)) * v := by noncomm_ring
              _ = u ^ (m + 1) * (u - v) +
                    (∑ i ∈ Finset.range (m + 1), u ^ i * (u - v) * v ^ (m - i)) * v := by
                  rw [ih]
              _ = (∑ i ∈ Finset.range (m + 1), u ^ i * (u - v) * v ^ (m + 1 - i)) +
                    u ^ (m + 1) * (u - v) * v ^ (m + 1 - (m + 1)) := by
                  rw [Nat.sub_self, pow_zero, mul_one, Finset.sum_mul,
                    add_comm (u ^ (m + 1) * (u - v))]
                  refine congrArg (· + _) (Finset.sum_congr rfl fun i hi ↦ ?_)
                  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                  rw [mul_assoc, ← _root_.pow_succ, Nat.sub_add_comm him]
              _ = _ := by rw [add_comm]
        rw [htel]
        refine (norm_sum_le _ _).trans ?_
        have hitem : ∀ i ∈ Finset.range (k + 1),
            ‖u ^ i * (u - v) * v ^ (k - i)‖ ≤ r ^ k * ‖u - v‖ := fun i hi ↦ by
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rcases eq_or_ne i 0 with hi0 | hi0 <;> rcases eq_or_ne i k with hik_eq | hne
          · subst hi0 hik_eq
            simp
          · subst hi0
            have hk0 : 0 < k := Nat.pos_of_ne_zero hne.symm
            simp only [pow_zero, one_mul, Nat.sub_zero]
            calc
              ‖(u - v) * v ^ k‖ ≤ ‖u - v‖ * ‖v ^ k‖ := norm_mul_le _ _
              _ ≤ ‖u - v‖ * r ^ k := by
                gcongr
                exact (norm_pow_le' _ hk0).trans (pow_le_pow_left₀ (norm_nonneg _) hv _)
              _ = r ^ k * ‖u - v‖ := by ring
          · subst hik_eq
            simp only [Nat.sub_self, pow_zero, mul_one]
            calc
              ‖u ^ i * (u - v)‖ ≤ ‖u ^ i‖ * ‖u - v‖ := norm_mul_le _ _
              _ ≤ r ^ i * ‖u - v‖ := by
                gcongr
                exact (norm_pow_le' _ (Nat.pos_of_ne_zero hi0)).trans
                  (pow_le_pow_left₀ (norm_nonneg _) hu _)
          · have hki : 0 < k - i := Nat.sub_pos_of_lt (lt_of_le_of_ne hik hne)
            calc
              ‖u ^ i * (u - v) * v ^ (k - i)‖
                  ≤ ‖u ^ i‖ * ‖u - v‖ * ‖v ^ (k - i)‖ :=
                    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
                      (norm_mul_le _ _) (norm_nonneg _))
              _ ≤ r ^ i * ‖u - v‖ * r ^ (k - i) := by
                    gcongr
                    · exact (norm_pow_le' _ (Nat.pos_of_ne_zero hi0)).trans
                        (pow_le_pow_left₀ (norm_nonneg _) hu _)
                    · exact (norm_pow_le' _ hki).trans
                        (pow_le_pow_left₀ (norm_nonneg _) hv _)
              _ = (r ^ i * r ^ (k - i)) * ‖u - v‖ := by ring
              _ = r ^ k * ‖u - v‖ := by rw [← pow_add, Nat.add_sub_of_le hik]
        refine (Finset.sum_le_sum hitem).trans ?_
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
          Nat.add_sub_cancel]
        exact le_of_eq (by ring)
    calc
      (n ! : ℝ)⁻¹ * ‖u ^ n - v ^ n‖ ≤ (n ! : ℝ)⁻¹ * ((n : ℝ) * r ^ (n - 1) * ‖u - v‖) := by
        gcongr
      _ = ((n : ℝ) * r ^ (n - 1) / (n ! : ℝ)) * ‖u - v‖ := by ring
  have hsum_bound : HasSum (fun n : ℕ ↦ ((n : ℝ) * r ^ (n - 1) / (n ! : ℝ)) * ‖u - v‖)
      (Real.exp r * ‖u - v‖) := by
    have hshift : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n / ((n + 1)! : ℝ) * ‖u - v‖)
        (Real.exp r * ‖u - v‖) := by
      have hrexp : HasSum (fun n : ℕ ↦ r ^ n / (n ! : ℝ) * ‖u - v‖) (Real.exp r * ‖u - v‖) := by
        simpa [Real.exp_eq_exp_ℝ] using
          (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) r).mul_right ‖u - v‖
      refine hrexp.congr_fun fun n ↦ ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    rw [← hasSum_nat_add_iff' 1]
    simpa [zero_add] using hshift
  rw [← hsub.tsum_eq]
  exact tsum_of_norm_bounded hsum_bound hterm

omit [CompleteSpace R] in
private lemma norm_le_of_deriv_boundary {G G' : ℝ → R} {B B' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hG0 : G 0 = 0) (hB0 : B 0 = 0)
    (hG_cont : ContinuousOn G (Icc 0 b))
    (hG_deriv : ∀ t ∈ Ico 0 b, HasDerivWithinAt G (G' t) (Ici t) t)
    (hB : ∀ t : ℝ, HasDerivAt B (B' t) t)
    (hbound : ∀ t ∈ Ico 0 b, ‖G' t‖ ≤ B' t) :
    ‖G b‖ ≤ B b :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary hG_cont hG_deriv (by simp [hG0, hB0])
    hB hbound ⟨hb, le_rfl⟩

/-- Second-order midpoint quadrature error: for `0 ≤ h` and a twice-differentiable curve
`f : ℝ → R` on `[0, h]` with `‖f''(s)‖ ≤ M₂`,
`‖(∫ s in 0..h, f s) - h • f (h / 2)‖ ≤ (M₂ / 24) * h ^ 3`. -/
theorem norm_integral_sub_midpoint_le {f f' f'' : ℝ → R} {h M₂ : ℝ} (hh : 0 ≤ h)
    (hf_cont : ContinuousOn f (Icc 0 h))
    (hf' : ∀ s ∈ Ioo 0 h, HasDerivAt f (f' s) s)
    (hf''_deriv : ∀ s ∈ Ioo 0 h, HasDerivWithinAt f' (f'' s) (Icc 0 h) s)
    (hM₂ : ∀ s ∈ Icc 0 h, ‖f'' s‖ ≤ M₂) :
    ‖(∫ s in (0 : ℝ)..h, f s) - h • f (h / 2)‖ ≤ M₂ / 24 * h ^ 3 := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp
  have hf_int : IntervalIntegrable f volume 0 h := hf_cont.intervalIntegrable_of_Icc hh_pos.le
  have hsub_uIcc : ∀ {x y : ℝ}, x ∈ Icc 0 h → y ∈ Icc 0 h → uIcc x y ⊆ uIcc 0 h :=
    fun hx hy ↦ uIcc_subset_Icc
      (by simpa [min_eq_left hh_pos.le, max_eq_right hh_pos.le] using hx)
      (by simpa [min_eq_left hh_pos.le, max_eq_right hh_pos.le] using hy)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hh_pos.le⟩)
  have hG2_le : ∀ u ∈ Ico 0 (h / 2), ‖f (h / 2 + u) + f (h / 2 - u) - (2 : ℝ) • f (h / 2)‖ ≤
      M₂ * u ^ 2 := by
    intro u hu
    let G2 : ℝ → R := fun v ↦ f (h / 2 + v) + f (h / 2 - v) - (2 : ℝ) • f (h / 2)
    have hcont2 : ContinuousOn G2 (Icc 0 u) := by
      have hm1 : ContinuousOn (fun v ↦ f (h / 2 + v)) (Icc 0 u) :=
        hf_cont.comp (continuous_const.add continuous_id).continuousOn
          fun v hv ↦ ⟨by linarith [hv.1], by linarith [hv.2, hu.2]⟩
      have hm2 : ContinuousOn (fun v ↦ f (h / 2 - v)) (Icc 0 u) :=
        hf_cont.comp (continuous_const.sub continuous_id).continuousOn
          fun v hv ↦ ⟨by linarith [hv.2, hu.2], by linarith [hv.1]⟩
      exact (hm1.add hm2).sub continuousOn_const
    have hderiv2 : ∀ v ∈ Ico 0 u, HasDerivWithinAt G2 (f' (h / 2 + v) - f' (h / 2 - v))
        (Ici v) v := by
      intro v hv
      have hp_mem : h / 2 + v ∈ Ioo 0 h := ⟨by linarith [hv.1], by linarith [hv.2, hu.2]⟩
      have hm_mem : h / 2 - v ∈ Ioo 0 h := ⟨by linarith [hv.2, hu.2], by linarith [hv.1]⟩
      have hdp := (hf' _ hp_mem).scomp v ((hasDerivAt_id v).const_add (h / 2))
      have hdm := (hf' _ hm_mem).scomp v ((hasDerivAt_id v).const_sub (h / 2))
      have hd : HasDerivWithinAt G2 (f' (h / 2 + v) - f' (h / 2 - v)) (Ici v) v := by
        simpa [G2, Function.comp_def, sub_eq_add_neg] using
          ((hdp.add hdm).sub_const ((2 : ℝ) • f (h / 2))).hasDerivWithinAt
      exact hd
    have hbound2 : ∀ v ∈ Ico 0 u, ‖f' (h / 2 + v) - f' (h / 2 - v)‖ ≤ 2 * M₂ * v := by
      intro v hv
      have hm_mem : h / 2 - v ∈ Ioo 0 h := ⟨by linarith [hv.2, hu.2], by linarith [hv.1]⟩
      have hp_mem : h / 2 + v ∈ Ioo 0 h := ⟨by linarith [hv.1], by linarith [hv.2, hu.2]⟩
      have hm_le : h / 2 - v ≤ h / 2 + v := by linarith [hv.1]
      have hsub : Icc (h / 2 - v) (h / 2 + v) ⊆ Icc 0 h :=
        fun x hx ↦ ⟨hm_mem.1.le.trans hx.1, hx.2.trans hp_mem.2.le⟩
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f') (f' := f'') (s := Icc (h / 2 - v) (h / 2 + v))
        (fun x hx ↦ (hf''_deriv x ⟨hm_mem.1.trans_le hx.1, hx.2.trans_lt hp_mem.2⟩).mono hsub)
        (fun x hx ↦ hM₂ x (hsub hx))
        (convex_Icc _ _)
        (left_mem_Icc.mpr hm_le) (right_mem_Icc.mpr hm_le)
      refine hmvt.trans_eq ?_
      rw [Real.norm_of_nonneg (by linarith [hv.1])]
      ring
    exact norm_le_of_deriv_boundary hu.1 (by simp [G2]; module) (by simp)
      hcont2 hderiv2 (fun v ↦ ((hasDerivAt_pow 2 v).const_mul M₂).congr_deriv (by ring)) hbound2
  let F : ℝ → R := fun u ↦ (∫ s in (h / 2 - u)..(h / 2 + u), f s) - (2 * u) • f (h / 2)
  have hF_split : ∀ u ∈ Icc 0 (h / 2),
      F u = (∫ s in (h / 2)..(h / 2 + u), f s) - (∫ s in (h / 2)..(h / 2 - u), f s) -
        (2 * u) • f (h / 2) := by
    intro u hu
    have hi1 : IntervalIntegrable f volume (h / 2 - u) (h / 2) :=
      hf_int.mono_set (hsub_uIcc ⟨by linarith [hu.2], by linarith [hu.1]⟩
        ⟨by linarith, by linarith⟩)
    have hi2 : IntervalIntegrable f volume (h / 2) (h / 2 + u) :=
      hf_int.mono_set (hsub_uIcc ⟨by linarith, by linarith⟩
        ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hsym := intervalIntegral.integral_symm (μ := volume) (f := f) (h / 2) (h / 2 - u)
    dsimp only [F]
    rw [← hsplit, hsym]
    abel
  have hF_cont : ContinuousOn F (Icc 0 (h / 2)) := by
    have hprim : ContinuousOn (fun x ↦ ∫ s in (h / 2)..x, f s) (Icc 0 h) := by
      have hmid_uIcc : h / 2 ∈ uIcc 0 h := uIcc_of_le hh_pos.le ▸ ⟨by linarith, by linarith⟩
      have hc := intervalIntegral.continuousOn_primitive_interval' hf_int hmid_uIcc
      rwa [uIcc_of_le hh_pos.le] at hc
    have hc1 : ContinuousOn (fun u ↦ ∫ s in (h / 2)..(h / 2 + u), f s) (Icc 0 (h / 2)) :=
      hprim.comp (continuous_const.add continuous_id).continuousOn
        fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hc2 : ContinuousOn (fun u ↦ ∫ s in (h / 2)..(h / 2 - u), f s) (Icc 0 (h / 2)) :=
      hprim.comp (continuous_const.sub continuous_id).continuousOn
        fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hlin : ContinuousOn (fun u : ℝ ↦ (2 * u) • f (h / 2)) (Icc 0 (h / 2)) :=
      ((continuous_const.mul continuous_id).smul continuous_const).continuousOn
    exact ((hc1.sub hc2).sub hlin).congr fun u hu ↦ hF_split u hu
  have hF_deriv : ∀ u ∈ Ico 0 (h / 2),
      HasDerivWithinAt F (f (h / 2 + u) + f (h / 2 - u) - (2 : ℝ) • f (h / 2)) (Ici u) u := by
    intro u hu
    let F1 : ℝ → R := fun v ↦
      (∫ s in (h / 2)..(h / 2 + v), f s) - (∫ s in (h / 2)..(h / 2 - v), f s) -
        (2 * v) • f (h / 2)
    have hsub_eq : EqOn F F1 (Icc 0 (h / 2)) := hF_split
    have hnhds : Icc 0 (h / 2) ∈ 𝓝[Ici u] u := by
      rw [mem_nhdsWithin]
      exact ⟨Iio (h / 2), isOpen_Iio, hu.2, fun x hx ↦ ⟨hu.1.trans hx.2, hx.1.le⟩⟩
    have hp_mem : h / 2 + u ∈ Ioo 0 h := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hm_mem : h / 2 - u ∈ Ioo 0 h := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hsm : ∀ x ∈ Ioo 0 h, StronglyMeasurableAtFilter f (𝓝 x) volume :=
      (hf_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo
    have hcont_p : ContinuousAt f (h / 2 + u) :=
      hf_cont.continuousAt (Icc_mem_nhds hp_mem.1 hp_mem.2)
    have hcont_m : ContinuousAt f (h / 2 - u) :=
      hf_cont.continuousAt (Icc_mem_nhds hm_mem.1 hm_mem.2)
    have hp_d : HasDerivAt (fun x ↦ ∫ s in (h / 2)..x, f s) (f (h / 2 + u)) (h / 2 + u) :=
      intervalIntegral.integral_hasDerivAt_right
        (hf_int.mono_set (hsub_uIcc ⟨by linarith, by linarith⟩
          ⟨hp_mem.1.le, hp_mem.2.le⟩))
        (hsm _ hp_mem) hcont_p
    have hm_d : HasDerivAt (fun x ↦ ∫ s in (h / 2)..x, f s) (f (h / 2 - u)) (h / 2 - u) :=
      intervalIntegral.integral_hasDerivAt_right
        (hf_int.mono_set (hsub_uIcc ⟨by linarith, by linarith⟩
          ⟨hm_mem.1.le, hm_mem.2.le⟩))
        (hsm _ hm_mem) hcont_m
    have hd_plus := hp_d.scomp u ((hasDerivAt_id u).const_add (h / 2))
    have hd_minus := hm_d.scomp u ((hasDerivAt_id u).const_sub (h / 2))
    have hd_lin : HasDerivAt (fun v : ℝ ↦ (2 * v) • f (h / 2)) ((2 : ℝ) • f (h / 2)) u := by
      simpa using ((hasDerivAt_id u).const_mul 2).smul_const (f (h / 2))
    have hd1 : HasDerivWithinAt F1 (f (h / 2 + u) + f (h / 2 - u) - (2 : ℝ) • f (h / 2))
        (Ici u) u := by
      have hd := ((hd_plus.sub hd_minus).sub hd_lin).hasDerivWithinAt (s := Ici u)
      exact hd.congr_deriv (by simp [sub_eq_add_neg])
    exact hd1.congr_of_eventuallyEq (hsub_eq.eventuallyEq_of_mem hnhds)
      (hsub_eq (Ico_subset_Icc_self hu))
  have hres := norm_le_of_deriv_boundary (by positivity : 0 ≤ h / 2)
    (by simp [F]) (by simp) hF_cont hF_deriv
    (fun u ↦ (((hasDerivAt_pow 3 u).const_mul M₂).div_const 3).congr_deriv (by ring)) hG2_le
  have heq : F (h / 2) = (∫ s in (0 : ℝ)..h, f s) - h • f (h / 2) := by
    simp only [F, show h / 2 - h / 2 = 0 by ring, show h / 2 + h / 2 = h by ring,
      show 2 * (h / 2) = h by ring]
  rw [← heq]
  exact hres.trans_eq (by ring)

/-- Cubic bound on the second Magnus term `‖magnusTerm f 2 h‖ ≤ (1 / 2) * M₀ * M₁ * h ^ 3`
when `‖f s‖ ≤ M₀` and `‖f s₁ - f s₂‖ ≤ M₁ * |s₁ - s₂|` on `[0, h]`. -/
theorem norm_magnusTerm_two_le {f : ℝ → R} {h M₀ M₁ : ℝ} (hh : 0 ≤ h)
    (hf_cont : ContinuousOn f (Icc 0 h))
    (hM₀ : ∀ s ∈ Icc 0 h, ‖f s‖ ≤ M₀)
    (hM₁ : ∀ s₁ ∈ Icc 0 h, ∀ s₂ ∈ Icc 0 h, ‖f s₁ - f s₂‖ ≤ M₁ * |s₁ - s₂|) :
    ‖LieGroup.magnusTerm f 2 h‖ ≤ (1 / 2 : ℝ) * M₀ * M₁ * h ^ 3 := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hh_pos.le⟩)
  have hM₁_nn : 0 ≤ M₁ := by
    have h0h := hM₁ h ⟨hh_pos.le, le_rfl⟩ 0 ⟨le_rfl, hh_pos.le⟩
    rw [sub_zero, abs_of_pos hh_pos] at h0h
    exact (mul_nonneg_iff_of_pos_right hh_pos).mp ((norm_nonneg _).trans h0h)
  rw [LieGroup.magnusTerm_two, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have h_diff_0 : ∀ u ∈ Icc 0 h, ‖f u - f 0‖ ≤ M₁ * u := fun u hu ↦ by
    have hle := hM₁ u hu 0 ⟨le_rfl, hh_pos.le⟩
    simpa [abs_of_nonneg hu.1] using hle
  have hint_diff : ∀ s ∈ Icc 0 h,
      ‖∫ u in (0 : ℝ)..s, (f u - f 0)‖ ≤ M₁ * s ^ 2 / 2 := by
    intro s hs
    have hc : ContinuousOn (fun u ↦ f u - f 0) (Icc 0 s) :=
      (hf_cont.mono (Icc_subset_Icc_right hs.2)).sub continuousOn_const
    have hb : IntervalIntegrable (fun u : ℝ ↦ M₁ * u) volume 0 s :=
      Continuous.intervalIntegrable (by fun_prop) 0 s
    have hle := intervalIntegral.norm_integral_le_of_norm_le hs.1
      (ae_of_all _ fun u hu ↦ h_diff_0 u ⟨hu.1.le, hu.2.trans hs.2⟩) hb
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have h1_split : ∀ s ∈ Icc 0 h,
      LieGroup.magnusTerm f 1 s = s • f 0 + ∫ u in (0 : ℝ)..s, (f u - f 0) := by
    intro s hs
    have hf_s : IntervalIntegrable f volume 0 s :=
      (hf_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    rw [LieGroup.magnusTerm_one, intervalIntegral.integral_sub hf_s intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, add_sub_cancel]
  have hcomm_bound : ∀ s ∈ Icc 0 h,
      ‖f s * LieGroup.magnusTerm f 1 s - LieGroup.magnusTerm f 1 s * f s‖ ≤
        3 * M₀ * M₁ * s ^ 2 := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    rw [h1_split s hs]
    set J : R := ∫ u in (0 : ℝ)..s, (f u - f 0)
    have hsplit : f s * (s • f 0 + J) - (s • f 0 + J) * f s =
        ((f s - f 0) * (s • f 0) - (s • f 0) * (f s - f 0)) +
          (f s * J - J * f s) := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_sub]
      abel_nf
    rw [hsplit]
    have h_f0 : ‖f 0‖ ≤ M₀ := hM₀ 0 ⟨le_rfl, hh_pos.le⟩
    have h_fs : ‖f s‖ ≤ M₀ := hM₀ s hs
    have h_term1 : ‖(f s - f 0) * (s • f 0) - (s • f 0) * (f s - f 0)‖ ≤
        2 * M₀ * M₁ * s ^ 2 := by
      have hn1 : ‖(f s - f 0) * (s • f 0)‖ ≤ M₀ * M₁ * s ^ 2 := by
        refine (norm_mul_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        have h1 := h_diff_0 s hs
        calc
          ‖f s - f 0‖ * (s * ‖f 0‖) ≤ (M₁ * s) * (s * M₀) := by gcongr
          _ = M₀ * M₁ * s ^ 2 := by ring
      have hn2 : ‖(s • f 0) * (f s - f 0)‖ ≤ M₀ * M₁ * s ^ 2 := by
        refine (norm_mul_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        have h1 := h_diff_0 s hs
        calc
          s * ‖f 0‖ * ‖f s - f 0‖ ≤ (s * M₀) * (M₁ * s) := by gcongr
          _ = M₀ * M₁ * s ^ 2 := by ring
      exact (norm_sub_le _ _).trans ((add_le_add hn1 hn2).trans_eq (by ring))
    have h_term2 : ‖f s * J - J * f s‖ ≤ M₀ * M₁ * s ^ 2 := by
      have hn1 : ‖f s * J‖ ≤ M₀ * (M₁ * s ^ 2 / 2) :=
        (norm_mul_le _ _).trans (mul_le_mul h_fs (hint_diff s hs) (norm_nonneg _) hM₀_nn)
      have hn2 : ‖J * f s‖ ≤ (M₁ * s ^ 2 / 2) * M₀ :=
        (norm_mul_le _ _).trans (mul_le_mul (hint_diff s hs) h_fs (norm_nonneg _) (by positivity))
      exact (norm_sub_le _ _).trans ((add_le_add hn1 hn2).trans_eq (by ring))
    exact (norm_add_le _ _).trans ((add_le_add h_term1 h_term2).trans_eq (by ring))
  have hint_bnd : (∫ s in (0 : ℝ)..h, (3 * M₀ * M₁ * s ^ 2)) = M₀ * M₁ * h ^ 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hle : ‖∫ s₁ in (0 : ℝ)..h, (f s₁ * LieGroup.magnusTerm f 1 s₁ -
      LieGroup.magnusTerm f 1 s₁ * f s₁)‖ ≤ M₀ * M₁ * h ^ 3 := by
    have hb : IntervalIntegrable (fun s : ℝ ↦ 3 * M₀ * M₁ * s ^ 2) volume 0 h :=
      Continuous.intervalIntegrable (by fun_prop) 0 h
    refine (intervalIntegral.norm_integral_le_of_norm_le hh_pos.le
      (ae_of_all _ fun s hs ↦ hcomm_bound s ⟨hs.1.le, hs.2⟩) hb).trans_eq hint_bnd
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

private lemma tsum_magnusMajorant_add_three_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (∑' n : ℕ, LieGroup.magnusMajorant (n + 3) * x ^ (n + 3)) ≤ 3 * x ^ 3 := by
  have hs_half := LieGroup.summable_magnusMajorant (by norm_num) (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2)
  have h_half_le := LieGroup.tsum_magnusMajorant_le (by norm_num) (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2)
  have h_half_split := hs_half.sum_add_tsum_nat_add 3
  have h_c2 : LieGroup.magnusMajorant 2 = 1 / 2 := LieGroup.magnusMajorant_two
  have h_sum3 : (∑ i ∈ Finset.range 3, LieGroup.magnusMajorant i * (1 / 2 : ℝ) ^ i) = 5 / 8 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      LieGroup.magnusMajorant_zero, zero_mul, LieGroup.magnusMajorant_one, one_mul,
      pow_one, h_c2]
    norm_num
  have h_tail_half : (∑' n : ℕ, LieGroup.magnusMajorant (n + 3) * (1 / 2 : ℝ) ^ (n + 3)) ≤
      3 / 8 := by
    have hsqrt0 : Real.sqrt (1 - 2 * (1 / 2 : ℝ)) = 0 := by norm_num
    rw [hsqrt0, sub_zero] at h_half_le
    linarith [h_half_split, h_sum3]
  let fhalf : ℕ → ℝ := fun n ↦ LieGroup.magnusMajorant (n + 3) * (1 / 2 : ℝ) ^ (n + 3)
  have hfhalf_sum : Summable fhalf := hs_half.comp_injective (add_left_injective 3)
  have hsum_half_n : Summable fun n : ℕ ↦ LieGroup.magnusMajorant (n + 3) * (1 / 2 : ℝ) ^ n := by
    refine (hfhalf_sum.mul_left 8).congr fun n ↦ ?_
    simp only [fhalf]
    rw [pow_add]
    ring
  have hs_tail_x : Summable fun n : ℕ ↦ LieGroup.magnusMajorant (n + 3) * x ^ n :=
    hsum_half_n.of_nonneg_of_le
      (fun n ↦ mul_nonneg (LieGroup.magnusMajorant_nonneg _) (pow_nonneg hx0 _))
      (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx n)
        (LieGroup.magnusMajorant_nonneg _))
  have h_tail_x_bound : (∑' n : ℕ, LieGroup.magnusMajorant (n + 3) * x ^ n) ≤ 3 := by
    have h1 : (∑' n : ℕ, LieGroup.magnusMajorant (n + 3) * x ^ n) ≤
        ∑' n : ℕ, LieGroup.magnusMajorant (n + 3) * (1 / 2 : ℝ) ^ n :=
      hs_tail_x.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx n)
        (LieGroup.magnusMajorant_nonneg _)) hsum_half_n
    have h_scaled : (∑' n : ℕ, LieGroup.magnusMajorant (n + 3) * (1 / 2 : ℝ) ^ n) =
        8 * ∑' n : ℕ, LieGroup.magnusMajorant (n + 3) * (1 / 2 : ℝ) ^ (n + 3) := by
      change _ = 8 * ∑' n : ℕ, fhalf n
      rw [← hfhalf_sum.tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      simp only [fhalf]
      rw [pow_add]
      ring
    linarith [h_tail_half, h_scaled]
  have h_pull : (∑' n : ℕ, LieGroup.magnusMajorant (n + 3) * x ^ (n + 3)) =
      x ^ 3 * ∑' n : ℕ, LieGroup.magnusMajorant (n + 3) * x ^ n := by
    rw [← hs_tail_x.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_; rw [pow_add]; ring
  rw [h_pull]
  calc
    x ^ 3 * ∑' n : ℕ, LieGroup.magnusMajorant (n + 3) * x ^ n ≤ x ^ 3 * 3 :=
      mul_le_mul_of_nonneg_left h_tail_x_bound (pow_nonneg hx0 3)
    _ = 3 * x ^ 3 := by ring

/-- One-step Lie-algebra defect of midpoint Magnus on `[0, h]` against `magnusSum`:
`‖magnusSum f h - h • f (h / 2)‖ ≤ (M₂ / 24 + M₀ * M₁ / 2 + 3 * M₀ ^ 3) * h ^ 3`. -/
theorem norm_magnusSum_sub_midpoint_le {f f' f'' : ℝ → R} {h M₀ M₁ M₂ : ℝ} (hh : 0 ≤ h)
    (hf_cont : ContinuousOn f (Icc 0 h))
    (hf' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f (f' s) (Icc 0 h) s)
    (hf''_deriv : ∀ s ∈ Ioo 0 h, HasDerivWithinAt f' (f'' s) (Icc 0 h) s)
    (hM₀ : ∀ s ∈ Icc 0 h, ‖f s‖ ≤ M₀)
    (hM₁ : ∀ s ∈ Icc 0 h, ‖f' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Icc 0 h, ‖f'' s‖ ≤ M₂)
    (hbound : h * M₀ ≤ 1 / 2) :
    ‖LieGroup.magnusSum f h - h • f (h / 2)‖ ≤
      (M₂ / 24 + M₀ * M₁ / 2 + 3 * M₀ ^ 3) * h ^ 3 := by
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hh⟩)
  have h_int_bnd : ∫ s in (0 : ℝ)..h, ‖f s‖ ≤ h * M₀ := by
    have hb : IntervalIntegrable (fun _ : ℝ ↦ M₀) volume 0 h := intervalIntegrable_const
    refine (intervalIntegral.integral_mono_on hh
      ((continuous_norm.comp_continuousOn hf_cont).intervalIntegrable_of_Icc hh)
      hb fun s hs ↦ hM₀ s hs).trans_eq ?_
    simp
  have h_int_half : ∫ s in (0 : ℝ)..h, ‖f s‖ ≤ 1 / 2 := h_int_bnd.trans hbound
  have h_int_nn : 0 ≤ ∫ s in (0 : ℝ)..h, ‖f s‖ :=
    intervalIntegral.integral_nonneg hh fun _ _ ↦ norm_nonneg _
  have hf_lip : ∀ s₁ ∈ Icc 0 h, ∀ s₂ ∈ Icc 0 h, ‖f s₁ - f s₂‖ ≤ M₁ * |s₁ - s₂| := by
    intro s₁ hs₁ s₂ hs₂
    exact (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf' hM₁
      (convex_Icc 0 h) hs₂ hs₁).trans_eq (by rw [Real.norm_eq_abs])
  have hsplit : LieGroup.magnusSum f h - h • f (h / 2) =
      (LieGroup.magnusSum f h - ∑ n ∈ Finset.range 3, LieGroup.magnusTerm f n h) +
        LieGroup.magnusTerm f 2 h + ((∫ s in (0 : ℝ)..h, f s) - h • f (h / 2)) := by
    have hsum3 : (∑ n ∈ Finset.range 3, LieGroup.magnusTerm f n h) =
        (∫ s in (0 : ℝ)..h, f s) + LieGroup.magnusTerm f 2 h := by
      simp [Finset.sum_range_succ, LieGroup.magnusTerm_one]
    rw [hsum3]
    abel
  have h_tail : ‖LieGroup.magnusSum f h - ∑ n ∈ Finset.range 3, LieGroup.magnusTerm f n h‖ ≤
      3 * M₀ ^ 3 * h ^ 3 := by
    have h1 := LieGroup.norm_magnusSum_sub_partialSum_le hh hf_cont h_int_half ⟨hh, le_rfl⟩ 3
    have h2 := tsum_magnusMajorant_add_three_le h_int_nn h_int_half
    have h3 : 3 * (∫ s in (0 : ℝ)..h, ‖f s‖) ^ 3 ≤ 3 * (h * M₀) ^ 3 := by
      gcongr
    exact (h1.trans h2).trans
      (h3.trans_eq (show (3 : ℝ) * (h * M₀) ^ 3 = 3 * M₀ ^ 3 * h ^ 3 by ring))
  have h_two : ‖LieGroup.magnusTerm f 2 h‖ ≤ (1 / 2 : ℝ) * M₀ * M₁ * h ^ 3 :=
    norm_magnusTerm_two_le hh hf_cont hM₀ hf_lip
  have h_mid : ‖(∫ s in (0 : ℝ)..h, f s) - h • f (h / 2)‖ ≤ M₂ / 24 * h ^ 3 :=
    norm_integral_sub_midpoint_le hh hf_cont
      (fun s hs ↦ (hf' s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      hf''_deriv hM₂
  calc
    ‖LieGroup.magnusSum f h - h • f (h / 2)‖
        ≤ ‖LieGroup.magnusSum f h - ∑ n ∈ Finset.range 3, LieGroup.magnusTerm f n h‖ +
            ‖LieGroup.magnusTerm f 2 h‖ + ‖(∫ s in (0 : ℝ)..h, f s) - h • f (h / 2)‖ := by
          rw [hsplit]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 3 * M₀ ^ 3 * h ^ 3 + (1 / 2 : ℝ) * M₀ * M₁ * h ^ 3 + M₂ / 24 * h ^ 3 := by gcongr
    _ = (M₂ / 24 + M₀ * M₁ / 2 + 3 * M₀ ^ 3) * h ^ 3 := by ring

/-- Submultiplicative exponential amplification bound `‖exp x * v‖ ≤ exp ‖x‖ * ‖v‖` valid
in any Banach algebra without assuming `‖1‖ = 1`. -/
theorem norm_exp_mul_le (x v : R) :
    ‖NormedSpace.exp x * v‖ ≤ Real.exp ‖x‖ * ‖v‖ := by
  have h_tail_x : HasSum (fun n : ℕ ↦ ((n + 1)! : ℝ)⁻¹ • x ^ (n + 1))
      (NormedSpace.exp x - 1) := by
    have h0 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
    have h1 := (hasSum_nat_add_iff' 1).mpr h0
    simpa [sub_eq_add_neg, add_comm] using h1
  have h_tail_r : HasSum (fun n : ℕ ↦ ((n + 1)! : ℝ)⁻¹ * ‖x‖ ^ (n + 1))
      (Real.exp ‖x‖ - 1) := by
    have h0 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖x‖
    have h1 := (hasSum_nat_add_iff' 1).mpr h0
    simpa [Real.exp_eq_exp_ℝ, div_eq_inv_mul, mul_comm, sub_eq_add_neg, add_comm] using h1
  have h_sub_one : ‖NormedSpace.exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
    rw [← h_tail_x.tsum_eq]
    refine tsum_of_norm_bounded h_tail_r fun n ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' x (Nat.succ_pos n)) (by positivity)
  have hsplit : NormedSpace.exp x * v = v + (NormedSpace.exp x - 1) * v := by
    rw [sub_mul, one_mul, add_sub_cancel]
  calc
    ‖NormedSpace.exp x * v‖ ≤ ‖v‖ + ‖(NormedSpace.exp x - 1) * v‖ := by
      rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖v‖ + ‖NormedSpace.exp x - 1‖ * ‖v‖ := by
      gcongr; exact norm_mul_le _ _
    _ ≤ ‖v‖ + (Real.exp ‖x‖ - 1) * ‖v‖ := by gcongr
    _ = Real.exp ‖x‖ * ‖v‖ := by ring

/-- Right-scaled uniqueness for `Y'(s) = B(s) * Y(s)` on `[0, h]`:
any solution equals `dysonSeries B s * Y 0`. -/
theorem eqOn_mul_dysonSeries_of_hasDerivWithinAt {B Y : ℝ → R} {h : ℝ} (hh : 0 ≤ h)
    (hB : ContinuousOn B (Icc 0 h)) (hY_cont : ContinuousOn Y (Icc 0 h))
    (hY_deriv : ∀ s ∈ Ico 0 h, HasDerivWithinAt Y (B s * Y s) (Ici s) s) :
    EqOn Y (fun s ↦ LieGroup.dysonSeries B s * Y 0) (Icc 0 h) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  let Mnn : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hv : ∀ s ∈ Ico 0 h, LipschitzOnWith Mnn (fun x : R ↦ B s * x) univ := fun s hs ↦
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((hM s (Ico_subset_Icc_self hs)).trans (le_max_left _ _)) (norm_nonneg _))
  have hD_cont : ContinuousOn (fun s ↦ LieGroup.dysonSeries B s * Y 0) (Icc 0 h) :=
    (LieGroup.continuousOn_dysonSeries hh hB).mul continuousOn_const
  have hD_deriv : ∀ s ∈ Ico 0 h,
      HasDerivWithinAt (fun u ↦ LieGroup.dysonSeries B u * Y 0)
        (B s * (LieGroup.dysonSeries B s * Y 0)) (Ici s) s := fun s hs ↦ by
    have hd := (LieGroup.hasDerivWithinAt_dysonSeries hh hB (Ico_subset_Icc_self hs)).mul_const
      (Y 0)
    have hds := hd.mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio h, isOpen_Iio, hs.2, fun _ hx ↦ ⟨hs.1.trans (mem_Ici.mp hx.2),
        (mem_Iio.mp hx.1).le⟩⟩)
    simpa [mul_assoc] using hds
  exact ODE_solution_unique_of_mem_Icc_right hv hY_cont hY_deriv (fun _ _ ↦ mem_univ _)
    hD_cont hD_deriv (fun _ _ ↦ mem_univ _) (by simp [LieGroup.dysonSeries_zero])

/-- Cocycle property for the Dyson series on `[0, T]`:
for `t, t + s ∈ [0, T]` with `0 ≤ s`,
`dysonSeries A (t + s) = dysonSeries (fun u ↦ A (t + u)) s * dysonSeries A t`. -/
theorem dysonSeries_add_eq_dysonSeries_shift_mul {A : ℝ → R} {T t s : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (ht : t ∈ Icc 0 T) (hs0 : 0 ≤ s) (hts : t + s ≤ T) :
    LieGroup.dysonSeries A (t + s) =
      LieGroup.dysonSeries (fun u ↦ A (t + u)) s * LieGroup.dysonSeries A t := by
  have hshift_cont : ContinuousOn (fun u ↦ A (t + u)) (Icc 0 s) :=
    hA.comp (continuous_const.add continuous_id).continuousOn
      fun u hu ↦ ⟨add_nonneg ht.1 hu.1, by linarith [hu.2]⟩
  have hY_cont : ContinuousOn (fun u ↦ LieGroup.dysonSeries A (t + u)) (Icc 0 s) :=
    (LieGroup.continuousOn_dysonSeries hT hA).comp
      (continuous_const.add continuous_id).continuousOn
      fun u hu ↦ ⟨add_nonneg ht.1 hu.1, by linarith [hu.2]⟩
  have hY_deriv : ∀ u ∈ Ico 0 s,
      HasDerivWithinAt (fun w ↦ LieGroup.dysonSeries A (t + w))
        (A (t + u) * LieGroup.dysonSeries A (t + u)) (Ici u) u := fun u hu ↦ by
    have hu_mem : t + u ∈ Icc 0 T := ⟨add_nonneg ht.1 hu.1, by linarith [hu.2]⟩
    have hmap : MapsTo (fun w : ℝ ↦ t + w) (Ici u ∩ Iio s) (Icc 0 T) := fun w hw ↦
      ⟨add_nonneg ht.1 (hu.1.trans hw.1), by linarith [mem_Iio.mp hw.2, hts]⟩
    have hd := (LieGroup.hasDerivWithinAt_dysonSeries hT hA hu_mem).scomp u
      ((hasDerivWithinAt_id u _).const_add t) hmap
    have hnhds : Ici u ∩ Iio s ∈ 𝓝[Ici u] u :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hu.2))
    exact (hd.mono_of_mem_nhdsWithin hnhds).congr_deriv (one_smul _ _)
  have heq := eqOn_mul_dysonSeries_of_hasDerivWithinAt hs0 hshift_cont hY_cont hY_deriv
  simpa using heq ⟨hs0, le_rfl⟩

omit [CompleteSpace R] in
/-- Uniform growth bound `‖dysonSeries A t‖ ≤ ‖(1 : R)‖ * exp (t * M₀)` for `0 ≤ t ≤ T`
when `‖A s‖ ≤ M₀` on `[0, T]`. -/
theorem norm_dysonSeries_le {A : ℝ → R} {T M₀ : ℝ} (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T))
    (hM₀ : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖LieGroup.dysonSeries A t‖ ≤ ‖(1 : R)‖ * Real.exp (t * M₀) := by
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT⟩)
  have hint : ∫ u in (0 : ℝ)..t, ‖A u‖ ≤ t * M₀ := by
    have hb : IntervalIntegrable (fun _ : ℝ ↦ M₀) volume 0 t := intervalIntegrable_const
    have hA_t : IntervalIntegrable (fun u ↦ ‖A u‖) volume 0 t :=
      ((continuous_norm.comp_continuousOn hA).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    refine (intervalIntegral.integral_mono_on ht.1 hA_t hb
      fun u hu ↦ hM₀ u ⟨hu.1, hu.2.trans ht.2⟩).trans_eq ?_
    simp [mul_comm]
  have hsum : HasSum (fun n : ℕ ↦ ‖(1 : R)‖ * ((t * M₀) ^ n / (n ! : ℝ)))
      (‖(1 : R)‖ * Real.exp (t * M₀)) := by
    simpa [← Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (t * M₀)).mul_left ‖(1 : R)‖
  rw [LieGroup.dysonSeries_def]
  refine tsum_of_norm_bounded hsum fun n ↦ ?_
  refine (LieGroup.norm_dysonIter_le hT hA n ht).trans ?_
  have ha_nn : 0 ≤ ∫ u in (0 : ℝ)..t, ‖A u‖ :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
  rw [mul_div_assoc]
  gcongr

/-- **Generic Exponential-Generator Convergence Engine**: if a generator rule `Ω` satisfies
`‖Ω t h‖ ≤ h * Λ` and local error `‖exp (Ω t h) * Y - dysonSeries (A ∘ (t + ·)) h * Y‖ ≤
  C_loc * h ^ 3 * ‖Y‖` along `[0, T]`, its unit-anchored rollout achieves global error
`O(h^2)` against `dysonSeries A (k * h)`. -/
theorem norm_expGenRollout_sub_dysonSeries_le {Ω : ℝ → ℝ → R}
    {A : ℝ → R} {T h M₀ Λ C_loc : ℝ} (hh : 0 ≤ h) (hC_loc : 0 ≤ C_loc) (hΛ : 0 ≤ Λ)
    (hA_cont : ContinuousOn A (Icc 0 T))
    (hM₀ : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M₀)
    (hΩ_bnd : ∀ t : ℝ, 0 ≤ t → t + h ≤ T → ‖Ω t h‖ ≤ h * Λ)
    (hloc_bnd : ∀ t : ℝ, 0 ≤ t → t + h ≤ T → ∀ Y : R,
      ‖NormedSpace.exp (Ω t h) * Y -
        LieGroup.dysonSeries (fun s ↦ A (t + s)) h * Y‖ ≤ C_loc * h ^ 3 * ‖Y‖)
    {k : ℕ} (hkT : (k : ℝ) * h ≤ T) :
    let rollout : ℕ → R := Nat.rec 1 (fun m cur ↦ lieGroupExpStep Ω (m * h) h cur)
    ‖rollout k - LieGroup.dysonSeries A (k * h)‖ ≤
      ‖(1 : R)‖ * Real.exp (T * max Λ M₀) * C_loc * T * h ^ 2 := by
  intro rollout
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg k) hh).trans hkT
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩)
  let Γ : ℝ := max Λ M₀
  have hΓ_nn : 0 ≤ Γ := le_max_of_le_left hΛ
  have hind : ∀ n : ℕ, (n : ℝ) * h ≤ T →
      ‖rollout n - LieGroup.dysonSeries A (n * h)‖ ≤
        (n : ℝ) * (‖(1 : R)‖ * Real.exp ((n : ℝ) * h * Γ) * C_loc * h ^ 3) := by
    intro n hnT
    induction n with
    | zero => simp [rollout, LieGroup.dysonSeries_zero]
    | succ m ih =>
      have hmT : (m : ℝ) * h ≤ T :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hh) hnT
      have hm0 : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh
      have hm_mem : (m : ℝ) * h ∈ Icc 0 T := ⟨hm0, hmT⟩
      have hm1T : (m : ℝ) * h + h ≤ T := by
        simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hnT
      have hcocycle : LieGroup.dysonSeries A ((m + 1 : ℕ) * h) =
          LieGroup.dysonSeries (fun s ↦ A ((m : ℝ) * h + s)) h *
            LieGroup.dysonSeries A ((m : ℝ) * h) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact dysonSeries_add_eq_dysonSeries_shift_mul hT_nn hA_cont hm_mem hh hm1T
      have hsplit : rollout (m + 1) - LieGroup.dysonSeries A ((m + 1 : ℕ) * h) =
          NormedSpace.exp (Ω (m * h) h) * (rollout m - LieGroup.dysonSeries A ((m : ℝ) * h)) +
            (NormedSpace.exp (Ω (m * h) h) * LieGroup.dysonSeries A ((m : ℝ) * h) -
              LieGroup.dysonSeries A ((m + 1 : ℕ) * h)) := by
        change lieGroupExpStep Ω (m * h) h (rollout m) - _ = _
        rw [lieGroupExpStep_apply, mul_sub]
        abel
      have hstab : ‖NormedSpace.exp (Ω (m * h) h) *
            (rollout m - LieGroup.dysonSeries A ((m : ℝ) * h))‖ ≤
          Real.exp (h * Γ) *
            ((m : ℝ) * (‖(1 : R)‖ * Real.exp ((m : ℝ) * h * Γ) * C_loc * h ^ 3)) := by
        refine (norm_exp_mul_le _ _).trans ?_
        have h1 : ‖Ω (m * h) h‖ ≤ h * Γ :=
          (hΩ_bnd _ hm0 hm1T).trans (mul_le_mul_of_nonneg_left (le_max_left Λ M₀) hh)
        exact mul_le_mul (Real.exp_le_exp.mpr h1) (ih hmT) (norm_nonneg _) (Real.exp_pos _).le
      have hloc : ‖NormedSpace.exp (Ω (m * h) h) * LieGroup.dysonSeries A ((m : ℝ) * h) -
            LieGroup.dysonSeries A ((m + 1 : ℕ) * h)‖ ≤
          C_loc * h ^ 3 * (‖(1 : R)‖ * Real.exp ((m : ℝ) * h * M₀)) := by
        rw [hcocycle]
        exact (hloc_bnd _ hm0 hm1T _).trans
          (mul_le_mul_of_nonneg_left (norm_dysonSeries_le hT_nn hA_cont hM₀ hm_mem)
            (by positivity))
      have h_exp_add : Real.exp (h * Γ) * Real.exp ((m : ℝ) * h * Γ) =
          Real.exp (((m + 1 : ℕ) : ℝ) * h * Γ) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h_exp_le : Real.exp ((m : ℝ) * h * M₀) ≤
          Real.exp (((m + 1 : ℕ) : ℝ) * h * Γ) := by
        apply Real.exp_le_exp.mpr
        have h1 : (m : ℝ) * h * M₀ ≤ (m : ℝ) * h * Γ :=
          mul_le_mul_of_nonneg_left (le_max_right Λ M₀) hm0
        have h2 : (m : ℝ) * h * Γ ≤ ((m + 1 : ℕ) : ℝ) * h * Γ := by
          push_cast; nlinarith [mul_nonneg hh hΓ_nn]
        exact h1.trans h2
      calc
        ‖rollout (m + 1) - LieGroup.dysonSeries A ((m + 1 : ℕ) * h)‖
            ≤ ‖NormedSpace.exp (Ω (m * h) h) *
                  (rollout m - LieGroup.dysonSeries A ((m : ℝ) * h))‖ +
                ‖NormedSpace.exp (Ω (m * h) h) * LieGroup.dysonSeries A ((m : ℝ) * h) -
                  LieGroup.dysonSeries A ((m + 1 : ℕ) * h)‖ := by
              rw [hsplit]; exact norm_add_le _ _
        _ ≤ Real.exp (h * Γ) * ((m : ℝ) *
              (‖(1 : R)‖ * Real.exp ((m : ℝ) * h * Γ) * C_loc * h ^ 3)) +
              C_loc * h ^ 3 * (‖(1 : R)‖ * Real.exp ((m : ℝ) * h * M₀)) :=
            add_le_add hstab hloc
        _ ≤ (m : ℝ) * (‖(1 : R)‖ * Real.exp (((m + 1 : ℕ) : ℝ) * h * Γ) * C_loc * h ^ 3) +
              (‖(1 : R)‖ * Real.exp (((m + 1 : ℕ) : ℝ) * h * Γ) * C_loc * h ^ 3) := by
            have hL : Real.exp (h * Γ) * ((m : ℝ) *
                  (‖(1 : R)‖ * Real.exp ((m : ℝ) * h * Γ) * C_loc * h ^ 3)) =
                (m : ℝ) * (‖(1 : R)‖ * Real.exp (((m + 1 : ℕ) : ℝ) * h * Γ) * C_loc * h ^ 3) := by
              rw [← h_exp_add]; ring
            have hR : C_loc * h ^ 3 * (‖(1 : R)‖ * Real.exp ((m : ℝ) * h * M₀)) ≤
                ‖(1 : R)‖ * Real.exp (((m + 1 : ℕ) : ℝ) * h * Γ) * C_loc * h ^ 3 := by
              rw [show C_loc * h ^ 3 * (‖(1 : R)‖ * Real.exp ((m : ℝ) * h * M₀)) =
                (‖(1 : R)‖ * C_loc * h ^ 3) * Real.exp ((m : ℝ) * h * M₀) by ring]
              exact (mul_le_mul_of_nonneg_left h_exp_le (by positivity)).trans_eq (by ring)
            exact add_le_add hL.le hR
        _ = ((m + 1 : ℕ) : ℝ) *
              (‖(1 : R)‖ * Real.exp (((m + 1 : ℕ) : ℝ) * h * Γ) * C_loc * h ^ 3) := by
            push_cast; ring
  have h_exp_T : Real.exp ((k : ℝ) * h * Γ) ≤ Real.exp (T * Γ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hkT hΓ_nn)
  calc
    ‖rollout k - LieGroup.dysonSeries A (k * h)‖
        ≤ (k : ℝ) * (‖(1 : R)‖ * Real.exp ((k : ℝ) * h * Γ) * C_loc * h ^ 3) := hind k hkT
    _ ≤ (k : ℝ) * (‖(1 : R)‖ * Real.exp (T * Γ) * C_loc * h ^ 3) := by gcongr
    _ = ((k : ℝ) * h) * (‖(1 : R)‖ * Real.exp (T * Γ) * C_loc * h ^ 2) := by ring
    _ ≤ T * (‖(1 : R)‖ * Real.exp (T * Γ) * C_loc * h ^ 2) := by gcongr
    _ = ‖(1 : R)‖ * Real.exp (T * Γ) * C_loc * T * h ^ 2 := by ring

/-- **Local Third-Order Truncation Error of Midpoint Magnus**:
on `[t, t + h] ⊆ [0, T]` with `0 ≤ h`, `h * M₀ < 1 / 2`, `‖A‖ ≤ M₀`, `‖A'‖ ≤ M₁`, and `‖A''‖ ≤ M₂`,
`‖magnus2Step A t h Y - dysonSeries (fun s ↦ A (t + s)) h * Y‖ ≤
  exp 1 * (M₂ / 24 + M₀ * M₁ / 2 + 3 * M₀ ^ 3) * h ^ 3 * ‖Y‖`. -/
theorem norm_magnus2Step_local_le {A A' A'' : ℝ → R} {T t h M₀ M₁ M₂ : ℝ}
    (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T)
    (hA_cont : ContinuousOn A (Icc 0 T))
    (hA' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A (A' s) (Icc 0 T) s)
    (hA''_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt A' (A'' s) (Icc 0 T) s)
    (hM₀ : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M₀)
    (hM₁ : ∀ s ∈ Icc 0 T, ‖A' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Icc 0 T, ‖A'' s‖ ≤ M₂)
    (hbound : h * M₀ < 1 / 2) (Y : R) :
    ‖magnus2Step A t h Y - LieGroup.dysonSeries (fun s ↦ A (t + s)) h * Y‖ ≤
      Real.exp 1 * (M₂ / 24 + M₀ * M₁ / 2 + 3 * M₀ ^ 3) * h ^ 3 * ‖Y‖ := by
  let f : ℝ → R := fun s ↦ A (t + s)
  let f' : ℝ → R := fun s ↦ A' (t + s)
  let f'' : ℝ → R := fun s ↦ A'' (t + s)
  have hsub : MapsTo (fun s : ℝ ↦ t + s) (Icc 0 h) (Icc 0 T) := fun s hs ↦
    ⟨add_nonneg ht0 hs.1, by linarith [hs.2]⟩
  have hf_cont : ContinuousOn f (Icc 0 h) :=
    hA_cont.comp (continuous_const.add continuous_id).continuousOn hsub
  have hf' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f (f' s) (Icc 0 h) s := fun s hs ↦
    ((hA' (t + s) (hsub hs)).scomp s ((hasDerivWithinAt_id s (Icc 0 h)).const_add t)
      hsub).congr_deriv (one_smul _ _)
  have hf''_deriv : ∀ s ∈ Ioo 0 h, HasDerivWithinAt f' (f'' s) (Icc 0 h) s := fun s hs ↦
    ((hA''_deriv (t + s) (hsub (Ioo_subset_Icc_self hs))).scomp s
      ((hasDerivWithinAt_id s (Icc 0 h)).const_add t) hsub).congr_deriv (one_smul _ _)
  have hfM₀ : ∀ s ∈ Icc 0 h, ‖f s‖ ≤ M₀ := fun s hs ↦ hM₀ (t + s) (hsub hs)
  have hfM₁ : ∀ s ∈ Icc 0 h, ‖f' s‖ ≤ M₁ := fun s hs ↦ hM₁ (t + s) (hsub hs)
  have hfM₂ : ∀ s ∈ Icc 0 h, ‖f'' s‖ ≤ M₂ := fun s hs ↦ hM₂ (t + s) (hsub hs)
  have h_int_half : ∫ s in (0 : ℝ)..h, ‖f s‖ < 1 / 2 := by
    have hb : IntervalIntegrable (fun _ : ℝ ↦ M₀) volume 0 h := intervalIntegrable_const
    have hle : ∫ s in (0 : ℝ)..h, ‖f s‖ ≤ h * M₀ :=
      (intervalIntegral.integral_mono_on hh
        ((continuous_norm.comp_continuousOn hf_cont).intervalIntegrable_of_Icc hh)
        hb fun s hs ↦ hfM₀ s hs).trans_eq (by simp)
    exact hle.trans_lt hbound
  have hgen_bnd : ‖magnus2Gen A t h‖ ≤ 1 := by
    rw [magnus2Gen_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    have hmid : t + h / 2 ∈ Icc 0 T := hsub ⟨by linarith, by linarith⟩
    exact (mul_le_mul_of_nonneg_left (hM₀ _ hmid) hh).trans (by linarith)
  have hmsum_bnd : ‖LieGroup.magnusSum f h‖ ≤ 1 := by
    have h1 := LieGroup.norm_magnusSum_le hh hf_cont h_int_half.le ⟨hh, le_rfl⟩
    exact h1.trans (sub_le_self 1 (Real.sqrt_nonneg _))
  have hdiff_gen : ‖magnus2Gen A t h - LieGroup.magnusSum f h‖ ≤
      (M₂ / 24 + M₀ * M₁ / 2 + 3 * M₀ ^ 3) * h ^ 3 := by
    rw [norm_sub_rev]
    simpa [magnus2Gen_apply, f] using norm_magnusSum_sub_midpoint_le hh hf_cont hf' hf''_deriv
      hfM₀ hfM₁ hfM₂ hbound.le
  have hexp_eq : LieGroup.dysonSeries f h = NormedSpace.exp (LieGroup.magnusSum f h) :=
    (LieGroup.exp_magnusSum_eq_dysonSeries hh hf_cont h_int_half ⟨hh, le_rfl⟩).symm
  rw [magnus2Step_apply]
  change ‖NormedSpace.exp (magnus2Gen A t h) * Y - LieGroup.dysonSeries f h * Y‖ ≤ _
  rw [hexp_eq, ← sub_mul]
  refine (norm_mul_le _ Y).trans ?_
  have h2 := (norm_exp_sub_exp_le hgen_bnd hmsum_bnd).trans
    (mul_le_mul_of_nonneg_left hdiff_gen (Real.exp_pos _).le)
  exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans_eq (by ring)

/-- **Global Order-2 Convergence of Midpoint Magnus**:
for `k * h ≤ T` with `0 ≤ h` and `h * M₀ < 1 / 2`,
`‖magnus2Rollout A 0 h 1 k - dysonSeries A (k * h)‖` is bounded by
`‖(1 : R)‖ * exp (T * M₀) * (exp 1 * (M₂ / 24 + M₀ * M₁ / 2 + 3 * M₀ ^ 3)) * T * h ^ 2`. -/
theorem norm_magnus2Rollout_sub_dysonSeries_le {A A' A'' : ℝ → R} {T h M₀ M₁ M₂ : ℝ}
    (hh : 0 ≤ h)
    (hA_cont : ContinuousOn A (Icc 0 T))
    (hA' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A (A' s) (Icc 0 T) s)
    (hA''_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt A' (A'' s) (Icc 0 T) s)
    (hM₀ : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M₀)
    (hM₁ : ∀ s ∈ Icc 0 T, ‖A' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Icc 0 T, ‖A'' s‖ ≤ M₂)
    (hbound : h * M₀ < 1 / 2) {k : ℕ} (hkT : (k : ℝ) * h ≤ T) :
    ‖magnus2Rollout A 0 h 1 k - LieGroup.dysonSeries A (k * h)‖ ≤
      ‖(1 : R)‖ * Real.exp (T * M₀) *
        (Real.exp 1 * (M₂ / 24 + M₀ * M₁ / 2 + 3 * M₀ ^ 3)) * T * h ^ 2 := by
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg k) hh).trans hkT
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hT_nn⟩)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hT_nn⟩)
  have hC_nn : 0 ≤ Real.exp 1 * (M₂ / 24 + M₀ * M₁ / 2 + 3 * M₀ ^ 3) := by positivity
  have h_roll_eq : ∀ n : ℕ, magnus2Rollout A 0 h 1 n =
      Nat.rec (1 : R) (fun m cur ↦ lieGroupExpStep (magnus2Gen A) (m * h) h cur) n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => simp [magnus2Rollout_succ, magnus2Step, ih]
  rw [h_roll_eq k]
  simpa [max_self] using norm_expGenRollout_sub_dysonSeries_le hh hC_nn hM₀_nn hA_cont hM₀
    (fun t ht0 htT ↦ by
      rw [magnus2Gen_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left (hM₀ _ ⟨by linarith, by linarith⟩) hh)
    (fun t ht0 htT Y ↦ norm_magnus2Step_local_le hh ht0 htT hA_cont hA' hA''_deriv hM₀ hM₁ hM₂
      hbound Y) hkT

end MagnusIntegrators

end NumericalAnalysis
