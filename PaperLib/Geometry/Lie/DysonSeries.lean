/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.NumberTheory.Bernoulli
public import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
public import TauCeti.Geometry.Lie.Adjoint.BanachDexp.Derivative

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Global Exp–Log Inversion, Bernoulli Inverse of `dexp`, and Dyson Picard Series

This module develops the analytic and ODE foundations for the Magnus expansion in a complete
normed real algebra `R`: global exponential–logarithm inversion on metric balls, the Bernoulli
generating series inverting the differential of `exp` via sharp Riemann-zeta coefficient bounds,
the right-trivialized Magnus ODE and its closed Lie-subalgebra invariance, and global convergence,
uniqueness, and invertibility of the Dyson time-ordered Picard series.

## Main declarations

* `NormedSpace.exp_log_of_norm_sub_one_lt_one`, `NormedSpace.log_exp_of_norm_lt_log_two`: global
  mutually-inverse laws for `NormedSpace.exp` and `NormedSpace.log` on `‖x - 1‖ < 1` and
  `‖x‖ < Real.log 2`.
* `NormedSpace.bernoulliSeries`, `NormedSpace.bernoulliDivExpSubOne`,
  `NormedSpace.abs_bernoulli_div_factorial_le`,
  `NormedSpace.bernoulliDivExpSubOne_mul_oneSubExpNegDivSelf_neg`: the Bernoulli power series
  `∑ n, (B_n / n!) • a ^ n`, sharp Riemann-zeta coefficient bounds (`≤ 4 / (2π)^n`), exact
  inversion of `oneSubExpNegDivSelf ℝ (-a)` on `‖a‖ < 2π`, analyticity, and closed-ball Lipschitz
  regularity.
* `LieGroup.magnusDexpInv`, `LieGroup.fderiv_exp_apply_eq_banachDexpFactor_neg_mul_exp`,
  `LieGroup.hasDerivWithinAt_exp_iff_hasDerivWithinAt_magnusODE`: right-trivialized differential
  of `exp`, the inverse differential operator `dexp_{-x}⁻¹ = bernoulliDivExpSubOne ℝ (ad x)`,
  equivalence between `Y' = A * Y` and the Magnus ODE on `‖Ω(t)‖ < π`, uniqueness on closed balls
  of radius `< π`, and closed Lie-subalgebra invariance of the Magnus vector field.
* `LieGroup.dysonIter`, `LieGroup.dysonSeries`, `LieGroup.hasDerivWithinAt_dysonSeries`,
  `LieGroup.isUnit_dysonSeries`: global convergence, uniqueness, and invertibility of the Dyson
  Picard series solving `Y'(t) = A(t) * Y(t)`, `Y(0) = 1`.

## References

* L. Blanco, F. Jiménez Alburquerque, J. de Lucas, C. Sardón, *Geometry preserving numerical
  methods for physical systems with finite-dimensional Lie algebras*, arXiv:2308.00820 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Nat Set Topology
open scoped BigOperators Interval NNReal Topology

noncomputable section

/-! ### 1. Global Exp–Log Inversion and Bernoulli Inverse of `dexp` -/

namespace NormedSpace

section BernoulliSeries

private theorem norm_riemannZeta_two_mul_le {k : ℕ} (hk : k ≠ 0) :
    ‖riemannZeta (2 * k)‖ ≤ Real.pi ^ 2 / 6 := by
  have hsum2 : Summable fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2 := by
    simpa using (Real.summable_one_div_nat_add_rpow 1 2).mpr one_lt_two
  have hnorm_term (m : ℕ) : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
    have : (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum2k : Summable fun m : ℕ ↦ ‖(1 : ℂ) / ((m + 1 : ℕ) : ℂ) ^ (2 * k)‖ := by
    refine hsum2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    simp only [norm_div, norm_one, norm_pow, Nat.cast_add, Nat.cast_one, hnorm_term]
    gcongr
    · linarith [Nat.cast_nonneg (α := ℝ) m]
    · omega
  have hsum2kC : Summable fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ (2 * k) := by
    rw [← summable_nat_add_iff 1]
    exact hsum2k.of_norm.congr fun m ↦ rfl
  have hle : ‖riemannZeta (2 * k)‖ ≤ ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ 2 := by
    rw [show (2 * k : ℂ) = ((2 * k : ℕ) : ℂ) by push_cast; rfl,
      zeta_nat_eq_tsum_of_gt_one (by omega), hsum2kC.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_pow (by omega : 2 * k ≠ 0), div_zero, zero_add]
    refine (norm_tsum_le_tsum_norm (by simpa using hsum2k)).trans
      (hsum2k.tsum_le_tsum (fun m ↦ ?_) hsum2)
    simp only [norm_div, norm_one, norm_pow, Nat.cast_add, Nat.cast_one, hnorm_term]
    gcongr
    · linarith [Nat.cast_nonneg (α := ℝ) m]
    · omega
  have h2 := zeta_nat_eq_tsum_of_gt_one one_lt_two
  have h2eq : riemannZeta (2 : ℂ) = Real.pi ^ 2 / 6 := riemannZeta_two
  rw [show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num, h2eq] at h2
  have hsumC : Summable fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ 2 := by
    rw [← summable_nat_add_iff 1]
    have hnormC2 (m : ℕ) :
        ‖(1 : ℂ) / ((m + 1 : ℕ) : ℂ) ^ 2‖ = (1 : ℝ) / ((m : ℝ) + 1) ^ 2 := by
      rw [norm_div, norm_one, norm_pow]; push_cast; rw [hnorm_term]
    exact Summable.of_norm (hsum2.congr fun m ↦ (hnormC2 m).symm)
  have hsumC0 : (∑' n : ℕ, Complex.re ((1 : ℂ) / (n : ℂ) ^ 2)) =
      ∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ 2 := by
    have hsr : Summable fun n : ℕ ↦ Complex.re ((1 : ℂ) / (n : ℂ) ^ 2) :=
      Complex.reCLM.summable hsumC
    rw [hsr.tsum_eq_zero_add]
    have h0 : Complex.re ((1 : ℂ) / ((0 : ℕ) : ℂ) ^ 2) = 0 := by simp
    rw [h0, zero_add]
    refine tsum_congr fun m ↦ ?_
    have hm : (1 : ℂ) / ((m + 1 : ℕ) : ℂ) ^ 2 =
        (((1 : ℝ) / ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hm, Complex.ofReal_re]
  have hpi : (((Real.pi : ℂ) ^ 2 / 6)).re = Real.pi ^ 2 / 6 := by norm_cast
  have hre' := congrArg Complex.reCLM h2
  rw [Complex.reCLM.map_tsum hsumC] at hre'
  simp_rw [Complex.reCLM_apply] at hre'
  rw [hpi, hsumC0] at hre'
  exact hle.trans_eq hre'.symm

/-- Sharp zeta-function bound on the normalized Bernoulli coefficients for `n ≥ 2`:
`|bernoulli n / n!| ≤ (π ^ 2 / 3) * (2 * π)⁻¹ ^ n`. -/
theorem abs_bernoulli_div_factorial_le_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    |((bernoulli n : ℚ) : ℝ) / (n ! : ℝ)| ≤ (Real.pi ^ 2 / 3) * (2 * Real.pi)⁻¹ ^ n := by
  rcases n.even_or_odd with ⟨k, rfl⟩ | hodd
  · rw [← two_mul] at hn ⊢
    have hk : k ≠ 0 := by omega
    have hnorm := congrArg (‖·‖) (riemannZeta_two_mul_nat hk)
    have hnorm_rhs :
        ‖(-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * k - 1) * (Real.pi : ℂ) ^ (2 * k) *
            ((bernoulli (2 * k) : ℚ) : ℂ) / ((2 * k)! : ℂ)‖ =
          2 ^ (2 * k - 1) * Real.pi ^ (2 * k) * |((bernoulli (2 * k) : ℚ) : ℝ)| /
            ((2 * k)! : ℝ) := by
      have h1 :
          ((-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * k - 1) * (Real.pi : ℂ) ^ (2 * k) *
              ((bernoulli (2 * k) : ℚ) : ℂ) / ((2 * k)! : ℂ)) =
            ((-1 : ℂ) ^ (k + 1)) * (((2 ^ (2 * k - 1) * Real.pi ^ (2 * k) *
              ((bernoulli (2 * k) : ℚ) : ℝ) / ((2 * k)! : ℝ) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [h1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg (by positivity) _),
        abs_of_nonneg (pow_nonneg Real.pi_pos.le _),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * k)! : ℝ))]
    rw [hnorm_rhs] at hnorm
    have hle := hnorm.symm.le.trans (norm_riemannZeta_two_mul_le hk)
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * k)! : ℝ))]
    have hpow : (2 : ℝ) ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
      have : 2 * k = (2 * k - 1) + 1 := by omega
      conv_lhs => rw [this, _root_.pow_succ']
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    calc
      |((bernoulli (2 * k) : ℚ) : ℝ)| / ((2 * k)! : ℝ)
          = (2 * (2 ^ (2 * k - 1) * Real.pi ^ (2 * k) * |((bernoulli (2 * k) : ℚ) : ℝ)| /
              ((2 * k)! : ℝ))) / (2 * Real.pi) ^ (2 * k) := by
            rw [mul_pow, hpow]; field_simp [h2pi_pos.ne']
      _ ≤ (2 * (Real.pi ^ 2 / 6)) / (2 * Real.pi) ^ (2 * k) := by gcongr
      _ = (Real.pi ^ 2 / 3) * (2 * Real.pi)⁻¹ ^ (2 * k) := by
            rw [inv_pow, div_eq_mul_inv]; ring
  · rw [bernoulli_eq_zero_of_odd hodd (by omega), Rat.cast_zero, zero_div, abs_zero]
    positivity

/-- For every `n : ℕ`, `|bernoulli n / n!| ≤ 4 * (2 * π)⁻¹ ^ n`. -/
theorem abs_bernoulli_div_factorial_le (n : ℕ) :
    |((bernoulli n : ℚ) : ℝ) / (n ! : ℝ)| ≤ 4 * (2 * Real.pi)⁻¹ ^ n := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp
    · simp only [bernoulli_one, Rat.cast_neg, Nat.factorial_one, Nat.cast_one,
      div_one, pow_one]
      have hpi : Real.pi < 4 := Real.pi_lt_four
      rw [abs_of_nonpos (by norm_num), neg_neg, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      linarith
  · refine (abs_bernoulli_div_factorial_le_of_two_le hn).trans ?_
    gcongr
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]

/-- For every `n : ℕ`, `|bernoulli n / n!| * 2 ^ n ≤ 1`. -/
theorem abs_bernoulli_div_factorial_mul_two_pow_le_one (n : ℕ) :
    |((bernoulli n : ℚ) : ℝ) / (n ! : ℝ)| * 2 ^ n ≤ 1 := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num
  · have h1 := abs_bernoulli_div_factorial_le_of_two_le hn
    have h2pi : (2 * Real.pi)⁻¹ ^ n * 2 ^ n = (Real.pi)⁻¹ ^ n := by
      rw [mul_inv, mul_pow, mul_comm (2⁻¹ ^ n), mul_assoc, ← mul_pow]
      simp
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hpi_pow : (Real.pi)⁻¹ ^ n ≤ (Real.pi)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) hn
    calc
      |((bernoulli n : ℚ) : ℝ) / (n ! : ℝ)| * 2 ^ n
          ≤ (Real.pi ^ 2 / 3) * (2 * Real.pi)⁻¹ ^ n * 2 ^ n := by gcongr
      _ = (Real.pi ^ 2 / 3) * (Real.pi)⁻¹ ^ n := by rw [mul_assoc, h2pi]
      _ ≤ (Real.pi ^ 2 / 3) * (Real.pi)⁻¹ ^ 2 := by gcongr
      _ = 1 / 3 := by field_simp [Real.pi_pos.ne']
      _ ≤ 1 := by norm_num

variable (𝕂 A : Type*)

/-- The formal multilinear power series `∑ n, (B_n / n!) • a ^ n` representing `a / (exp a - 1)`. -/
def bernoulliSeries [Field 𝕂] [Ring A] [Algebra 𝕂 A] [TopologicalSpace A] [IsTopologicalRing A] :
    FormalMultilinearSeries 𝕂 A A :=
  FormalMultilinearSeries.ofScalars A fun n ↦ ((bernoulli n / n.factorial : ℚ) : 𝕂)

/-- Definitional formula for `NormedSpace.bernoulliSeries`. -/
theorem bernoulliSeries_def [Field 𝕂] [Ring A] [Algebra 𝕂 A] [TopologicalSpace A]
    [IsTopologicalRing A] :
    bernoulliSeries 𝕂 A =
      FormalMultilinearSeries.ofScalars A fun n ↦ ((bernoulli n / n.factorial : ℚ) : 𝕂) :=
  rfl

@[simp]
theorem bernoulliSeries_apply_const [Field 𝕂] [Ring A] [Algebra 𝕂 A] [TopologicalSpace A]
    [IsTopologicalRing A] (a : A) (n : ℕ) :
    bernoulliSeries 𝕂 A n (fun _ ↦ a) = ((bernoulli n / n.factorial : ℚ) : 𝕂) • a ^ n := by
  simp [bernoulliSeries, FormalMultilinearSeries.ofScalars]

/-- The Bernoulli generating operator series `∑' n, (B_n / n!) • a ^ n`, representing
`a / (exp a - 1)` on `‖a‖ < 2π`. -/
def bernoulliDivExpSubOne {A : Type*} [Field 𝕂] [Ring A] [Algebra 𝕂 A] [TopologicalSpace A]
    (a : A) : A :=
  ∑' n : ℕ, ((bernoulli n / n.factorial : ℚ) : 𝕂) • a ^ n

/-- Definitional formula for `NormedSpace.bernoulliDivExpSubOne`. -/
theorem bernoulliDivExpSubOne_def {A : Type*} [Field 𝕂] [Ring A] [Algebra 𝕂 A] [TopologicalSpace A]
    (a : A) :
    bernoulliDivExpSubOne 𝕂 a = ∑' n : ℕ, ((bernoulli n / n.factorial : ℚ) : 𝕂) • a ^ n :=
  rfl

/-- Compatibility between `bernoulliSeries.sum` and `bernoulliDivExpSubOne`. -/
theorem bernoulliSeries_sum_eq {A : Type*} [Field 𝕂] [Ring A] [Algebra 𝕂 A] [TopologicalSpace A]
    [IsTopologicalRing A] (a : A) :
    (bernoulliSeries 𝕂 A).sum a = bernoulliDivExpSubOne 𝕂 a := by
  simp only [FormalMultilinearSeries.sum, bernoulliSeries_apply_const, bernoulliDivExpSubOne_def]

@[simp]
theorem bernoulliDivExpSubOne_zero {A : Type*} [Field 𝕂] [Ring A] [Algebra 𝕂 A]
    [TopologicalSpace A] :
    bernoulliDivExpSubOne 𝕂 (0 : A) = 1 := by
  rw [bernoulliDivExpSubOne_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

section NormedBernoulli

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
/-- Norm summability of the Bernoulli series on `‖a‖ < 2 * Real.pi`. -/
theorem summable_norm_bernoulliDivExpSubOne {a : A} (ha : ‖a‖ < 2 * Real.pi) :
    Summable fun n : ℕ ↦ ‖((bernoulli n / n.factorial : ℚ) : ℝ) • a ^ n‖ := by
  rw [← summable_nat_add_iff 1]
  have hgeom : Summable fun n : ℕ ↦ 4 * ((2 * Real.pi)⁻¹ * ‖a‖) ^ (n + 1) :=
    ((summable_geometric_of_lt_one (by positivity)
      ((inv_mul_lt_one₀ (by positivity)).mpr ha)).comp_injective Nat.succ_injective).mul_left 4
  refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, Rat.cast_div, Rat.cast_natCast]
  calc
    |((bernoulli (n + 1) : ℚ) : ℝ) / ((n + 1)! : ℝ)| * ‖a ^ (n + 1)‖
        ≤ (4 * (2 * Real.pi)⁻¹ ^ (n + 1)) * ‖a‖ ^ (n + 1) :=
      mul_le_mul (abs_bernoulli_div_factorial_le (n + 1)) (norm_pow_le' a n.succ_pos)
        (norm_nonneg _) (by positivity)
    _ = 4 * ((2 * Real.pi)⁻¹ * ‖a‖) ^ (n + 1) := by rw [mul_pow]; ring

/-- Summability of `bernoulliDivExpSubOne ℝ a` for `‖a‖ < 2 * Real.pi`. -/
theorem summable_bernoulliDivExpSubOne {a : A} (ha : ‖a‖ < 2 * Real.pi) :
    Summable fun n : ℕ ↦ ((bernoulli n / n.factorial : ℚ) : ℝ) • a ^ n :=
  (summable_norm_bernoulliDivExpSubOne ha).of_norm

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem norm_list_ofFn_prod_le :
    ∀ {m : ℕ} (v : Fin m → A), ‖(List.ofFn v).prod‖ ≤ max ‖(1 : A)‖ 1 * ∏ i, ‖v i‖
  | 0, _ => by simp
  | m + 1, v => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    calc
      ‖v 0 * (List.ofFn fun i ↦ v i.succ).prod‖
          ≤ ‖v 0‖ * ‖(List.ofFn fun i ↦ v i.succ).prod‖ := norm_mul_le _ _
      _ ≤ ‖v 0‖ * (max ‖(1 : A)‖ 1 * ∏ i : Fin m, ‖v i.succ‖) :=
        mul_le_mul_of_nonneg_left (norm_list_ofFn_prod_le (fun i ↦ v i.succ)) (norm_nonneg _)
      _ = max ‖(1 : A)‖ 1 * (‖v 0‖ * ∏ i : Fin m, ‖v i.succ‖) := by ring

omit [CompleteSpace A] in
/-- The radius of convergence of `bernoulliSeries ℝ A` is at least `2 * Real.pi`. -/
theorem two_mul_pi_le_bernoulliSeries_radius :
    ENNReal.ofReal (2 * Real.pi) ≤ (bernoulliSeries ℝ A).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hr' : (r : ℝ) < 2 * Real.pi := by
    rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hr
  refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
  let C : ℝ := max ‖(1 : A)‖ 1
  have hC : 1 ≤ C := le_max_right _ _
  have hgeom : Summable fun n : ℕ ↦ (4 * C) * ((2 * Real.pi)⁻¹ * (r : ℝ)) ^ n :=
    (summable_geometric_of_lt_one (by positivity)
      ((inv_mul_lt_one₀ (by positivity)).mpr hr')).mul_left (4 * C)
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hnorm : ‖bernoulliSeries ℝ A n‖ ≤ C * |((bernoulli n : ℚ) : ℝ) / (n ! : ℝ)| := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    simp only [bernoulliSeries_def, FormalMultilinearSeries.ofScalars, _root_.smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, norm_smul, Real.norm_eq_abs, Rat.cast_div,
      Rat.cast_natCast]
    calc
      |((bernoulli n : ℚ) : ℝ) / (n ! : ℝ)| * ‖(List.ofFn v).prod‖
          ≤ |((bernoulli n : ℚ) : ℝ) / (n ! : ℝ)| * (C * ∏ i, ‖v i‖) :=
        mul_le_mul_of_nonneg_left (norm_list_ofFn_prod_le v) (abs_nonneg _)
      _ = C * |((bernoulli n : ℚ) : ℝ) / (n ! : ℝ)| * ∏ i, ‖v i‖ := by ring
  calc
    ‖bernoulliSeries ℝ A n‖ * (r : ℝ) ^ n
        ≤ (C * (4 * (2 * Real.pi)⁻¹ ^ n)) * (r : ℝ) ^ n :=
      mul_le_mul (hnorm.trans (mul_le_mul_of_nonneg_left (abs_bernoulli_div_factorial_le n)
        (by positivity))) le_rfl (by positivity) (by positivity)
    _ = (4 * C) * ((2 * Real.pi)⁻¹ * (r : ℝ)) ^ n := by rw [mul_pow]; ring

/-- `bernoulliDivExpSubOne ℝ` has a power series representation on `ball 0 (2 * Real.pi)`. -/
theorem hasFPowerSeriesOnBall_bernoulliDivExpSubOne :
    HasFPowerSeriesOnBall (bernoulliDivExpSubOne ℝ : A → A) (bernoulliSeries ℝ A) 0
      (ENNReal.ofReal (2 * Real.pi)) := by
  have h := (bernoulliSeries ℝ A).hasFPowerSeriesOnBall
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity))
      (two_mul_pi_le_bernoulliSeries_radius (A := A)))
  have heq : (bernoulliSeries ℝ A).sum = (bernoulliDivExpSubOne ℝ : A → A) :=
    funext (bernoulliSeries_sum_eq ℝ)
  simpa [heq] using h.mono (ENNReal.ofReal_pos.mpr (by positivity))
    (two_mul_pi_le_bernoulliSeries_radius (A := A))

/-- `bernoulliDivExpSubOne ℝ` is real-analytic on `ball 0 (2 * Real.pi)`. -/
theorem analyticOnNhd_bernoulliDivExpSubOne :
    AnalyticOnNhd ℝ (bernoulliDivExpSubOne ℝ : A → A) (Metric.ball 0 (2 * Real.pi)) := by
  intro x hx
  refine hasFPowerSeriesOnBall_bernoulliDivExpSubOne.analyticOnNhd x ?_
  rw [Metric.mem_eball, edist_dist]
  exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (Metric.mem_ball.mp hx)

private theorem bernoulli_cauchy_coeff (n : ℕ) :
    (∑ kl ∈ Finset.antidiagonal n,
      ((bernoulli kl.1 / kl.1.factorial : ℚ) : ℝ) * (((kl.2 + 1).factorial : ℕ) : ℝ)⁻¹) =
      if n = 0 then 1 else 0 := by
  have hq :
      (∑ kl ∈ Finset.antidiagonal n,
        (bernoulli kl.1 / kl.1.factorial : ℚ) * (((kl.2 + 1).factorial : ℚ)⁻¹)) =
      if n = 0 then 1 else 0 := by
    have hdiv := congrArg (· / (n ! : ℚ)) (bernoulli_spec' n)
    rw [Finset.sum_div] at hdiv
    have hsum :
        (∑ kl ∈ Finset.antidiagonal n,
          (bernoulli kl.1 / kl.1.factorial : ℚ) * (((kl.2 + 1).factorial : ℚ)⁻¹)) =
        ∑ kl ∈ Finset.antidiagonal n,
          (((kl.1 + kl.2).choose kl.2 : ℚ) / (kl.2 + 1) * bernoulli kl.1) / (n ! : ℚ) := by
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [Finset.mem_antidiagonal] at hkl
      have hch : ((kl.1 + kl.2).choose kl.2 : ℚ) = (n ! : ℚ) / ((kl.1 ! : ℚ) * (kl.2 ! : ℚ)) := by
        rw [Nat.add_choose, ← hkl]
        have hdvd := Nat.factorial_mul_factorial_dvd_factorial_add kl.1 kl.2
        have : ((kl.1 + kl.2)! / (kl.1 ! * kl.2 !) : ℕ) * (kl.1 ! * kl.2 !) = (kl.1 + kl.2)! :=
          Nat.div_mul_cancel hdvd
        have hcast : (((kl.1 + kl.2)! / (kl.1 ! * kl.2 !) : ℕ) : ℚ) *
            (((kl.1 ! * kl.2 !) : ℕ) : ℚ) = ((kl.1 + kl.2)! : ℚ) := by exact_mod_cast this
        rw [eq_div_iff (by positivity)]
        push_cast at hcast ⊢; exact hcast
      rw [hch, Nat.factorial_succ, Nat.cast_mul]
      have : (n ! : ℚ) ≠ 0 := by positivity
      have : (kl.1 ! : ℚ) ≠ 0 := by positivity
      have : (kl.2 ! : ℚ) ≠ 0 := by positivity
      have : ((kl.2 : ℚ) + 1) ≠ 0 := by positivity
      push_cast; field_simp
    rw [hsum, hdiv]
    split_ifs with hn <;> simp [hn]
  have hr := congrArg (algebraMap ℚ ℝ) hq
  by_cases hn : n = 0
  · subst hn; simp
  · simpa [hn] using hr

/-- Exact left inverse of `oneSubExpNegDivSelf ℝ (-a)` on `‖a‖ < 2 * Real.pi`. -/
theorem bernoulliDivExpSubOne_mul_oneSubExpNegDivSelf_neg {a : A} (ha : ‖a‖ < 2 * Real.pi) :
    bernoulliDivExpSubOne ℝ a * oneSubExpNegDivSelf ℝ (-a) = 1 := by
  have hs_exp : Summable fun n : ℕ ↦ ‖(((n + 1).factorial : ℝ)⁻¹) • a ^ n‖ := by
    have hexp : Summable fun n : ℕ ↦ max ‖(1 : A)‖ 1 * (‖a‖ ^ n / (n ! : ℝ)) :=
      (Real.summable_pow_div_factorial ‖a‖).mul_left _
    refine hexp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_smul, norm_inv, Real.norm_natCast]
    rcases n with _ | n
    · simp
    · have hfac : ((n + 1).factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      calc
        (((n + 2).factorial : ℝ)⁻¹) * ‖a ^ (n + 1)‖
            ≤ (((n + 1).factorial : ℝ)⁻¹) * ‖a‖ ^ (n + 1) :=
          mul_le_mul (inv_anti₀ (by positivity) hfac) (norm_pow_le' a (Nat.succ_pos n))
            (norm_nonneg _) (by positivity)
        _ ≤ max ‖(1 : A)‖ 1 * (‖a‖ ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
          rw [← div_eq_inv_mul]
          exact le_mul_of_one_le_left (by positivity) (le_max_right _ _)
  rw [bernoulliDivExpSubOne_def, oneSubExpNegDivSelf_eq_tsum]
  simp_rw [neg_neg]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_bernoulliDivExpSubOne ha) hs_exp]
  have hterm (n : ℕ) :
      (∑ kl ∈ Finset.antidiagonal n, (((bernoulli kl.1 / kl.1.factorial : ℚ) : ℝ) • a ^ kl.1) *
          (((kl.2 + 1).factorial⁻¹ : ℝ) • a ^ kl.2)) = if n = 0 then (1 : A) else 0 := by
    have hsum :
        (∑ kl ∈ Finset.antidiagonal n,
          (((bernoulli kl.1 / kl.1.factorial : ℚ) : ℝ) • a ^ kl.1) *
            (((kl.2 + 1).factorial⁻¹ : ℝ) • a ^ kl.2)) =
        (∑ kl ∈ Finset.antidiagonal n,
          ((bernoulli kl.1 / kl.1.factorial : ℚ) : ℝ) *
            (((kl.2 + 1).factorial : ℕ) : ℝ)⁻¹) • a ^ n := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [Finset.mem_antidiagonal] at hkl
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← pow_add, hkl]
    rw [hsum, bernoulli_cauchy_coeff n]
    split_ifs with hn <;> simp [hn]
  simp_rw [hterm]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

/-- Exact right inverse of `oneSubExpNegDivSelf ℝ (-a)` on `‖a‖ < 2 * Real.pi`. -/
theorem oneSubExpNegDivSelf_neg_mul_bernoulliDivExpSubOne {a : A} (ha : ‖a‖ < 2 * Real.pi) :
    oneSubExpNegDivSelf ℝ (-a) * bernoulliDivExpSubOne ℝ a = 1 := by
  have hcomm : Commute (oneSubExpNegDivSelf ℝ (-a)) (bernoulliDivExpSubOne ℝ a) := by
    rw [oneSubExpNegDivSelf_eq_tsum, bernoulliDivExpSubOne_def]
    simp_rw [neg_neg]
    exact Commute.tsum_left _ fun m ↦ Commute.tsum_right _ fun n ↦
      ((Commute.pow_pow (Commute.refl a) m n).smul_left _).smul_right _
  rw [hcomm.eq, bernoulliDivExpSubOne_mul_oneSubExpNegDivSelf_neg ha]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private theorem norm_pow_sub_pow_le {a b : A} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * r ^ (n - 1) * ‖a - b‖
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have hr : 0 ≤ r := (norm_nonneg a).trans ha
    have ih := norm_pow_sub_pow_le ha hb (n + 1)
    rw [Nat.add_one_sub_one] at ih
    have hdecomp : a ^ (n + 2) - b ^ (n + 2) = a * (a ^ (n + 1) - b ^ (n + 1)) +
        (a - b) * b ^ (n + 1) := by simp only [_root_.pow_succ']; noncomm_ring
    rw [hdecomp]
    calc
      ‖a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1)‖
          ≤ ‖a‖ * ‖a ^ (n + 1) - b ^ (n + 1)‖ + ‖a - b‖ * ‖b ^ (n + 1)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ r * (((n + 1 : ℕ) : ℝ) * r ^ n * ‖a - b‖) + ‖a - b‖ * r ^ (n + 1) := by
        have hbpow : ‖b ^ (n + 1)‖ ≤ r ^ (n + 1) :=
          (norm_pow_le' b (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg b) hb _)
        gcongr
      _ = ((n + 2 : ℕ) : ℝ) * r ^ (n + 1) * ‖a - b‖ := by
        push_cast; rw [_root_.pow_succ']; ring

/-- Explicit Lipschitz constant for `bernoulliDivExpSubOne ℝ` on `closedBall 0 r` (`r < 2π`). -/
def bernoulliLipschitzConst (r : ℝ) : ℝ≥0 :=
  ⟨∑' n : ℕ, |((bernoulli (n + 1) / (n + 1).factorial : ℚ) : ℝ)| *
      ((n + 1 : ℕ) : ℝ) * |r| ^ n,
    tsum_nonneg fun _ ↦ by positivity⟩

/-- Definitional formula for `NormedSpace.bernoulliLipschitzConst`. -/
theorem bernoulliLipschitzConst_def (r : ℝ) :
    (bernoulliLipschitzConst r : ℝ) =
      ∑' n : ℕ, |((bernoulli (n + 1) / (n + 1).factorial : ℚ) : ℝ)| *
        ((n + 1 : ℕ) : ℝ) * |r| ^ n :=
  rfl

/-- Summability of the Lipschitz majorant series for `|r| < 2 * Real.pi`. -/
theorem summable_bernoulliLipschitzConst {r : ℝ} (hr : |r| < 2 * Real.pi) :
    Summable fun n : ℕ ↦
      |((bernoulli (n + 1) / (n + 1).factorial : ℚ) : ℝ)| * ((n + 1 : ℕ) : ℝ) * |r| ^ n := by
  have hlt : ‖(2 * Real.pi)⁻¹ * |r|‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_lt_one₀ (by positivity)).mpr hr
  have hgeom : Summable fun n : ℕ ↦
      (4 * (2 * Real.pi)⁻¹) * ((n + 1 : ℕ) : ℝ) * ((2 * Real.pi)⁻¹ * |r|) ^ n := by
    have h1 : Summable fun n : ℕ ↦ (n : ℝ) * ((2 * Real.pi)⁻¹ * |r|) ^ n := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hlt
    have h2 : Summable fun n : ℕ ↦ ((2 * Real.pi)⁻¹ * |r|) ^ n :=
      summable_geometric_of_norm_lt_one hlt
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, mul_assoc] using
      (h1.add h2).mul_left (4 * (2 * Real.pi)⁻¹)
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hb := abs_bernoulli_div_factorial_le (n + 1)
  rw [_root_.pow_succ'] at hb
  have hb' : |((bernoulli (n + 1) / (n + 1).factorial : ℚ) : ℝ)| ≤
      4 * ((2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ ^ n) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using hb
  calc
    |((bernoulli (n + 1) / (n + 1).factorial : ℚ) : ℝ)| * ((n + 1 : ℕ) : ℝ) * |r| ^ n
        ≤ (4 * ((2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ ^ n)) * ((n + 1 : ℕ) : ℝ) * |r| ^ n := by
          gcongr
    _ = (4 * (2 * Real.pi)⁻¹) * ((n + 1 : ℕ) : ℝ) * ((2 * Real.pi)⁻¹ * |r|) ^ n := by
          rw [mul_pow]; ring

/-- Closed-ball Lipschitz regularity of `bernoulliDivExpSubOne ℝ` for `0 ≤ r < 2 * Real.pi`. -/
theorem lipschitzOnWith_bernoulliDivExpSubOne {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 2 * Real.pi) :
    LipschitzOnWith (bernoulliLipschitzConst r) (bernoulliDivExpSubOne ℝ : A → A)
      (Metric.closedBall 0 r) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [mem_closedBall_zero_iff] at hx hy
  have hsub :
      bernoulliDivExpSubOne ℝ x - bernoulliDivExpSubOne ℝ y =
        ∑' n : ℕ, ((bernoulli n / n.factorial : ℚ) : ℝ) • (x ^ n - y ^ n) := by
    rw [bernoulliDivExpSubOne_def, bernoulliDivExpSubOne_def,
      ← (summable_bernoulliDivExpSubOne (hx.trans_lt hr)).tsum_sub
        (summable_bernoulliDivExpSubOne (hy.trans_lt hr))]
    exact tsum_congr fun n ↦ (smul_sub _ _ _).symm
  have hrabs : |r| = r := abs_of_nonneg hr0
  have hsum_lip : Summable fun n : ℕ ↦
      |((bernoulli n / n.factorial : ℚ) : ℝ)| * (n : ℝ) * r ^ (n - 1) * ‖x - y‖ := by
    rw [← summable_nat_add_iff 1]
    have hs := (summable_bernoulliLipschitzConst (hrabs.symm ▸ hr)).mul_right ‖x - y‖
    simpa only [hrabs, Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one] using hs
  have hterm (n : ℕ) :
      ‖((bernoulli n / n.factorial : ℚ) : ℝ) • (x ^ n - y ^ n)‖ ≤
        |((bernoulli n / n.factorial : ℚ) : ℝ)| * (n : ℝ) * r ^ (n - 1) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |((bernoulli n / n.factorial : ℚ) : ℝ)| * ‖x ^ n - y ^ n‖
          ≤ |((bernoulli n / n.factorial : ℚ) : ℝ)| * ((n : ℝ) * r ^ (n - 1) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le hx hy n) (abs_nonneg _)
      _ = _ := by ring
  have hsum_diff : Summable fun n : ℕ ↦
      ‖((bernoulli n / n.factorial : ℚ) : ℝ) • (x ^ n - y ^ n)‖ :=
    hsum_lip.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [dist_eq_norm, hsub]
  calc
    ‖∑' n : ℕ, ((bernoulli n / n.factorial : ℚ) : ℝ) • (x ^ n - y ^ n)‖
        ≤ ∑' n : ℕ, ‖((bernoulli n / n.factorial : ℚ) : ℝ) • (x ^ n - y ^ n)‖ :=
      norm_tsum_le_tsum_norm hsum_diff
    _ ≤ ∑' n : ℕ, |((bernoulli n / n.factorial : ℚ) : ℝ)| * (n : ℝ) * r ^ (n - 1) * ‖x - y‖ :=
      hsum_diff.tsum_le_tsum hterm hsum_lip
    _ = (bernoulliLipschitzConst r : ℝ) * dist x y := by
      rw [hsum_lip.tsum_eq_zero_add]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, Nat.add_one_sub_one, tsum_mul_right,
        bernoulliLipschitzConst_def, hrabs, dist_eq_norm]

end NormedBernoulli

end BernoulliSeries

end NormedSpace

/-! ### 2. The Magnus Differential Equation and Closed Lie-Subalgebra Invariance -/

section
open TauCeti TauCeti.Lie

namespace LieGroup

section MagnusODE

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Right-trivialized conjugation identity for the Banach-algebra `dexp` factor:
`exp x * banachDexpFactor x y = banachDexpFactor (-x) y * exp x`. -/
theorem exp_mul_banachDexpFactor_apply (x y : R) :
    NormedSpace.exp x * banachDexpFactor x y = banachDexpFactor (-x) y * NormedSpace.exp x := by
  rw [banachDexpFactor_apply_eq_integral, banachDexpFactor_apply_eq_integral]
  have hint₁ : IntervalIntegrable
      (fun t : ℝ ↦ NormedSpace.exp (-(t • x)) * y * NormedSpace.exp (t • x)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint₂ : IntervalIntegrable
      (fun t : ℝ ↦ NormedSpace.exp (-(t • (-x))) * y * NormedSpace.exp (t • (-x))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [← ContinuousLinearMap.mul_apply' ℝ,
    ← (ContinuousLinearMap.mul ℝ R (NormedSpace.exp x)).intervalIntegral_comp_comm hint₁]
  have hmulR : ∀ z : R,
      z * NormedSpace.exp x = ((ContinuousLinearMap.mul ℝ R).flip (NormedSpace.exp x)) z :=
    fun _ ↦ rfl
  rw [hmulR,
    ← ((ContinuousLinearMap.mul ℝ R).flip (NormedSpace.exp x)).intervalIntegral_comp_comm hint₂]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ ((ContinuousLinearMap.mul ℝ R).flip (NormedSpace.exp x))
      (NormedSpace.exp (-(t • (-x))) * y * NormedSpace.exp (t • (-x)))) 1 (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, smul_neg, neg_neg]
  have hc₁ : Commute x (-(t • x)) := (Commute.refl x).smul_right t |>.neg_right
  have hc₂ : Commute (-((1 - t) • x)) x := (Commute.refl x).smul_left (1 - t) |>.neg_left
  rw [← mul_assoc, ← mul_assoc, ← NormedSpace.exp_add_of_commute hc₁,
    mul_assoc _ _ (NormedSpace.exp x), ← NormedSpace.exp_add_of_commute hc₂]
  congr 1
  · congr 1; congr 1; module
  · congr 1; module

/-- Right-trivialized Fréchet derivative of the Banach-algebra exponential. -/
theorem fderiv_exp_apply_eq_banachDexpFactor_neg_mul_exp (x y : R) :
    fderiv ℝ NormedSpace.exp x y = banachDexpFactor (-x) y * NormedSpace.exp x := by
  rw [TauCeti.fderiv_exp, expFDeriv_apply_eq_exp_mul_banachDexpFactor,
    exp_mul_banachDexpFactor_apply]

omit [CompleteSpace R] in
/-- Operator-norm bound `‖continuousCommutator ℝ x‖ ≤ 2 * ‖x‖`. -/
theorem norm_continuousCommutator_le (x : R) : ‖continuousCommutator ℝ x‖ ≤ 2 * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [continuousCommutator_apply]
  calc
    ‖x * y - y * x‖ ≤ ‖x * y‖ + ‖y * x‖ := norm_sub_le _ _
    _ ≤ ‖x‖ * ‖y‖ + ‖y‖ * ‖x‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖x‖ * ‖y‖ := by ring

/-- The inverse differential operator of the exponential in the Magnus expansion:
`dexp_{-x}⁻¹ = bernoulliDivExpSubOne ℝ (ad x)`. -/
def magnusDexpInv (x : R) : R →L[ℝ] R :=
  NormedSpace.bernoulliDivExpSubOne ℝ (continuousCommutator ℝ x)

omit [CompleteSpace R] in
/-- Definitional formula for `LieGroup.magnusDexpInv`. -/
theorem magnusDexpInv_def (x : R) :
    magnusDexpInv x = NormedSpace.bernoulliDivExpSubOne ℝ (continuousCommutator ℝ x) := rfl

omit [CompleteSpace R] in
@[simp, grind =]
theorem magnusDexpInv_apply (x y : R) :
    magnusDexpInv x y = (NormedSpace.bernoulliDivExpSubOne ℝ (continuousCommutator ℝ x)) y := rfl

omit [CompleteSpace R] in
@[simp]
theorem magnusDexpInv_zero : magnusDexpInv (0 : R) = 1 := by
  rw [magnusDexpInv_def, map_zero, NormedSpace.bernoulliDivExpSubOne_zero]

/-- On `‖x‖ < π`, `banachDexpFactor (-x)` is the left inverse of `magnusDexpInv x`. -/
theorem banachDexpFactor_neg_mul_magnusDexpInv {x : R} (hx : ‖x‖ < Real.pi) :
    banachDexpFactor (-x) * magnusDexpInv x = 1 := by
  rw [banachDexpFactor_eq_oneSubExpNegDivSelf, map_neg, magnusDexpInv_def]
  exact NormedSpace.oneSubExpNegDivSelf_neg_mul_bernoulliDivExpSubOne
    ((norm_continuousCommutator_le x).trans_lt (by linarith))

/-- On `‖x‖ < π`, `magnusDexpInv x` is the left inverse of `banachDexpFactor (-x)`. -/
theorem magnusDexpInv_mul_banachDexpFactor_neg {x : R} (hx : ‖x‖ < Real.pi) :
    magnusDexpInv x * banachDexpFactor (-x) = 1 := by
  rw [banachDexpFactor_eq_oneSubExpNegDivSelf, map_neg, magnusDexpInv_def]
  exact NormedSpace.bernoulliDivExpSubOne_mul_oneSubExpNegDivSelf_neg
    ((norm_continuousCommutator_le x).trans_lt (by linarith))

/-- Pointwise left-inverse identity `banachDexpFactor (-x) (magnusDexpInv x y) = y`. -/
theorem banachDexpFactor_neg_magnusDexpInv_apply {x : R} (hx : ‖x‖ < Real.pi) (y : R) :
    banachDexpFactor (-x) (magnusDexpInv x y) = y := by
  have h := congrArg (fun T : R →L[ℝ] R ↦ T y) (banachDexpFactor_neg_mul_magnusDexpInv hx)
  change banachDexpFactor (-x) (magnusDexpInv x y) = y at h
  exact h

/-- Pointwise right-inverse identity `magnusDexpInv x (banachDexpFactor (-x) y) = y`. -/
theorem magnusDexpInv_banachDexpFactor_neg_apply {x : R} (hx : ‖x‖ < Real.pi) (y : R) :
    magnusDexpInv x (banachDexpFactor (-x) y) = y := by
  have h := congrArg (fun T : R →L[ℝ] R ↦ T y) (magnusDexpInv_mul_banachDexpFactor_neg hx)
  change magnusDexpInv x (banachDexpFactor (-x) y) = y at h
  exact h

/-- **Magnus Differential Equation Equivalence**: for `‖Ω t‖ < π`, `exp ∘ Ω` has derivative
`A * exp (Ω t)` within `S` at `t` iff `Ω' = magnusDexpInv (Ω t) A`. -/
theorem hasDerivWithinAt_exp_iff_hasDerivWithinAt_magnusODE {Ω : ℝ → R} {Ω' A : R}
    {S : Set ℝ} {t : ℝ} (hΩ : HasDerivWithinAt Ω Ω' S t) (hS : UniqueDiffWithinAt ℝ S t)
    (hnorm : ‖Ω t‖ < Real.pi) :
    HasDerivWithinAt (fun s ↦ NormedSpace.exp (Ω s)) (A * NormedSpace.exp (Ω t)) S t ↔
      Ω' = magnusDexpInv (Ω t) A := by
  have hexp_fderiv : HasFDerivAt (NormedSpace.exp : R → R)
      (fderiv ℝ NormedSpace.exp (Ω t)) (Ω t) := by
    rw [TauCeti.fderiv_exp]; exact TauCeti.hasFDerivAt_exp (Ω t)
  have hcomp : HasDerivWithinAt (fun s ↦ NormedSpace.exp (Ω s))
      (banachDexpFactor (-Ω t) Ω' * NormedSpace.exp (Ω t)) S t := by
    simpa only [Function.comp_def, fderiv_exp_apply_eq_banachDexpFactor_neg_mul_exp] using
      hexp_fderiv.comp_hasDerivWithinAt t hΩ
  constructor
  · intro hY
    have hmul := congrArg (· * NormedSpace.exp (-Ω t))
      (ContinuousLinearMap.toSpanSingleton_inj.mp
        (hS.eq hcomp.hasFDerivWithinAt hY.hasFDerivWithinAt))
    have h1 : NormedSpace.exp (Ω t) * NormedSpace.exp (-Ω t) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.refl (Ω t)).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
    rw [mul_assoc, mul_assoc, h1, mul_one, mul_one] at hmul
    have hinv := congrArg (magnusDexpInv (Ω t)) hmul
    rwa [magnusDexpInv_banachDexpFactor_neg_apply hnorm] at hinv
  · intro hEq
    subst hEq
    simpa only [banachDexpFactor_neg_magnusDexpInv_apply hnorm] using hcomp

/-- Closed-ball Lipschitz regularity of `x ↦ magnusDexpInv x a` on `closedBall 0 r` (`r < π`). -/
theorem lipschitzOnWith_magnusDexpInv (a : R) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.pi) :
    LipschitzOnWith (2 * NormedSpace.bernoulliLipschitzConst (2 * r) * ‖a‖₊)
      (fun x : R ↦ magnusDexpInv x a) (Metric.closedBall 0 r) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [mem_closedBall_zero_iff] at hx hy
  have hcx : continuousCommutator ℝ x ∈ Metric.closedBall (0 : R →L[ℝ] R) (2 * r) :=
    mem_closedBall_zero_iff.mpr ((norm_continuousCommutator_le x).trans (by gcongr))
  have hcy : continuousCommutator ℝ y ∈ Metric.closedBall (0 : R →L[ℝ] R) (2 * r) :=
    mem_closedBall_zero_iff.mpr ((norm_continuousCommutator_le y).trans (by gcongr))
  have h1 := (NormedSpace.lipschitzOnWith_bernoulliDivExpSubOne (A := R →L[ℝ] R)
    (by positivity) (by linarith)).dist_le_mul _ hcx _ hcy
  have hdist_c : dist (continuousCommutator ℝ x) (continuousCommutator ℝ y) ≤ 2 * dist x y := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact norm_continuousCommutator_le (x - y)
  have hop : ‖magnusDexpInv x - magnusDexpInv y‖ ≤
      (NormedSpace.bernoulliLipschitzConst (2 * r) : ℝ) * (2 * dist x y) := by
    rw [← dist_eq_norm]
    exact h1.trans (mul_le_mul_of_nonneg_left hdist_c (by positivity))
  rw [dist_eq_norm]
  calc
    ‖magnusDexpInv x a - magnusDexpInv y a‖
        ≤ ‖magnusDexpInv x - magnusDexpInv y‖ * ‖a‖ :=
      ContinuousLinearMap.le_opNorm (magnusDexpInv x - magnusDexpInv y) a
    _ ≤ ((NormedSpace.bernoulliLipschitzConst (2 * r) : ℝ) * (2 * dist x y)) * ‖a‖ := by
      gcongr
    _ = ((2 * NormedSpace.bernoulliLipschitzConst (2 * r) * ‖a‖₊ : ℝ≥0) : ℝ) * dist x y := by
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm]; ring

/-- Uniqueness for the Magnus ODE on `[0, T]` inside any closed ball of radius `r < π`. -/
theorem eqOn_of_hasDerivWithinAt_magnusODE {A : ℝ → R} {Ω₁ Ω₂ : ℝ → R} {T r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < Real.pi) (hA : ContinuousOn A (Icc 0 T))
    (hΩ₁_cont : ContinuousOn Ω₁ (Icc 0 T))
    (hΩ₁_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt Ω₁ (magnusDexpInv (Ω₁ t) (A t)) (Ici t) t)
    (hΩ₁_ball : ∀ t ∈ Ico 0 T, Ω₁ t ∈ Metric.closedBall 0 r)
    (hΩ₂_cont : ContinuousOn Ω₂ (Icc 0 T))
    (hΩ₂_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt Ω₂ (magnusDexpInv (Ω₂ t) (A t)) (Ici t) t)
    (hΩ₂_ball : ∀ t ∈ Ico 0 T, Ω₂ t ∈ Metric.closedBall 0 r) (h0 : Ω₁ 0 = Ω₂ 0) :
    EqOn Ω₁ Ω₂ (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let Mnn : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  let K : ℝ≥0 := 2 * NormedSpace.bernoulliLipschitzConst (2 * r) * Mnn
  have hv : ∀ t ∈ Ico 0 T, LipschitzOnWith K (fun x : R ↦ magnusDexpInv x (A t))
      (Metric.closedBall 0 r) := fun t ht ↦
    (lipschitzOnWith_magnusDexpInv (A t) hr0 hr).weaken
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mp
        ((hM t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))) bot_le)
  exact ODE_solution_unique_of_mem_Icc_right hv hΩ₁_cont hΩ₁_deriv hΩ₁_ball hΩ₂_cont hΩ₂_deriv
    hΩ₂_ball h0

/-- Closed Lie-subalgebra invariance of `magnusDexpInv`. -/
theorem magnusDexpInv_mem_of_isClosed (g : LieSubalgebra ℝ R) (hg : IsClosed (g : Set R))
    {x a : R} (hx : x ∈ g) (hnorm : ‖x‖ < Real.pi) (ha : a ∈ g) :
    magnusDexpInv x a ∈ g := by
  have had_pow (n : ℕ) : ((continuousCommutator ℝ x) ^ n) a ∈ g := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [show (continuousCommutator ℝ x) ^ (n + 1) =
          continuousCommutator ℝ x * (continuousCommutator ℝ x) ^ n from _root_.pow_succ' _ n]
      change continuousCommutator ℝ x (((continuousCommutator ℝ x) ^ n) a) ∈ g
      rw [continuousCommutator_apply]
      exact g.lie_mem hx ih
  have had : ‖continuousCommutator ℝ x‖ < 2 * Real.pi :=
    (norm_continuousCommutator_le x).trans_lt (by linarith)
  have hsum : Summable fun n : ℕ ↦
      ((bernoulli n / n.factorial : ℚ) : ℝ) • ((continuousCommutator ℝ x) ^ n) a :=
    (NormedSpace.summable_bernoulliDivExpSubOne had).mapL (ContinuousLinearMap.apply ℝ R a)
  have hval : magnusDexpInv x a = ∑' n : ℕ,
      ((bernoulli n / n.factorial : ℚ) : ℝ) • ((continuousCommutator ℝ x) ^ n) a := by
    rw [magnusDexpInv_def, NormedSpace.bernoulliDivExpSubOne_def]
    exact (ContinuousLinearMap.apply ℝ R a).map_tsum
      (NormedSpace.summable_bernoulliDivExpSubOne had)
  rw [hval]
  exact hg.mem_of_tendsto hsum.hasSum (Eventually.of_forall fun s ↦
    g.toSubmodule.sum_mem fun n _ ↦ g.smul_mem _ (had_pow n))

end MagnusODE

end LieGroup

/-! ### 3. Dyson Time-Ordered Picard Series and Global Invertibility -/

namespace LieGroup

section DysonSeries

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
theorem integral_norm_mono {A : ℝ → R} {T t : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, ‖A s‖ ≤ ∫ s in (0 : ℝ)..T, ‖A s‖ :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((continuous_norm.comp_continuousOn hA).intervalIntegrable_of_Icc hT)

theorem continuousOn_primitive_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T)) :
    ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (Icc 0 T) := by
  have hint : IntegrableOn f [[0, T]] volume := by
    simpa [uIcc_of_le hT] using hf.integrableOn_Icc
  simpa [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hint

theorem continuousOn_integral_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {T : ℝ} (_hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, f s) (f t) (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hf t ht) c hc
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds t hδ] with u hu huIcc
  have hsub : (∫ s in (0 : ℝ)..u, f s) - (∫ s in (0 : ℝ)..t, f s) - (u - t) • f t =
      ∫ s in t..u, (f s - f t) := by
    have h0u : IntervalIntegrable f volume 0 u :=
      (hf.mono (by rw [uIcc_of_le huIcc.1]; exact Icc_subset_Icc_right huIcc.2)).intervalIntegrable
    have h0t : IntervalIntegrable f volume 0 t :=
      (hf.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0t (h0t.symm.trans h0u)
    rw [sub_eq_iff_eq_add'.mpr hadd.symm,
      intervalIntegral.integral_sub (h0t.symm.trans h0u) intervalIntegrable_const,
      intervalIntegral.integral_const]
  rw [hsub]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c) fun s hs ↦ ?_).trans
    (by simp only [Real.norm_eq_abs, le_refl])
  have hsIcc : s ∈ Icc 0 T := by
    rcases le_total t u with htu | hut
    · rw [uIoc_of_le htu] at hs; exact ⟨ht.1.trans hs.1.le, hs.2.trans huIcc.2⟩
    · rw [uIoc_comm, uIoc_of_le hut] at hs; exact ⟨huIcc.1.trans hs.1.le, hs.2.trans ht.2⟩
  have hdist : dist s t < δ := by
    rw [Real.dist_eq]
    rcases le_total t u with htu | hut
    · rw [uIoc_of_le htu] at hs
      exact (abs_of_pos (sub_pos.mpr hs.1) ▸ sub_le_sub_right hs.2 t).trans_lt
        (by simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htu)] using hu)
    · rw [uIoc_comm, uIoc_of_le hut] at hs
      have hneg : s - t ≤ 0 := sub_nonpos.mpr hs.2
      rw [abs_of_nonpos hneg, neg_sub]
      exact (sub_le_sub_left hs.1.le t).trans_lt
        (by simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hut), neg_sub] using hu)
  simpa [dist_eq_norm] using (hball hsIcc hdist).le

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
theorem integral_pow_mul_norm_eq {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..t, (∫ u in (0 : ℝ)..s, ‖A u‖) ^ n * ‖A s‖) =
      (∫ u in (0 : ℝ)..t, ‖A u‖) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  let a : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, ‖A u‖
  have hna : ContinuousOn (fun s ↦ ‖A s‖) (Icc 0 T) := continuous_norm.comp_continuousOn hA
  have ha_cont : ContinuousOn a (Icc 0 T) := continuousOn_primitive_Icc hT hna
  have hF_cont : ContinuousOn (fun s ↦ a s ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (Icc 0 t) :=
    ((ha_cont.mono (Icc_subset_Icc_right ht.2)).pow (n + 1)).div_const _
  have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun u ↦ a u ^ (n + 1) / ((n + 1 : ℕ) : ℝ))
      (a s ^ n * ‖A s‖) s := by
    intro s hs
    have hsT : s ∈ Icc 0 T := Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hs)
    have ha_d := (continuousOn_integral_hasDerivWithinAt hT hna hsT).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    have hpow := (ha_d.pow (n + 1)).div_const ((n + 1 : ℕ) : ℝ)
    convert hpow using 1
    have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_one_sub_one]
    change a s ^ n * ‖A s‖ = ((n : ℝ) + 1) * a s ^ n * ‖A s‖ / ((n : ℝ) + 1)
    field_simp [hn0]
  have hint_f : IntervalIntegrable (fun s ↦ a s ^ n * ‖A s‖) volume 0 t :=
    (((ha_cont.mono (Icc_subset_Icc_right ht.2)).pow n).mul
      (hna.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
  simpa [a] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hF_cont hF_deriv hint_f

/-- The `n`-th Dyson time-ordered Picard iterate of `A : ℝ → R` anchored at `0`. -/
def dysonIter (A : ℝ → R) : ℕ → ℝ → R
  | 0, _ => 1
  | n + 1, t => ∫ s in (0 : ℝ)..t, A s * dysonIter A n s

omit [CompleteSpace R] in
@[simp]
theorem dysonIter_zero (A : ℝ → R) (t : ℝ) : dysonIter A 0 t = 1 := rfl

omit [CompleteSpace R] in
theorem dysonIter_succ (A : ℝ → R) (n : ℕ) (t : ℝ) :
    dysonIter A (n + 1) t = ∫ s in (0 : ℝ)..t, A s * dysonIter A n s := rfl

omit [CompleteSpace R] in
@[simp]
theorem dysonIter_succ_zero (A : ℝ → R) (n : ℕ) : dysonIter A (n + 1) 0 = 0 := by
  simp [dysonIter_succ]

omit [CompleteSpace R] in
/-- Continuity of `dysonIter A n` on `[0, T]` when `A` is continuous on `[0, T]`. -/
theorem continuousOn_dysonIter {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) :
    ∀ n : ℕ, ContinuousOn (dysonIter A n) (Icc 0 T)
  | 0 => continuousOn_const
  | n + 1 => continuousOn_primitive_Icc hT (hA.mul (continuousOn_dysonIter hT hA n))

omit [CompleteSpace R] in
/-- Factorial norm estimate for the Dyson Picard iterates on `[0, T]`. -/
theorem norm_dysonIter_le {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) :
    ∀ (n : ℕ) {t : ℝ}, t ∈ Icc 0 T →
      ‖dysonIter A n t‖ ≤ ‖(1 : R)‖ * (∫ s in (0 : ℝ)..t, ‖A s‖) ^ n / (n ! : ℝ)
  | 0, _, _ => by simp
  | n + 1, t, ht => by
    have ih {s : ℝ} (hs : s ∈ Icc 0 T) := norm_dysonIter_le hT hA n hs
    have hna : ContinuousOn (fun s ↦ ‖A s‖) (Icc 0 T) := continuous_norm.comp_continuousOn hA
    have ha_cont := continuousOn_primitive_Icc hT hna
    have hbound_int : IntervalIntegrable
        (fun s ↦ ‖(1 : R)‖ / (n ! : ℝ) * ((∫ u in (0 : ℝ)..s, ‖A u‖) ^ n * ‖A s‖))
        volume 0 t :=
      (ContinuousOn.const_mul (((ha_cont.mono (Icc_subset_Icc_right ht.2)).pow n).mul
        (hna.mono (Icc_subset_Icc_right ht.2))) _).intervalIntegrable_of_Icc ht.1
    rw [dysonIter_succ]
    have hnorm_le :
        ‖∫ s in (0 : ℝ)..t, A s * dysonIter A n s‖ ≤
          ∫ s in (0 : ℝ)..t,
            ‖(1 : R)‖ / (n ! : ℝ) * ((∫ u in (0 : ℝ)..s, ‖A u‖) ^ n * ‖A s‖) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun s hs ↦ ?_) hbound_int
      have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      calc
        ‖A s * dysonIter A n s‖ ≤ ‖A s‖ * ‖dysonIter A n s‖ := norm_mul_le _ _
        _ ≤ ‖A s‖ * (‖(1 : R)‖ * (∫ u in (0 : ℝ)..s, ‖A u‖) ^ n / (n ! : ℝ)) :=
          mul_le_mul_of_nonneg_left (ih hsIcc) (norm_nonneg _)
        _ = ‖(1 : R)‖ / (n ! : ℝ) * ((∫ u in (0 : ℝ)..s, ‖A u‖) ^ n * ‖A s‖) := by ring
    refine hnorm_le.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_norm_eq hT hA n ht,
      Nat.factorial_succ, Nat.cast_mul]
    ring

/-- The **Dyson time-ordered series** `Y_A(t) = ∑' n, dysonIter A n t`. -/
def dysonSeries (A : ℝ → R) (t : ℝ) : R :=
  ∑' n : ℕ, dysonIter A n t

omit [CompleteSpace R] in
theorem dysonSeries_def (A : ℝ → R) (t : ℝ) :
    dysonSeries A t = ∑' n : ℕ, dysonIter A n t := rfl

omit [CompleteSpace R] in
@[simp]
theorem dysonSeries_zero (A : ℝ → R) : dysonSeries A 0 = 1 := by
  rw [dysonSeries_def, tsum_eq_single 0]
  · simp
  · intro n hn; cases n with | zero => exact (hn rfl).elim | succ n => simp

omit [CompleteSpace R] in
/-- Uniform norm summability for `dysonSeries A`. -/
theorem summable_norm_dysonIter {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Summable fun n : ℕ ↦ ‖dysonIter A n t‖ := by
  have hexp : Summable fun n : ℕ ↦
      ‖(1 : R)‖ * ((∫ s in (0 : ℝ)..T, ‖A s‖) ^ n / (n ! : ℝ)) :=
    (Real.summable_pow_div_factorial _).mul_left _
  refine hexp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have ha_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖A s‖ :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
  calc
    ‖dysonIter A n t‖ ≤ ‖(1 : R)‖ * (∫ s in (0 : ℝ)..t, ‖A s‖) ^ n / (n ! : ℝ) :=
      norm_dysonIter_le hT hA n ht
    _ ≤ ‖(1 : R)‖ * ((∫ s in (0 : ℝ)..T, ‖A s‖) ^ n / (n ! : ℝ)) := by
      rw [mul_div_assoc]; gcongr; exact integral_norm_mono hT hA ht

/-- Exponential deviation bound `‖dysonSeries A t - 1‖ ≤ ‖(1 : R)‖ * (exp (∫₀ᵗ ‖A‖) - 1)`. -/
theorem norm_dysonSeries_sub_one_le {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖dysonSeries A t - 1‖ ≤ ‖(1 : R)‖ * (Real.exp (∫ s in (0 : ℝ)..t, ‖A s‖) - 1) := by
  have hs := (summable_norm_dysonIter hT hA ht).of_norm
  rw [dysonSeries_def, hs.tsum_eq_zero_add, dysonIter_zero, add_sub_cancel_left]
  have hexp : HasSum
      (fun n : ℕ ↦ ‖(1 : R)‖ * ((∫ s in (0 : ℝ)..t, ‖A s‖) ^ (n + 1) / ((n + 1)! : ℝ)))
      (‖(1 : R)‖ * (Real.exp (∫ s in (0 : ℝ)..t, ‖A s‖) - 1)) := by
    simpa [Real.exp_eq_exp_ℝ] using ((hasSum_nat_add_iff' 1).2
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (∫ s in (0 : ℝ)..t, ‖A s‖))).mul_left ‖(1 : R)‖
  refine tsum_of_norm_bounded hexp fun n ↦ ?_
  exact (norm_dysonIter_le hT hA (n + 1) ht).trans_eq (by ring)

/-- Continuity of `dysonSeries A` on `[0, T]`. -/
theorem continuousOn_dysonSeries {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) :
    ContinuousOn (dysonSeries A) (Icc 0 T) := by
  have hsum : Summable fun n : ℕ ↦
      ‖(1 : R)‖ * ((∫ s in (0 : ℝ)..T, ‖A s‖) ^ n / (n ! : ℝ)) :=
    (Real.summable_pow_div_factorial _).mul_left _
  have hunif : TendstoUniformlyOn (fun s t ↦ ∑ n ∈ s, dysonIter A n t)
      (dysonSeries A) atTop (Icc 0 T) := by
    refine tendstoUniformlyOn_tsum hsum fun n t ht ↦ ?_
    have ha_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖A s‖ :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
    exact (norm_dysonIter_le hT hA n ht).trans
      (by rw [mul_div_assoc]; gcongr; exact integral_norm_mono hT hA ht)
  refine hunif.continuousOn (Eventually.of_forall fun fs ↦ ?_).frequently
  induction fs using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | insert n fs hn ih =>
    simp_rw [Finset.sum_insert hn]
    exact (continuousOn_dysonIter hT hA n).add ih

/-- Integral fixed-point equation `dysonSeries A t = 1 + ∫ s in 0..t, A s * dysonSeries A s`. -/
theorem dysonSeries_eq_one_add_integral {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dysonSeries A t = 1 + ∫ s in (0 : ℝ)..t, A s * dysonSeries A s := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hMnn : 0 ≤ max M 0 := le_max_right _ _
  have h_integrable (n : ℕ) :
      Integrable (fun s ↦ A s * dysonIter A n s) (volume.restrict (Ioc 0 t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
      (((hA.mono (Icc_subset_Icc_right ht.2)).mul ((continuousOn_dysonIter hT hA n).mono
        (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1)
  have h_norm_sum : Summable fun n : ℕ ↦ ∫ s in Ioc 0 t, ‖A s * dysonIter A n s‖ := by
    have hbound : Summable fun n : ℕ ↦
        (max M 0 * ‖(1 : R)‖ * ((∫ s in (0 : ℝ)..T, ‖A s‖) ^ n / (n ! : ℝ))) * t :=
      (((Real.summable_pow_div_factorial _).mul_left (max M 0 * ‖(1 : R)‖)).mul_right t)
    refine hbound.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have h_ae : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)),
        ‖A s * dysonIter A n s‖ ≤
          max M 0 * ‖(1 : R)‖ * ((∫ u in (0 : ℝ)..T, ‖A u‖) ^ n / (n ! : ℝ)) := by
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦ ?_)
      have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have ha_nn : 0 ≤ ∫ u in (0 : ℝ)..s, ‖A u‖ :=
        intervalIntegral.integral_nonneg hsIcc.1 fun _ _ ↦ norm_nonneg _
      calc
        ‖A s * dysonIter A n s‖ ≤ ‖A s‖ * ‖dysonIter A n s‖ := norm_mul_le _ _
        _ ≤ max M 0 * (‖(1 : R)‖ * (∫ u in (0 : ℝ)..s, ‖A u‖) ^ n / (n ! : ℝ)) :=
          mul_le_mul ((hM s hsIcc).trans (le_max_left _ _))
            (norm_dysonIter_le hT hA n hsIcc) (norm_nonneg _) hMnn
        _ ≤ max M 0 * ‖(1 : R)‖ * ((∫ u in (0 : ℝ)..T, ‖A u‖) ^ n / (n ! : ℝ)) := by
          rw [mul_assoc, mul_div_assoc]; gcongr; exact integral_norm_mono hT hA hsIcc
    exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const _) h_ae).trans_eq (by simp [sub_zero, max_eq_left ht.1]; ring)
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm h_integrable h_norm_sum
  have hcongr : (∫ s in (0 : ℝ)..t, A s * dysonSeries A s) =
      ∫ s in Ioc 0 t, ∑' n : ℕ, A s * dysonIter A n s := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hss := (summable_norm_dysonIter hT hA ⟨hs.1.le, hs.2.trans ht.2⟩).of_norm
    rw [dysonSeries_def, ← hss.tsum_mul_left]
  rw [hcongr, ← htsum]
  have hs_t := (summable_norm_dysonIter hT hA ht).of_norm
  rw [dysonSeries_def, hs_t.tsum_eq_zero_add, dysonIter_zero]
  congr 1
  exact tsum_congr fun n ↦ by rw [dysonIter_succ, intervalIntegral.integral_of_le ht.1]

/-- **Dyson Series Differential Equation**: `dysonSeries A` solves `Y'(t) = A(t) * Y(t)` within
`Icc 0 T`. -/
theorem hasDerivWithinAt_dysonSeries {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (dysonSeries A) (A t * dysonSeries A t) (Icc 0 T) t := by
  have hprod : ContinuousOn (fun s ↦ A s * dysonSeries A s) (Icc 0 T) :=
    hA.mul (continuousOn_dysonSeries hT hA)
  exact ((continuousOn_integral_hasDerivWithinAt hT hprod ht).const_add 1).congr_of_mem
    (fun s hs ↦ by simp [dysonSeries_eq_one_add_integral hT hA hs]) ht

/-- Uniqueness for the linear propagator equation `Y'(t) = A(t) * Y(t)` on `[0, T]`. -/
theorem eqOn_dysonSeries_of_hasDerivWithinAt {A Y : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hY_cont : ContinuousOn Y (Icc 0 T))
    (hY_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt Y (A t * Y t) (Ici t) t) (hY0 : Y 0 = 1) :
    EqOn Y (dysonSeries A) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let Mnn : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hv : ∀ t ∈ Ico 0 T, LipschitzOnWith Mnn (fun x : R ↦ A t * x) univ := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((hM t (Ico_subset_Icc_self ht)).trans (le_max_left _ _)) (norm_nonneg _))
  have hD_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (dysonSeries A) (A t * dysonSeries A t) (Ici t) t := fun t ht ↦
    (hasDerivWithinAt_dysonSeries hT hA (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2, fun _ hx ↦ ⟨ht.1.trans hx.2, hx.1.le⟩⟩)
  exact ODE_solution_unique_of_mem_Icc_right hv hY_cont hY_deriv (fun _ _ ↦ mem_univ _)
    (continuousOn_dysonSeries hT hA) hD_deriv (fun _ _ ↦ mem_univ _) (by simp [hY0])

/-- Global invertibility of the Dyson series on `[0, T]` via the adjoint equation
`Z'(t) = -Z(t) * A(t)`, `Z(0) = 1`. -/
theorem isUnit_dysonSeries {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsUnit (dysonSeries A t) := by
  let Aop : ℝ → Rᵐᵒᵖ := fun s ↦ MulOpposite.op (-A s)
  have hAop : ContinuousOn Aop (Icc 0 T) :=
    MulOpposite.continuous_op.continuousOn.comp hA.neg (fun _ _ ↦ mem_univ _)
  let unopCLM : Rᵐᵒᵖ →L[ℝ] R :=
    { toFun := MulOpposite.unop
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := MulOpposite.continuous_unop }
  let Z : ℝ → R := fun s ↦ unopCLM (dysonSeries Aop s)
  have hZ_cont : ContinuousOn Z (Icc 0 T) :=
    unopCLM.continuous.continuousOn.comp (continuousOn_dysonSeries hT hAop)
      (fun _ _ ↦ mem_univ _)
  have hZ_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt Z (-(Z s * A s)) (Ici s) s := by
    intro s hs
    have hd :=
      (hasDerivWithinAt_dysonSeries hT hAop (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hs.2, fun _ hx ↦
          ⟨hs.1.trans (mem_Ici.mp hx.2), hx.1.le⟩⟩)
    refine (unopCLM.hasFDerivAt.comp_hasDerivWithinAt s hd).congr_deriv ?_
    change MulOpposite.unop (Aop s * dysonSeries Aop s) = -(Z s * A s)
    simp [Aop, Z, unopCLM]
    rfl
  have hY_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (dysonSeries A) (A s * dysonSeries A s) (Ici s) s := fun s hs ↦
    (hasDerivWithinAt_dysonSeries hT hA (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hs.2, fun _ hx ↦
        ⟨hs.1.trans (mem_Ici.mp hx.2), hx.1.le⟩⟩)
  have hZ0 : Z 0 = 1 := by simp [Z]; rfl
  have hZY : EqOn (fun s ↦ Z s * dysonSeries A s) (fun _ ↦ 1) (Icc 0 T) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ _ ↦ (0 : R)) (s := fun _ ↦ univ)
      (K := 0) (fun _ _ ↦ (LipschitzWith.const 0).lipschitzOnWith)
      (hZ_cont.mul (continuousOn_dysonSeries hT hA))
      (fun s hs ↦ by convert (hZ_deriv s hs).mul (hY_deriv s hs) using 1; noncomm_ring)
      (fun _ _ ↦ mem_univ _) continuousOn_const (fun _ _ ↦ hasDerivWithinAt_const _ _ _)
      (fun _ _ ↦ mem_univ _) (by simp [hZ0])
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let Mnn : ℝ≥0 := ⟨2 * max M 0, by positivity⟩
  have hYZ : EqOn (fun s ↦ dysonSeries A s * Z s) (fun _ ↦ 1) (Icc 0 T) := by
    have hv : ∀ s ∈ Ico 0 T, LipschitzOnWith Mnn (fun x : R ↦ A s * x - x * A s) univ := by
      intro s hs
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm,
        show (A s * x - x * A s) - (A s * y - y * A s) = A s * (x - y) - (x - y) * A s by
          noncomm_ring]
      have hAs : ‖A s‖ ≤ max M 0 := (hM s (Ico_subset_Icc_self hs)).trans (le_max_left _ _)
      calc
        ‖A s * (x - y) - (x - y) * A s‖ ≤ ‖A s‖ * ‖x - y‖ + ‖x - y‖ * ‖A s‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ max M 0 * ‖x - y‖ + ‖x - y‖ * max M 0 := by gcongr
        _ = (Mnn : ℝ) * ‖x - y‖ := by
          change _ = (2 * max M 0) * ‖x - y‖; ring
    refine ODE_solution_unique_of_mem_Icc_right hv
      ((continuousOn_dysonSeries hT hA).mul hZ_cont)
      (fun s hs ↦ by convert (hY_deriv s hs).mul (hZ_deriv s hs) using 1; noncomm_ring)
      (fun _ _ ↦ mem_univ _) continuousOn_const
      (fun s _ ↦ by simpa using hasDerivWithinAt_const s (Ici s) (1 : R))
      (fun _ _ ↦ mem_univ _) (by simp [hZ0])
  exact ⟨⟨dysonSeries A t, Z t, hYZ ht, hZY ht⟩, rfl⟩

end DysonSeries

end LieGroup

end
