module

public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
public import TauCeti.Analysis.Normed.Algebra.Exponential
public import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic
public import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
public import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
public import TauCeti.Geometry.Lie.Exponential.Derivative.Formula
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Integral

/-!
# Bounded Adjoint and `dexp` Operators on Lie Groups

This module develops Banach-algebra identities and Taylor expansions for `oneSubExpNegDivSelf`
and `Ring.inverse` in `NormedSpace`, together with the bounded adjoint operators `adCLM`, `AdCLM`
and the left- and right-trivialized exponential differentials `leftDexp`, `rightDexp` and their
inverses `leftDexpInv`, `rightDexpInv` on finite-dimensional smooth real Lie groups `G` under
standard Lean axioms.

## Main declarations

* `NormedSpace.exp_mul_oneSubExpNegDivSelf`, `NormedSpace.contDiff_oneSubExpNegDivSelf`,
  `NormedSpace.isBigO_oneSubExpNegDivSelf_sub_quadratic`,
  `NormedSpace.isBigO_ringInverse_oneSubExpNegDivSelf_sub_quadratic`: Banach-algebra intertwining,
  smoothness, and asymptotic Taylor expansions for `oneSubExpNegDivSelf` and its `Ring.inverse`.
* `LeftInvariantDerivation.adCLM`, `LeftInvariantDerivation.AdCLM`: the bounded adjoint
  operators `ad X = ⁅X, ·⁆` and `Ad g` on `LeftInvariantDerivation I G`.
* `LeftInvariantDerivation.leftDexp`, `LeftInvariantDerivation.rightDexp`: the left- and
  right-trivialized exponential differentials `(1 - exp (-ad X)) / ad X` and
  `(exp (ad X) - 1) / ad X`.
* `LeftInvariantDerivation.leftDexpInv`, `LeftInvariantDerivation.rightDexpInv`: their
  multiplicative inverses `Ring.inverse (leftDexp X)` and `Ring.inverse (rightDexp X)`.
* `LeftInvariantDerivation.AdCLM_lieExp_mul_leftDexp`,
  `LeftInvariantDerivation.rightDexpInv_mul_AdCLM_lieExp`: exact conjugation intertwining
  identities between left and right trivializations.

## References

* Minghang Du, François Gay-Balmaz, Tianzhi Li, Donghua Shi, *Stochastic Geometrically Exact
  Beams: Continuous-Time Geometric Principles and Variational Discretizations*, arXiv:2610.14717
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Bundle Filter Manifold Topology
open scoped ContDiff Manifold

/-! ### 1. Banach-algebra identities and Taylor expansions for `oneSubExpNegDivSelf` -/

namespace NormedSpace

section BanachOneSubExp

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- In a complete normed real algebra, `exp a * ((1 - exp (-a)) / a) = (exp a - 1) / a`. -/
theorem exp_mul_oneSubExpNegDivSelf (a : A) :
    exp a * oneSubExpNegDivSelf ℝ a = oneSubExpNegDivSelf ℝ (-a) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ exp (t • (-a))) MeasureTheory.volume 0 1 :=
    (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (by fun_prop) 0 1)
  rw [oneSubExpNegDivSelf_eq_integral_exp, oneSubExpNegDivSelf_eq_integral_exp, neg_neg]
  rw [← ContinuousLinearMap.mul_apply' ℝ,
    ← (ContinuousLinearMap.mul ℝ A (exp a)).intervalIntegral_comp_comm hint]
  have hcongr :
      (∫ t in (0 : ℝ)..1, ContinuousLinearMap.mul ℝ A (exp a) (exp (t • (-a)))) =
        ∫ t in (0 : ℝ)..1, exp ((1 - t) • a) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [ContinuousLinearMap.mul_apply']
    have hcomm : Commute a (t • (-a)) := ((Commute.refl a).neg_right).smul_right t
    rw [← exp_add_of_commute hcomm]
    congr 1
    module
  rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u ↦ exp (u • a)) 1]
  simp

omit [CompleteSpace A] in
/-- In a normed real algebra, `exp a` commutes with `oneSubExpNegDivSelf ℝ a`. -/
theorem commute_exp_oneSubExpNegDivSelf (a : A) :
    Commute (exp a) (oneSubExpNegDivSelf ℝ a) := by
  have hexp : Commute (exp a) a := by
    rw [exp_eq_tsum ℝ]
    exact Commute.tsum_left a fun n ↦ ((Commute.refl a).pow_left n).smul_left _
  rw [oneSubExpNegDivSelf_eq_tsum]
  refine Commute.tsum_right (exp a) fun n ↦ ?_
  exact ((hexp.neg_right).pow_right n).smul_right _

/-- In a complete normed real algebra, `((1 - exp (-a)) / a) * exp a = (exp a - 1) / a`. -/
theorem oneSubExpNegDivSelf_mul_exp (a : A) :
    oneSubExpNegDivSelf ℝ a * exp a = oneSubExpNegDivSelf ℝ (-a) := by
  rw [← (commute_exp_oneSubExpNegDivSelf a).eq, exp_mul_oneSubExpNegDivSelf]

/-- In a complete normed real algebra, `exp (-a) * oneSubExpNegDivSelf ℝ (-a)` equals
`oneSubExpNegDivSelf ℝ a`. -/
theorem exp_neg_mul_oneSubExpNegDivSelf_neg (a : A) :
    exp (-a) * oneSubExpNegDivSelf ℝ (-a) = oneSubExpNegDivSelf ℝ a := by
  simpa only [neg_neg] using exp_mul_oneSubExpNegDivSelf (-a)

/-- `oneSubExpNegDivSelf ℝ : A → A` is `C^∞` on any complete normed real algebra. -/
theorem contDiff_oneSubExpNegDivSelf : ContDiff ℝ ∞ (oneSubExpNegDivSelf ℝ : A → A) := by
  let c : ℕ → ℝ := fun n ↦ ((n + 1).factorial⁻¹ : ℝ)
  have hrad : (FormalMultilinearSeries.ofScalars A c).radius = ⊤ := by
    refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto A c
      (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
    have heq : (fun n : ℕ ↦ ‖c (n + 1)‖ / ‖c n‖) = fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹ := by
      ext n
      simp only [c, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
      rw [Nat.factorial_succ (n + 1), Nat.cast_mul, mul_inv,
        div_eq_mul_inv, inv_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    rw [heq]
    exact (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 2)
  have hps : HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum c : A → A)
      (FormalMultilinearSeries.ofScalars A c) 0 ⊤ := by
    rw [← hrad]
    exact (FormalMultilinearSeries.ofScalars A c).hasFPowerSeriesOnBall (by simp [hrad])
  have hcd_sum : ContDiff ℝ ∞ (FormalMultilinearSeries.ofScalarsSum c : A → A) := by
    rw [← contDiffOn_univ]
    have hball : Metric.eball (0 : A) ⊤ = Set.univ := by simp
    simpa [hball] using hps.analyticOnNhd.contDiffOn (n := ∞)
  have heq : (oneSubExpNegDivSelf ℝ : A → A) =
      (FormalMultilinearSeries.ofScalarsSum c : A → A) ∘ fun a ↦ -a := by
    ext a
    rw [Function.comp_apply, oneSubExpNegDivSelf_eq_tsum]
    exact (FormalMultilinearSeries.ofScalars_sum_eq c (-a)).symm
  rw [heq]
  exact hcd_sum.comp contDiff_neg

private lemma hasFPowerSeriesAt_oneSubExpNegDivSelf :
    HasFPowerSeriesAt (oneSubExpNegDivSelf ℝ : A → A)
      (FormalMultilinearSeries.ofScalars A fun n ↦ ((-1 : ℝ) ^ n * ((n + 1).factorial⁻¹ : ℝ)))
      0 := by
  let c : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * ((n + 1).factorial⁻¹ : ℝ)
  have hrad : (FormalMultilinearSeries.ofScalars A c).radius = ⊤ := by
    refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto A c
      (Filter.Eventually.of_forall fun n ↦ ?_) ?_
    · dsimp only [c]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num))
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    · have heq : (fun n : ℕ ↦ ‖c (n + 1)‖ / ‖c n‖) = fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹ := by
        ext n
        dsimp only [c]
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, Nat.abs_cast, Nat.abs_cast,
          Nat.factorial_succ (n + 1), Nat.cast_mul, mul_inv,
          div_eq_mul_inv, inv_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      rw [heq]
      exact (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 2)
  have hps : HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum c : A → A)
      (FormalMultilinearSeries.ofScalars A c) 0 ⊤ := by
    rw [← hrad]
    exact (FormalMultilinearSeries.ofScalars A c).hasFPowerSeriesOnBall (by simp [hrad])
  have heq : (FormalMultilinearSeries.ofScalarsSum c : A → A) = oneSubExpNegDivSelf ℝ := by
    ext a
    rw [FormalMultilinearSeries.ofScalars_sum_eq, oneSubExpNegDivSelf_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    change ((-1 : ℝ) ^ n * ((n + 1).factorial⁻¹ : ℝ)) • a ^ n =
      ((n + 1).factorial⁻¹ : ℝ) • (-a) ^ n
    rw [← neg_one_smul ℝ a, smul_pow, smul_smul, mul_comm]
  rw [← heq]
  exact hps.hasFPowerSeriesAt

/-- First-order Taylor estimate: `oneSubExpNegDivSelf ℝ a - 1 = O(‖a‖)` at `0`. -/
theorem isBigO_oneSubExpNegDivSelf_sub_one :
    (fun a : A ↦ oneSubExpNegDivSelf ℝ a - 1) =O[𝓝 (0 : A)] fun a ↦ ‖a‖ := by
  have h := (hasFPowerSeriesAt_oneSubExpNegDivSelf (A := A)).isBigO_sub_partialSum_pow 1
  simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
    FormalMultilinearSeries.ofScalars_apply_eq] using h

/-- Second-order Taylor estimate:
`oneSubExpNegDivSelf ℝ a - (1 - (2⁻¹ : ℝ) • a) = O(‖a‖ ^ 2)` at `0`. -/
theorem isBigO_oneSubExpNegDivSelf_sub_linear :
    (fun a : A ↦ oneSubExpNegDivSelf ℝ a - (1 - (2⁻¹ : ℝ) • a)) =O[𝓝 (0 : A)]
      fun a ↦ ‖a‖ ^ 2 := by
  have h := (hasFPowerSeriesAt_oneSubExpNegDivSelf (A := A)).isBigO_sub_partialSum_pow 2
  refine h.congr' (Filter.Eventually.of_forall fun a ↦ ?_) EventuallyEq.rfl
  simp only [zero_add, FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, FormalMultilinearSeries.ofScalars_apply_eq]
  norm_num [Nat.factorial]
  module

/-- Third-order Taylor estimate:
`oneSubExpNegDivSelf ℝ a - (1 - (2⁻¹ : ℝ) • a + (6⁻¹ : ℝ) • a ^ 2) = O(‖a‖ ^ 3)` at `0`. -/
theorem isBigO_oneSubExpNegDivSelf_sub_quadratic :
    (fun a : A ↦
      oneSubExpNegDivSelf ℝ a - (1 - (2⁻¹ : ℝ) • a + (6⁻¹ : ℝ) • a ^ 2)) =O[𝓝 (0 : A)]
      fun a ↦ ‖a‖ ^ 3 := by
  have h := (hasFPowerSeriesAt_oneSubExpNegDivSelf (A := A)).isBigO_sub_partialSum_pow 3
  refine h.congr' (Filter.Eventually.of_forall fun a ↦ ?_) EventuallyEq.rfl
  simp only [zero_add, FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, FormalMultilinearSeries.ofScalars_apply_eq]
  norm_num [Nat.factorial]
  module

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
private lemma tendsto_neg_zero : Tendsto (fun a : A ↦ -a) (𝓝 (0 : A)) (𝓝 (0 : A)) := by
  simpa using (continuous_neg.continuousAt (x := (0 : A))).tendsto

/-- First-order Taylor estimate for `oneSubExpNegDivSelf ℝ (-a)` at `0`. -/
theorem isBigO_oneSubExpNegDivSelf_neg_sub_one :
    (fun a : A ↦ oneSubExpNegDivSelf ℝ (-a) - 1) =O[𝓝 (0 : A)] fun a ↦ ‖a‖ := by
  simpa [Function.comp_def, norm_neg] using
    (isBigO_oneSubExpNegDivSelf_sub_one (A := A)).comp_tendsto tendsto_neg_zero

/-- Second-order Taylor estimate for `oneSubExpNegDivSelf ℝ (-a)` at `0`. -/
theorem isBigO_oneSubExpNegDivSelf_neg_sub_linear :
    (fun a : A ↦ oneSubExpNegDivSelf ℝ (-a) - (1 + (2⁻¹ : ℝ) • a)) =O[𝓝 (0 : A)]
      fun a ↦ ‖a‖ ^ 2 := by
  simpa [Function.comp_def, norm_neg, sub_eq_add_neg, smul_neg] using
    (isBigO_oneSubExpNegDivSelf_sub_linear (A := A)).comp_tendsto tendsto_neg_zero

/-- Third-order Taylor estimate for `oneSubExpNegDivSelf ℝ (-a)` at `0`. -/
theorem isBigO_oneSubExpNegDivSelf_neg_sub_quadratic :
    (fun a : A ↦
      oneSubExpNegDivSelf ℝ (-a) - (1 + (2⁻¹ : ℝ) • a + (6⁻¹ : ℝ) • a ^ 2)) =O[𝓝 (0 : A)]
      fun a ↦ ‖a‖ ^ 3 := by
  simpa [Function.comp_def, norm_neg, sub_eq_add_neg, smul_neg] using
    (isBigO_oneSubExpNegDivSelf_sub_quadratic (A := A)).comp_tendsto tendsto_neg_zero

omit [NormedAlgebra ℝ A] in
/-- Norm bound for `Ring.inverse (1 + w)` when `‖w‖ < 1`. -/
theorem norm_ringInverse_one_add_le {w : A} (hw : ‖w‖ < 1) :
    ‖Ring.inverse (1 + w)‖ ≤ (1 - ‖w‖)⁻¹ * ‖(1 : A)‖ := by
  have hu : IsUnit (1 + w) := by
    rw [← sub_neg_eq_add]
    exact (Units.oneSub (-w) (by rwa [norm_neg])).isUnit
  have hid : (1 + w) * Ring.inverse (1 + w) = 1 := Ring.mul_inverse_cancel _ hu
  have heq : Ring.inverse (1 + w) = 1 - w * Ring.inverse (1 + w) := by
    rw [one_add_mul] at hid
    exact eq_sub_of_add_eq hid
  have hle : ‖Ring.inverse (1 + w)‖ ≤ ‖(1 : A)‖ + ‖w‖ * ‖Ring.inverse (1 + w)‖ := by
    calc ‖Ring.inverse (1 + w)‖ = ‖1 - w * Ring.inverse (1 + w)‖ := congrArg norm heq
      _ ≤ ‖(1 : A)‖ + ‖w * Ring.inverse (1 + w)‖ := norm_sub_le _ _
      _ ≤ ‖(1 : A)‖ + ‖w‖ * ‖Ring.inverse (1 + w)‖ := by gcongr; exact norm_mul_le _ _
  have hpos : 0 < 1 - ‖w‖ := sub_pos.mpr hw
  rw [le_inv_mul_iff₀ hpos]
  linarith

private lemma isBigO_ringInverse_oneSubExpNegDivSelf_bound :
    ∀ᶠ a : A in 𝓝 0, ‖Ring.inverse (oneSubExpNegDivSelf ℝ a)‖ ≤ 2 * ‖(1 : A)‖ := by
  have hcont : ContinuousAt (fun a : A ↦ oneSubExpNegDivSelf ℝ a - 1) 0 :=
    (contDiff_oneSubExpNegDivSelf.continuous.sub continuous_const).continuousAt
  have hlt : ∀ᶠ a : A in 𝓝 (0 : A), ‖oneSubExpNegDivSelf ℝ a - 1‖ < 1 / 2 :=
    hcont.norm.tendsto.eventually (gt_mem_nhds (by simp))
  filter_upwards [hlt] with a ha
  have heq : oneSubExpNegDivSelf ℝ a = 1 + (oneSubExpNegDivSelf ℝ a - 1) := by abel
  rw [heq]
  refine (norm_ringInverse_one_add_le (ha.trans (by norm_num))).trans ?_
  gcongr
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

private lemma isBigO_ringInverse_oneSubExpNegDivSelf_isBigO_one :
    (fun a : A ↦ Ring.inverse (oneSubExpNegDivSelf ℝ a)) =O[𝓝 (0 : A)] fun _ ↦ (1 : ℝ) := by
  refine isBigO_iff.2 ⟨2 * ‖(1 : A)‖, ?_⟩
  filter_upwards [isBigO_ringInverse_oneSubExpNegDivSelf_bound (A := A)] with a ha
  simpa using ha

/-- First-order Taylor estimate for `Ring.inverse (oneSubExpNegDivSelf ℝ a)` at `0`. -/
theorem isBigO_ringInverse_oneSubExpNegDivSelf_sub_one :
    (fun a : A ↦ Ring.inverse (oneSubExpNegDivSelf ℝ a) - 1) =O[𝓝 (0 : A)] fun a ↦ ‖a‖ := by
  have hlt : ∀ᶠ a : A in 𝓝 (0 : A), ‖a‖ < Real.log 2 :=
    (continuousAt_id (x := (0 : A))).norm.tendsto.eventually
      (gt_mem_nhds (by simpa using Real.log_pos one_lt_two))
  have hmul : (fun a : A ↦
      Ring.inverse (oneSubExpNegDivSelf ℝ a) * (1 - oneSubExpNegDivSelf ℝ a)) =O[𝓝 (0 : A)]
      fun a ↦ ‖a‖ := by
    have h1 := isBigO_ringInverse_oneSubExpNegDivSelf_isBigO_one (A := A)
    have h2 : (fun a : A ↦ 1 - oneSubExpNegDivSelf ℝ a) =O[𝓝 (0 : A)] fun a ↦ ‖a‖ := by
      simpa using (isBigO_oneSubExpNegDivSelf_sub_one (A := A)).neg_left
    simpa using h1.mul h2
  refine hmul.congr' ?_ EventuallyEq.rfl
  filter_upwards [hlt] with a ha
  have hu : IsUnit (oneSubExpNegDivSelf ℝ a) := isUnit_oneSubExpNegDivSelf ha
  rw [mul_sub, mul_one, Ring.inverse_mul_cancel _ hu]

/-- Second-order Taylor estimate:
`Ring.inverse (oneSubExpNegDivSelf ℝ a) - (1 + (2⁻¹ : ℝ) • a) = O(‖a‖ ^ 2)` at `0`. -/
theorem isBigO_ringInverse_oneSubExpNegDivSelf_sub_linear :
    (fun a : A ↦ Ring.inverse (oneSubExpNegDivSelf ℝ a) - (1 + (2⁻¹ : ℝ) • a)) =O[𝓝 (0 : A)]
      fun a ↦ ‖a‖ ^ 2 := by
  have hlt : ∀ᶠ a : A in 𝓝 (0 : A), ‖a‖ < Real.log 2 :=
    (continuousAt_id (x := (0 : A))).norm.tendsto.eventually
      (gt_mem_nhds (by simpa using Real.log_pos one_lt_two))
  have h1 := isBigO_ringInverse_oneSubExpNegDivSelf_isBigO_one (A := A)
  have hprod : (fun a : A ↦
      1 - oneSubExpNegDivSelf ℝ a * (1 + (2⁻¹ : ℝ) • a)) =O[𝓝 (0 : A)] fun a ↦ ‖a‖ ^ 2 := by
    have hlin := isBigO_oneSubExpNegDivSelf_sub_linear (A := A)
    have hbound : (fun a : A ↦ 1 + (2⁻¹ : ℝ) • a) =O[𝓝 (0 : A)] fun _ ↦ (1 : ℝ) := by
      refine isBigO_iff.2 ⟨‖(1 : A)‖ + 1, ?_⟩
      have hev : ∀ᶠ a : A in 𝓝 (0 : A), ‖(2⁻¹ : ℝ) • a‖ < 1 :=
        ((continuousAt_id (x := (0 : A))).const_smul (2⁻¹ : ℝ)).norm.tendsto.eventually
          (gt_mem_nhds (by simp))
      filter_upwards [hev] with a ha
      rw [Real.norm_eq_abs, abs_one, mul_one]
      exact (norm_add_le (1 : A) ((2⁻¹ : ℝ) • a)).trans (by linarith [ha])
    have hterm1 : (fun a : A ↦
        (oneSubExpNegDivSelf ℝ a - (1 - (2⁻¹ : ℝ) • a)) * (1 + (2⁻¹ : ℝ) • a)) =O[𝓝 (0 : A)]
        fun a ↦ ‖a‖ ^ 2 := by
      simpa using hlin.mul hbound
    have hterm2 : (fun a : A ↦ (4⁻¹ : ℝ) • a ^ 2) =O[𝓝 (0 : A)] fun a ↦ ‖a‖ ^ 2 := by
      refine isBigO_iff.2 ⟨4⁻¹, Filter.Eventually.of_forall fun a ↦ ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (sq_nonneg _),
        pow_two, sq]
      exact mul_le_mul_of_nonneg_left (norm_mul_le a a) (by norm_num)
    have hsum := (hterm1.sub hterm2).neg_left
    refine hsum.congr' (Filter.Eventually.of_forall fun a ↦ ?_) EventuallyEq.rfl
    have hid : ((1 : A) - (2⁻¹ : ℝ) • a) * (1 + (2⁻¹ : ℝ) • a) + (4⁻¹ : ℝ) • a ^ 2 = 1 := by
      simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← pow_two]
      module
    have hsub : (oneSubExpNegDivSelf ℝ a - (1 - (2⁻¹ : ℝ) • a)) * (1 + (2⁻¹ : ℝ) • a) =
        oneSubExpNegDivSelf ℝ a * (1 + (2⁻¹ : ℝ) • a) -
          (1 - (2⁻¹ : ℝ) • a) * (1 + (2⁻¹ : ℝ) • a) := sub_mul _ _ _
    dsimp only
    rw [hsub]
    calc -((oneSubExpNegDivSelf ℝ a * (1 + (2⁻¹ : ℝ) • a) -
            (1 - (2⁻¹ : ℝ) • a) * (1 + (2⁻¹ : ℝ) • a)) - (4⁻¹ : ℝ) • a ^ 2)
        = (((1 : A) - (2⁻¹ : ℝ) • a) * (1 + (2⁻¹ : ℝ) • a) + (4⁻¹ : ℝ) • a ^ 2) -
            oneSubExpNegDivSelf ℝ a * (1 + (2⁻¹ : ℝ) • a) := by abel
      _ = 1 - oneSubExpNegDivSelf ℝ a * (1 + (2⁻¹ : ℝ) • a) := by rw [hid]
  have hfinal := h1.mul hprod
  refine hfinal.congr' ?_ (by simp)
  filter_upwards [hlt] with a ha
  have hu : IsUnit (oneSubExpNegDivSelf ℝ a) := isUnit_oneSubExpNegDivSelf ha
  rw [mul_sub, mul_one, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

/-- Third-order Taylor estimate:
`Ring.inverse (oneSubExpNegDivSelf ℝ a) - (1 + (2⁻¹ : ℝ) • a + (12⁻¹ : ℝ) • a ^ 2) = O(‖a‖ ^ 3)`
at `0`. -/
theorem isBigO_ringInverse_oneSubExpNegDivSelf_sub_quadratic :
    (fun a : A ↦
      Ring.inverse (oneSubExpNegDivSelf ℝ a) -
        (1 + (2⁻¹ : ℝ) • a + (12⁻¹ : ℝ) • a ^ 2)) =O[𝓝 (0 : A)]
      fun a ↦ ‖a‖ ^ 3 := by
  have hlt : ∀ᶠ a : A in 𝓝 (0 : A), ‖a‖ < Real.log 2 :=
    (continuousAt_id (x := (0 : A))).norm.tendsto.eventually
      (gt_mem_nhds (by simpa using Real.log_pos one_lt_two))
  have h1 := isBigO_ringInverse_oneSubExpNegDivSelf_isBigO_one (A := A)
  have hprod : (fun a : A ↦
      1 - oneSubExpNegDivSelf ℝ a * (1 + (2⁻¹ : ℝ) • a + (12⁻¹ : ℝ) • a ^ 2)) =O[𝓝 (0 : A)]
      fun a ↦ ‖a‖ ^ 3 := by
    have hquad := isBigO_oneSubExpNegDivSelf_sub_quadratic (A := A)
    have hbound : (fun a : A ↦ 1 + (2⁻¹ : ℝ) • a + (12⁻¹ : ℝ) • a ^ 2) =O[𝓝 (0 : A)]
        fun _ ↦ (1 : ℝ) := by
      refine isBigO_iff.2 ⟨‖(1 : A)‖ + 2, ?_⟩
      have hev1 : ∀ᶠ a : A in 𝓝 (0 : A), ‖(2⁻¹ : ℝ) • a‖ < 1 :=
        ((continuousAt_id (x := (0 : A))).const_smul (2⁻¹ : ℝ)).norm.tendsto.eventually
          (gt_mem_nhds (by simp))
      have hev2 : ∀ᶠ a : A in 𝓝 (0 : A), ‖(12⁻¹ : ℝ) • a ^ 2‖ < 1 :=
        (((continuousAt_id (x := (0 : A))).pow 2).const_smul (12⁻¹ : ℝ)).norm.tendsto.eventually
          (gt_mem_nhds (by simp))
      filter_upwards [hev1, hev2] with a ha1 ha2
      rw [Real.norm_eq_abs, abs_one, mul_one]
      calc ‖(1 : A) + (2⁻¹ : ℝ) • a + (12⁻¹ : ℝ) • a ^ 2‖
          ≤ ‖(1 : A) + (2⁻¹ : ℝ) • a‖ + ‖(12⁻¹ : ℝ) • a ^ 2‖ := norm_add_le _ _
        _ ≤ ‖(1 : A)‖ + ‖(2⁻¹ : ℝ) • a‖ + ‖(12⁻¹ : ℝ) • a ^ 2‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖(1 : A)‖ + 2 := by linarith
    have hterm1 : (fun a : A ↦
        (oneSubExpNegDivSelf ℝ a - (1 - (2⁻¹ : ℝ) • a + (6⁻¹ : ℝ) • a ^ 2)) *
          (1 + (2⁻¹ : ℝ) • a + (12⁻¹ : ℝ) • a ^ 2)) =O[𝓝 (0 : A)]
        fun a ↦ ‖a‖ ^ 3 := by
      simpa using hquad.mul hbound
    have hpow3 : (fun a : A ↦ a ^ 3) =O[𝓝 (0 : A)] fun a ↦ ‖a‖ ^ 3 :=
      isBigO_iff.2 ⟨1, Filter.Eventually.of_forall fun a ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg a) 3), one_mul]
        exact norm_pow_le' a (by positivity)⟩
    have hpow4 : (fun a : A ↦ a ^ 4) =O[𝓝 (0 : A)] fun a ↦ ‖a‖ ^ 3 := by
      refine isBigO_iff.2 ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : A) zero_lt_one] with a ha
      rw [Metric.mem_ball, dist_zero_right] at ha
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg a) 3), one_mul]
      calc ‖a ^ 4‖ ≤ ‖a‖ ^ 4 := norm_pow_le' a (by positivity)
        _ = ‖a‖ ^ 3 * ‖a‖ := by ring
        _ ≤ ‖a‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left ha.le (pow_nonneg (norm_nonneg a) 3)
        _ = ‖a‖ ^ 3 := mul_one _
    have hrem : (fun a : A ↦ (24⁻¹ : ℝ) • a ^ 3 + (72⁻¹ : ℝ) • a ^ 4) =O[𝓝 (0 : A)]
        fun a ↦ ‖a‖ ^ 3 :=
      (hpow3.const_smul_left (24⁻¹ : ℝ)).add (hpow4.const_smul_left (72⁻¹ : ℝ))
    have hsum := (hterm1.add hrem).neg_left
    refine hsum.congr' (Filter.Eventually.of_forall fun a ↦ ?_) EventuallyEq.rfl
    have ha3 : a * a ^ 2 = a ^ 3 := (pow_succ' a 2).symm
    have ha21 : a ^ 2 * a = a ^ 3 := (pow_succ a 2).symm
    have ha4 : a ^ 2 * a ^ 2 = a ^ 4 := (pow_add a 2 2).symm
    have hid : ((1 : A) - (2⁻¹ : ℝ) • a + (6⁻¹ : ℝ) • a ^ 2) *
        (1 + (2⁻¹ : ℝ) • a + (12⁻¹ : ℝ) • a ^ 2) -
        ((24⁻¹ : ℝ) • a ^ 3 + (72⁻¹ : ℝ) • a ^ 4) = 1 := by
      simp only [sub_mul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        ha3, ha21, ha4, ← pow_two]
      module
    have hsub : (oneSubExpNegDivSelf ℝ a - (1 - (2⁻¹ : ℝ) • a + (6⁻¹ : ℝ) • a ^ 2)) *
        (1 + (2⁻¹ : ℝ) • a + (12⁻¹ : ℝ) • a ^ 2) =
        oneSubExpNegDivSelf ℝ a * (1 + (2⁻¹ : ℝ) • a + (12⁻¹ : ℝ) • a ^ 2) -
          (1 - (2⁻¹ : ℝ) • a + (6⁻¹ : ℝ) • a ^ 2) *
            (1 + (2⁻¹ : ℝ) • a + (12⁻¹ : ℝ) • a ^ 2) := sub_mul _ _ _
    dsimp only
    rw [hsub]
    calc -((oneSubExpNegDivSelf ℝ a * (1 + (2⁻¹ : ℝ) • a + (12⁻¹ : ℝ) • a ^ 2) -
            (1 - (2⁻¹ : ℝ) • a + (6⁻¹ : ℝ) • a ^ 2) *
              (1 + (2⁻¹ : ℝ) • a + (12⁻¹ : ℝ) • a ^ 2)) +
            ((24⁻¹ : ℝ) • a ^ 3 + (72⁻¹ : ℝ) • a ^ 4))
        = (((1 : A) - (2⁻¹ : ℝ) • a + (6⁻¹ : ℝ) • a ^ 2) *
            (1 + (2⁻¹ : ℝ) • a + (12⁻¹ : ℝ) • a ^ 2) -
            ((24⁻¹ : ℝ) • a ^ 3 + (72⁻¹ : ℝ) • a ^ 4)) -
            oneSubExpNegDivSelf ℝ a * (1 + (2⁻¹ : ℝ) • a + (12⁻¹ : ℝ) • a ^ 2) := by abel
      _ = 1 - oneSubExpNegDivSelf ℝ a *
            (1 + (2⁻¹ : ℝ) • a + (12⁻¹ : ℝ) • a ^ 2) := by rw [hid]
  have hfinal := h1.mul hprod
  refine hfinal.congr' ?_ (by simp)
  filter_upwards [hlt] with a ha
  have hu : IsUnit (oneSubExpNegDivSelf ℝ a) := isUnit_oneSubExpNegDivSelf ha
  rw [mul_sub, mul_one, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

/-- First-order Taylor estimate for `Ring.inverse (oneSubExpNegDivSelf ℝ (-a))` at `0`. -/
theorem isBigO_ringInverse_oneSubExpNegDivSelf_neg_sub_one :
    (fun a : A ↦ Ring.inverse (oneSubExpNegDivSelf ℝ (-a)) - 1) =O[𝓝 (0 : A)] fun a ↦ ‖a‖ := by
  simpa [Function.comp_def, norm_neg] using
    (isBigO_ringInverse_oneSubExpNegDivSelf_sub_one (A := A)).comp_tendsto tendsto_neg_zero

/-- Second-order Taylor estimate for `Ring.inverse (oneSubExpNegDivSelf ℝ (-a))` at `0`. -/
theorem isBigO_ringInverse_oneSubExpNegDivSelf_neg_sub_linear :
    (fun a : A ↦ Ring.inverse (oneSubExpNegDivSelf ℝ (-a)) - (1 - (2⁻¹ : ℝ) • a)) =O[𝓝 (0 : A)]
      fun a ↦ ‖a‖ ^ 2 := by
  simpa [Function.comp_def, norm_neg, sub_eq_add_neg, smul_neg] using
    (isBigO_ringInverse_oneSubExpNegDivSelf_sub_linear (A := A)).comp_tendsto tendsto_neg_zero

/-- Third-order Taylor estimate for `Ring.inverse (oneSubExpNegDivSelf ℝ (-a))` at `0`. -/
theorem isBigO_ringInverse_oneSubExpNegDivSelf_neg_sub_quadratic :
    (fun a : A ↦
      Ring.inverse (oneSubExpNegDivSelf ℝ (-a)) -
        (1 - (2⁻¹ : ℝ) • a + (12⁻¹ : ℝ) • a ^ 2)) =O[𝓝 (0 : A)]
      fun a ↦ ‖a‖ ^ 3 := by
  simpa [Function.comp_def, norm_neg, sub_eq_add_neg, smul_neg] using
    (isBigO_ringInverse_oneSubExpNegDivSelf_sub_quadratic (A := A)).comp_tendsto tendsto_neg_zero

/-- First-order Taylor estimate for `NormedSpace.exp` at `0`: `exp a - 1 = O(‖a‖)`. -/
theorem isBigO_exp_sub_one :
    (fun a : A ↦ exp a - 1) =O[𝓝 (0 : A)] fun a ↦ ‖a‖ := by
  have h := (exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := A)).isBigO_sub_partialSum_pow 1
  simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq] using h

/-- Second-order Taylor estimate for `NormedSpace.exp` at `0`: `exp a - (1 + a) = O(‖a‖ ^ 2)`. -/
theorem isBigO_exp_sub_linear :
    (fun a : A ↦ exp a - (1 + a)) =O[𝓝 (0 : A)] fun a ↦ ‖a‖ ^ 2 := by
  have h := (exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := A)).isBigO_sub_partialSum_pow 2
  simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq,
    Nat.factorial] using h

end BanachOneSubExp

end NormedSpace

/-! ### 2. Bounded adjoint, dexp, and inverse dexp operators on a Lie group -/

namespace LeftInvariantDerivation

open NormedSpace TauCeti TauCeti.Lie

section LieGroupOps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] TauCeti.normedAlgebraRatOfReal

local instance instFiniteDimensionalLeftInvDerivExpBasic :
    FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

local instance instCompleteSpaceLeftInvDerivExpBasic :
    CompleteSpace (LeftInvariantDerivation I G) :=
  FiniteDimensional.completeSpace ℝ _

variable (I G) in
/-- The bounded adjoint operator `ad : 𝔤 →L[ℝ] (𝔤 →L[ℝ] 𝔤)` on left-invariant derivations,
sending `X` to `Y ↦ ⁅X, Y⁆`. -/
@[expose]
def adCLM :
    LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G →L[ℝ]
      LeftInvariantDerivation I G :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ LinearMap.toContinuousLinearMap
        (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) X)
      map_add' := fun _ _ ↦ by ext Z; simp
      map_smul' := fun _ _ ↦ by ext Z; simp }

/-- Definitional equation for `adCLM`. -/
theorem adCLM_def (X : LeftInvariantDerivation I G) :
    adCLM I G X =
      LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) X) :=
  rfl

/-- `adCLM X` is `LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ 𝔤 X)`. -/
theorem adCLM_eq (X : LeftInvariantDerivation I G) :
    adCLM I G X =
      LinearMap.toContinuousLinearMap (LieAlgebra.ad ℝ (LeftInvariantDerivation I G) X) :=
  rfl

/-- Applying `adCLM X` to `Y` gives the Lie bracket `⁅X, Y⁆`. -/
@[simp, grind =]
theorem adCLM_apply (X Y : LeftInvariantDerivation I G) :
    adCLM I G X Y = ⁅X, Y⁆ :=
  rfl

/-- Every derivation lies in the kernel of its own adjoint operator: `adCLM X X = 0`. -/
theorem adCLM_self (X : LeftInvariantDerivation I G) :
    adCLM I G X X = 0 :=
  lie_self X

variable (I) in
/-- The bounded group adjoint operator `Ad g : 𝔤 →L[ℝ] 𝔤` on left-invariant derivations. -/
@[expose]
def AdCLM (g : G) :
    LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G :=
  TauCeti.Lie.continuousAdjointRepresentation (I := I) g

/-- Definition of `AdCLM` in terms of `TauCeti.Lie.continuousAdjointRepresentation`. -/
theorem AdCLM_def (g : G) :
    AdCLM I g = TauCeti.Lie.continuousAdjointRepresentation (I := I) g :=
  rfl

/-- Applying `AdCLM g` to `Y` gives `TauCeti.Lie.Ad g Y`. -/
@[simp, grind =]
theorem AdCLM_apply (g : G) (Y : LeftInvariantDerivation I G) :
    AdCLM I g Y = TauCeti.Lie.Ad (I := I) g Y :=
  TauCeti.Lie.continuousAdjointRepresentation_apply g Y

/-- The adjoint operator at the identity is the identity operator. -/
@[simp]
theorem AdCLM_one :
    AdCLM I (1 : G) = 1 := by
  ext Y
  simp

/-- The group adjoint operator is multiplicative: `AdCLM (g * h) = AdCLM g * AdCLM h`. -/
@[simp]
theorem AdCLM_mul (g h : G) :
    AdCLM I (g * h) = AdCLM I g * AdCLM I h := by
  ext Y
  simp [AdCLM_def, map_mul]

/-- Composition form of `AdCLM_mul`. -/
theorem AdCLM_comp (g h : G) :
    (AdCLM I g).comp (AdCLM I h) = AdCLM I (g * h) :=
  (AdCLM_mul g h).symm

/-- Every `AdCLM g` is a unit with inverse `AdCLM g⁻¹`. -/
theorem isUnit_AdCLM (g : G) : IsUnit (AdCLM I g) :=
  ⟨⟨AdCLM I g, AdCLM I g⁻¹, by rw [← AdCLM_mul, mul_inv_cancel, AdCLM_one],
    by rw [← AdCLM_mul, inv_mul_cancel, AdCLM_one]⟩, rfl⟩

/-- The `Ring.inverse` of `AdCLM g` is `AdCLM g⁻¹`. -/
@[simp]
theorem ringInverse_AdCLM (g : G) :
    Ring.inverse (AdCLM I g) = AdCLM I g⁻¹ := by
  have hu : IsUnit (AdCLM I g) := isUnit_AdCLM g
  have hid : AdCLM I g⁻¹ * AdCLM I g = 1 := by rw [← AdCLM_mul, inv_mul_cancel, AdCLM_one]
  calc Ring.inverse (AdCLM I g)
      = 1 * Ring.inverse (AdCLM I g) := (one_mul _).symm
    _ = (AdCLM I g⁻¹ * AdCLM I g) * Ring.inverse (AdCLM I g) := by rw [hid]
    _ = AdCLM I g⁻¹ * (AdCLM I g * Ring.inverse (AdCLM I g)) := mul_assoc _ _ _
    _ = AdCLM I g⁻¹ := by rw [Ring.mul_inverse_cancel _ hu, mul_one]

/-- The adjoint-exponential formula in terms of `AdCLM` and `adCLM`:
`AdCLM (lieExp X) = exp (adCLM X)`. -/
theorem AdCLM_lieExp (X : LeftInvariantDerivation I G) :
    AdCLM I (lieExp (I := I) X) = exp (adCLM I G X) := by
  have h := LeftInvariantDerivation.Ad_lieExp (I := I) X
  rw [adCLM_eq]
  ext Y
  rw [AdCLM_apply, ← h]
  rfl

/-- `AdCLM` is `C^∞` on `G`. -/
theorem contMDiff_AdCLM :
    ContMDiff I 𝓘(ℝ, LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G) ∞
      (AdCLM (I := I) (G := G)) :=
  TauCeti.Lie.contMDiff_continuousAdjointRepresentation

/-- `X ↦ AdCLM (lieExp X)` is `C^∞` on `𝔤`. -/
theorem contDiff_AdCLM_lieExp :
    ContDiff ℝ ∞ (fun X : LeftInvariantDerivation I G ↦ AdCLM I (lieExp (I := I) X)) := by
  have heq : (fun X : LeftInvariantDerivation I G ↦ AdCLM I (lieExp (I := I) X)) =
      fun X ↦ exp (adCLM I G X) := funext AdCLM_lieExp
  rw [heq]
  exact (NormedSpace.contDiff_exp (𝕂 := ℝ)).comp (adCLM I G).contDiff

/-- In a commutative Lie group, every `AdCLM g` is the identity operator. -/
theorem AdCLM_eq_one_of_isMulCommutative [IsMulCommutative G] (g : G) :
    AdCLM I g = 1 := by
  ext Y
  have htan : ∀ v : GroupLieAlgebra I G, TauCeti.Lie.tangentAd (I := I) g v = v := by
    intro v
    rw [TauCeti.Lie.tangentAd_apply, TauCeti.Lie.adjointContinuousLinearMap_apply g v]
    have hfun : (TauCeti.Lie.conjDiffeomorph (I := I) (n := 1) g : G → G) = id := by
      ext y
      rw [TauCeti.Lie.conjDiffeomorph_apply, id_eq,
        IsMulCommutative.is_comm.comm g y, mul_inv_cancel_right]
    rw [hfun, mfderiv_id]
    rfl
  rw [AdCLM_apply, TauCeti.Lie.Ad_apply, htan, LieEquiv.symm_apply_apply]
  rfl

/-- In a commutative Lie group, every `adCLM X` vanishes. -/
theorem adCLM_eq_zero_of_isMulCommutative [IsMulCommutative G]
    (X : LeftInvariantDerivation I G) :
    adCLM I G X = 0 := by
  have hexp1 : (fun t : ℝ ↦ exp (t • adCLM I G X)) =
      fun t : ℝ ↦ exp (t • (0 : LeftInvariantDerivation I G →L[ℝ]
        LeftInvariantDerivation I G)) := by
    funext t
    rw [← map_smul, ← AdCLM_lieExp, AdCLM_eq_one_of_isMulCommutative, smul_zero, exp_zero]
  have hd1 := hasDerivAt_exp_smul_const' (adCLM I G X) (0 : ℝ)
  have hd2 := hasDerivAt_exp_smul_const'
    (0 : LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G) (0 : ℝ)
  rw [hexp1] at hd1
  simpa only [zero_smul, exp_zero, mul_one, zero_mul] using hd1.unique hd2

/-- The left-trivialized differential of `lieExp` at `X`:
`leftDexp X = oneSubExpNegDivSelf ℝ (adCLM X) = (1 - exp (-ad X)) / ad X`. -/
@[expose]
def leftDexp (X : LeftInvariantDerivation I G) :
    LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G :=
  oneSubExpNegDivSelf ℝ (adCLM I G X)

/-- The right-trivialized differential of `lieExp` at `X`:
`rightDexp X = oneSubExpNegDivSelf ℝ (-adCLM X) = (exp (ad X) - 1) / ad X`. -/
@[expose]
def rightDexp (X : LeftInvariantDerivation I G) :
    LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G :=
  oneSubExpNegDivSelf ℝ (-adCLM I G X)

/-- Inverse of `leftDexp X` via `Ring.inverse`. -/
@[expose]
def leftDexpInv (X : LeftInvariantDerivation I G) :
    LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G :=
  Ring.inverse (leftDexp X)

/-- Inverse of `rightDexp X` via `Ring.inverse`. -/
@[expose]
def rightDexpInv (X : LeftInvariantDerivation I G) :
    LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G :=
  Ring.inverse (rightDexp X)

/-- Definitional equation for `leftDexp`. -/
theorem leftDexp_def (X : LeftInvariantDerivation I G) :
    leftDexp X = oneSubExpNegDivSelf ℝ (adCLM I G X) :=
  rfl

/-- Definitional equation for `rightDexp`. -/
theorem rightDexp_def (X : LeftInvariantDerivation I G) :
    rightDexp X = oneSubExpNegDivSelf ℝ (-adCLM I G X) :=
  rfl

/-- Definitional equation for `leftDexpInv`. -/
theorem leftDexpInv_def (X : LeftInvariantDerivation I G) :
    leftDexpInv X = Ring.inverse (leftDexp X) :=
  rfl

/-- Definitional equation for `rightDexpInv`. -/
theorem rightDexpInv_def (X : LeftInvariantDerivation I G) :
    rightDexpInv X = Ring.inverse (rightDexp X) :=
  rfl

/-- At `0`, `leftDexp 0 = 1`. -/
@[simp]
theorem leftDexp_zero : leftDexp (0 : LeftInvariantDerivation I G) = 1 := by
  simp [leftDexp_def]

/-- At `0`, `rightDexp 0 = 1`. -/
@[simp]
theorem rightDexp_zero : rightDexp (0 : LeftInvariantDerivation I G) = 1 := by
  simp [rightDexp_def]

/-- At `0`, `leftDexpInv 0 = 1`. -/
@[simp]
theorem leftDexpInv_zero : leftDexpInv (0 : LeftInvariantDerivation I G) = 1 := by
  simp [leftDexpInv_def]

/-- At `0`, `rightDexpInv 0 = 1`. -/
@[simp]
theorem rightDexpInv_zero : rightDexpInv (0 : LeftInvariantDerivation I G) = 1 := by
  simp [rightDexpInv_def]

/-- Negation swaps `leftDexp` and `rightDexp`: `leftDexp (-X) = rightDexp X`. -/
@[simp]
theorem leftDexp_neg (X : LeftInvariantDerivation I G) : leftDexp (-X) = rightDexp X := by
  simp [leftDexp_def, rightDexp_def]

/-- Negation swaps `rightDexp` and `leftDexp`: `rightDexp (-X) = leftDexp X`. -/
@[simp]
theorem rightDexp_neg (X : LeftInvariantDerivation I G) : rightDexp (-X) = leftDexp X := by
  simp [leftDexp_def, rightDexp_def]

/-- Negation swaps `leftDexpInv` and `rightDexpInv`: `leftDexpInv (-X) = rightDexpInv X`. -/
@[simp]
theorem leftDexpInv_neg (X : LeftInvariantDerivation I G) :
    leftDexpInv (-X) = rightDexpInv X := by
  simp [leftDexpInv_def, rightDexpInv_def]

/-- Negation swaps `rightDexpInv` and `leftDexpInv`: `rightDexpInv (-X) = leftDexpInv X`. -/
@[simp]
theorem rightDexpInv_neg (X : LeftInvariantDerivation I G) :
    rightDexpInv (-X) = leftDexpInv X := by
  simp [leftDexpInv_def, rightDexpInv_def]

/-- On a commutative Lie group, `leftDexp X = 1`. -/
theorem leftDexp_eq_one_of_isMulCommutative [IsMulCommutative G]
    (X : LeftInvariantDerivation I G) : leftDexp X = 1 := by
  simp [leftDexp_def, adCLM_eq_zero_of_isMulCommutative]

/-- On a commutative Lie group, `rightDexp X = 1`. -/
theorem rightDexp_eq_one_of_isMulCommutative [IsMulCommutative G]
    (X : LeftInvariantDerivation I G) : rightDexp X = 1 := by
  simp [rightDexp_def, adCLM_eq_zero_of_isMulCommutative]

/-- On a commutative Lie group, `leftDexpInv X = 1`. -/
theorem leftDexpInv_eq_one_of_isMulCommutative [IsMulCommutative G]
    (X : LeftInvariantDerivation I G) : leftDexpInv X = 1 := by
  simp [leftDexpInv_def, leftDexp_eq_one_of_isMulCommutative]

/-- On a commutative Lie group, `rightDexpInv X = 1`. -/
theorem rightDexpInv_eq_one_of_isMulCommutative [IsMulCommutative G]
    (X : LeftInvariantDerivation I G) : rightDexpInv X = 1 := by
  simp [rightDexpInv_def, rightDexp_eq_one_of_isMulCommutative]

/-- `AdCLM (lieExp X) * leftDexp X = rightDexp X`. -/
theorem AdCLM_lieExp_mul_leftDexp (X : LeftInvariantDerivation I G) :
    AdCLM I (lieExp (I := I) X) * leftDexp X = rightDexp X := by
  rw [AdCLM_lieExp, leftDexp_def, rightDexp_def]
  exact exp_mul_oneSubExpNegDivSelf (adCLM I G X)

/-- Composition form of `AdCLM_lieExp_mul_leftDexp`. -/
theorem AdCLM_lieExp_comp_leftDexp (X : LeftInvariantDerivation I G) :
    (AdCLM I (lieExp (I := I) X)).comp (leftDexp X) = rightDexp X :=
  AdCLM_lieExp_mul_leftDexp X

/-- `AdCLM (lieExp (-X)) * rightDexp X = leftDexp X`. -/
theorem AdCLM_lieExp_neg_mul_rightDexp (X : LeftInvariantDerivation I G) :
    AdCLM I (lieExp (I := I) (-X)) * rightDexp X = leftDexp X := by
  rw [AdCLM_lieExp (-X), map_neg, rightDexp_def, leftDexp_def]
  exact exp_neg_mul_oneSubExpNegDivSelf_neg (adCLM I G X)

/-- Composition form of `AdCLM_lieExp_neg_mul_rightDexp`. -/
theorem AdCLM_lieExp_neg_comp_rightDexp (X : LeftInvariantDerivation I G) :
    (AdCLM I (lieExp (I := I) (-X))).comp (rightDexp X) = leftDexp X :=
  AdCLM_lieExp_neg_mul_rightDexp X

/-- `AdCLM (lieExp X)` commutes with `leftDexp X`. -/
theorem commute_AdCLM_lieExp_leftDexp (X : LeftInvariantDerivation I G) :
    Commute (AdCLM I (lieExp (I := I) X)) (leftDexp X) := by
  rw [AdCLM_lieExp, leftDexp_def]
  exact commute_exp_oneSubExpNegDivSelf (adCLM I G X)

/-- `AdCLM (lieExp X)` commutes with `rightDexp X`. -/
theorem commute_AdCLM_lieExp_rightDexp (X : LeftInvariantDerivation I G) :
    Commute (AdCLM I (lieExp (I := I) X)) (rightDexp X) := by
  rw [← AdCLM_lieExp_mul_leftDexp X]
  exact (Commute.refl _).mul_right (commute_AdCLM_lieExp_leftDexp X)

/-- `adCLM X` commutes with `leftDexp X`. -/
theorem commute_adCLM_leftDexp (X : LeftInvariantDerivation I G) :
    Commute (adCLM I G X) (leftDexp X) :=
  commute_oneSubExpNegDivSelf (adCLM I G X)

/-- `adCLM X` commutes with `rightDexp X`. -/
theorem commute_adCLM_rightDexp (X : LeftInvariantDerivation I G) :
    Commute (adCLM I G X) (rightDexp X) := by
  have h := (commute_oneSubExpNegDivSelf (𝕂 := ℝ) (-adCLM I G X)).neg_left
  rwa [neg_neg] at h

/-- `adCLM X * leftDexp X = 1 - AdCLM (lieExp (-X))`. -/
theorem adCLM_mul_leftDexp (X : LeftInvariantDerivation I G) :
    adCLM I G X * leftDexp X = 1 - AdCLM I (lieExp (I := I) (-X)) := by
  rw [leftDexp_def, mul_oneSubExpNegDivSelf, AdCLM_lieExp, map_neg]

/-- `adCLM X * rightDexp X = AdCLM (lieExp X) - 1`. -/
theorem adCLM_mul_rightDexp (X : LeftInvariantDerivation I G) :
    adCLM I G X * rightDexp X = AdCLM I (lieExp (I := I) X) - 1 := by
  calc adCLM I G X * rightDexp X
      = -((-adCLM I G X) * oneSubExpNegDivSelf ℝ (-adCLM I G X)) := by
          rw [rightDexp_def, neg_mul, neg_neg]
    _ = -(1 - exp (adCLM I G X)) := by
          rw [mul_oneSubExpNegDivSelf (𝕂 := ℝ) (-adCLM I G X), neg_neg]
    _ = AdCLM I (lieExp (I := I) X) - 1 := by rw [AdCLM_lieExp, neg_sub]

/-- `leftDexp X X = X`. -/
@[simp]
theorem leftDexp_apply_self (X : LeftInvariantDerivation I G) :
    leftDexp X X = X := by
  have hfix : ∀ t : ℝ, exp (t • -adCLM I G X) X = X := fun t ↦ by
    have h1 : exp (t • -adCLM I G X) = AdCLM I (lieExp (I := I) ((-t) • X)) := by
      rw [AdCLM_lieExp ((-t) • X), map_smul, neg_smul, smul_neg]
    rw [h1, AdCLM_apply]
    exact TauCeti.Lie.Ad_lieExp_smul_apply_eq_self_of_lie_eq_zero (lie_self X) (-t)
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ exp (t • -adCLM I G X)) MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact ((NormedSpace.exp_continuous (𝔸 :=
      LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G)).comp
      (continuous_id.smul continuous_const))
  rw [leftDexp_def, oneSubExpNegDivSelf_eq_integral_exp,
    ContinuousLinearMap.intervalIntegral_apply hint]
  have hcongr : (fun t : ℝ ↦ exp (t • -adCLM I G X) X) = fun _ ↦ X :=
    funext hfix
  rw [hcongr, intervalIntegral.integral_const, sub_zero, one_smul]

/-- `rightDexp X X = X`. -/
@[simp]
theorem rightDexp_apply_self (X : LeftInvariantDerivation I G) :
    rightDexp X X = X := by
  apply neg_injective
  rw [← map_neg, ← leftDexp_neg X, leftDexp_apply_self]

/-- Sufficient norm condition `‖adCLM X‖ < log 2` for `leftDexp X` to be invertible. -/
theorem isUnit_leftDexp_of_norm_lt_log_two {X : LeftInvariantDerivation I G}
    (hX : ‖adCLM I G X‖ < Real.log 2) :
    IsUnit (leftDexp X) :=
  isUnit_oneSubExpNegDivSelf hX

/-- Sufficient norm condition `‖adCLM X‖ < log 2` for `rightDexp X` to be invertible. -/
theorem isUnit_rightDexp_of_norm_lt_log_two {X : LeftInvariantDerivation I G}
    (hX : ‖adCLM I G X‖ < Real.log 2) :
    IsUnit (rightDexp X) :=
  isUnit_oneSubExpNegDivSelf (by rwa [norm_neg])

/-- `rightDexp X` is a unit if and only if `leftDexp X` is a unit. -/
theorem isUnit_rightDexp_iff_isUnit_leftDexp (X : LeftInvariantDerivation I G) :
    IsUnit (rightDexp X) ↔ IsUnit (leftDexp X) := by
  refine ⟨fun hR ↦ ?_, fun hL ↦ ?_⟩
  · rw [← AdCLM_lieExp_neg_mul_rightDexp X]
    exact (isUnit_AdCLM (I := I) (lieExp (I := I) (-X))).mul hR
  · rw [← AdCLM_lieExp_mul_leftDexp X]
    exact (isUnit_AdCLM (I := I) (lieExp (I := I) X)).mul hL

/-- Left inverse identity `leftDexpInv X * leftDexp X = 1` when `leftDexp X` is a unit. -/
theorem leftDexpInv_mul_leftDexp {X : LeftInvariantDerivation I G} (h : IsUnit (leftDexp X)) :
    leftDexpInv X * leftDexp X = 1 :=
  Ring.inverse_mul_cancel _ h

/-- Right inverse identity `leftDexp X * leftDexpInv X = 1` when `leftDexp X` is a unit. -/
theorem leftDexp_mul_leftDexpInv {X : LeftInvariantDerivation I G} (h : IsUnit (leftDexp X)) :
    leftDexp X * leftDexpInv X = 1 :=
  Ring.mul_inverse_cancel _ h

/-- Left inverse identity `rightDexpInv X * rightDexp X = 1` when `rightDexp X` is a unit. -/
theorem rightDexpInv_mul_rightDexp {X : LeftInvariantDerivation I G} (h : IsUnit (rightDexp X)) :
    rightDexpInv X * rightDexp X = 1 :=
  Ring.inverse_mul_cancel _ h

/-- Right inverse identity `rightDexp X * rightDexpInv X = 1` when `rightDexp X` is a unit. -/
theorem rightDexp_mul_rightDexpInv {X : LeftInvariantDerivation I G} (h : IsUnit (rightDexp X)) :
    rightDexp X * rightDexpInv X = 1 :=
  Ring.mul_inverse_cancel _ h

/-- Pointwise left inverse evaluation `leftDexpInv X (leftDexp X Y) = Y` when invertible. -/
@[simp]
theorem leftDexpInv_leftDexp_apply {X : LeftInvariantDerivation I G} (h : IsUnit (leftDexp X))
    (Y : LeftInvariantDerivation I G) :
    leftDexpInv X (leftDexp X Y) = Y :=
  DFunLike.congr_fun (leftDexpInv_mul_leftDexp h) Y

/-- Pointwise right inverse evaluation `leftDexp X (leftDexpInv X Y) = Y` when invertible. -/
@[simp]
theorem leftDexp_leftDexpInv_apply {X : LeftInvariantDerivation I G} (h : IsUnit (leftDexp X))
    (Y : LeftInvariantDerivation I G) :
    leftDexp X (leftDexpInv X Y) = Y :=
  DFunLike.congr_fun (leftDexp_mul_leftDexpInv h) Y

/-- Pointwise left inverse evaluation `rightDexpInv X (rightDexp X Y) = Y` when invertible. -/
@[simp]
theorem rightDexpInv_rightDexp_apply {X : LeftInvariantDerivation I G} (h : IsUnit (rightDexp X))
    (Y : LeftInvariantDerivation I G) :
    rightDexpInv X (rightDexp X Y) = Y :=
  DFunLike.congr_fun (rightDexpInv_mul_rightDexp h) Y

/-- Pointwise right inverse evaluation `rightDexp X (rightDexpInv X Y) = Y` when invertible. -/
@[simp]
theorem rightDexp_rightDexpInv_apply {X : LeftInvariantDerivation I G} (h : IsUnit (rightDexp X))
    (Y : LeftInvariantDerivation I G) :
    rightDexp X (rightDexpInv X Y) = Y :=
  DFunLike.congr_fun (rightDexp_mul_rightDexpInv h) Y

/-- Unconditional intertwining identity: `rightDexpInv X * AdCLM (lieExp X) = leftDexpInv X`. -/
theorem rightDexpInv_mul_AdCLM_lieExp (X : LeftInvariantDerivation I G) :
    rightDexpInv X * AdCLM I (lieExp (I := I) X) = leftDexpInv X := by
  by_cases h : IsUnit (leftDexp X)
  · have hR : IsUnit (rightDexp X) := (isUnit_rightDexp_iff_isUnit_leftDexp X).mpr h
    have hid : (rightDexpInv X * AdCLM I (lieExp (I := I) X)) * leftDexp X = 1 := by
      calc (rightDexpInv X * AdCLM I (lieExp (I := I) X)) * leftDexp X
          = rightDexpInv X * (AdCLM I (lieExp (I := I) X) * leftDexp X) := mul_assoc _ _ _
        _ = rightDexpInv X * rightDexp X := by rw [AdCLM_lieExp_mul_leftDexp]
        _ = 1 := rightDexpInv_mul_rightDexp hR
    calc rightDexpInv X * AdCLM I (lieExp (I := I) X)
        = (rightDexpInv X * AdCLM I (lieExp (I := I) X)) * 1 := (mul_one _).symm
      _ = (rightDexpInv X * AdCLM I (lieExp (I := I) X)) *
            (leftDexp X * leftDexpInv X) := by rw [leftDexp_mul_leftDexpInv h]
      _ = ((rightDexpInv X * AdCLM I (lieExp (I := I) X)) * leftDexp X) *
            leftDexpInv X := (mul_assoc _ _ _).symm
      _ = leftDexpInv X := by rw [hid, one_mul]
  · have hR : ¬ IsUnit (rightDexp X) := by
      rwa [isUnit_rightDexp_iff_isUnit_leftDexp]
    rw [rightDexpInv_def, leftDexpInv_def, Ring.inverse_non_unit _ h,
      Ring.inverse_non_unit _ hR, zero_mul]

/-- Composition form of `rightDexpInv_mul_AdCLM_lieExp`. -/
theorem rightDexpInv_comp_AdCLM_lieExp (X : LeftInvariantDerivation I G) :
    (rightDexpInv X).comp (AdCLM I (lieExp (I := I) X)) = leftDexpInv X :=
  rightDexpInv_mul_AdCLM_lieExp X

/-- Unconditional intertwining identity: `AdCLM (lieExp X) * rightDexpInv X = leftDexpInv X`. -/
theorem AdCLM_lieExp_mul_rightDexpInv (X : LeftInvariantDerivation I G) :
    AdCLM I (lieExp (I := I) X) * rightDexpInv X = leftDexpInv X := by
  by_cases h : IsUnit (leftDexp X)
  · have hR : IsUnit (rightDexp X) := (isUnit_rightDexp_iff_isUnit_leftDexp X).mpr h
    have hid : leftDexp X * (AdCLM I (lieExp (I := I) X) * rightDexpInv X) = 1 := by
      calc leftDexp X * (AdCLM I (lieExp (I := I) X) * rightDexpInv X)
          = (leftDexp X * AdCLM I (lieExp (I := I) X)) * rightDexpInv X := (mul_assoc _ _ _).symm
        _ = (AdCLM I (lieExp (I := I) X) * leftDexp X) * rightDexpInv X := by
            rw [(commute_AdCLM_lieExp_leftDexp X).eq]
        _ = rightDexp X * rightDexpInv X := by rw [AdCLM_lieExp_mul_leftDexp]
        _ = 1 := rightDexp_mul_rightDexpInv hR
    calc AdCLM I (lieExp (I := I) X) * rightDexpInv X
        = 1 * (AdCLM I (lieExp (I := I) X) * rightDexpInv X) := (one_mul _).symm
      _ = (leftDexpInv X * leftDexp X) *
            (AdCLM I (lieExp (I := I) X) * rightDexpInv X) := by
          rw [leftDexpInv_mul_leftDexp h]
      _ = leftDexpInv X *
            (leftDexp X * (AdCLM I (lieExp (I := I) X) * rightDexpInv X)) := mul_assoc _ _ _
      _ = leftDexpInv X := by rw [hid, mul_one]
  · have hR : ¬ IsUnit (rightDexp X) := by
      rwa [isUnit_rightDexp_iff_isUnit_leftDexp]
    rw [rightDexpInv_def, leftDexpInv_def, Ring.inverse_non_unit _ h,
      Ring.inverse_non_unit _ hR, mul_zero]

/-- Composition form of `AdCLM_lieExp_mul_rightDexpInv`. -/
theorem AdCLM_lieExp_comp_rightDexpInv (X : LeftInvariantDerivation I G) :
    (AdCLM I (lieExp (I := I) X)).comp (rightDexpInv X) = leftDexpInv X :=
  AdCLM_lieExp_mul_rightDexpInv X

/-- Unconditional intertwining identity: `leftDexpInv X * AdCLM (lieExp (-X)) = rightDexpInv X`.
-/
theorem leftDexpInv_mul_AdCLM_lieExp_neg (X : LeftInvariantDerivation I G) :
    leftDexpInv X * AdCLM I (lieExp (I := I) (-X)) = rightDexpInv X := by
  simpa only [neg_neg, leftDexpInv_neg, rightDexpInv_neg] using
    rightDexpInv_mul_AdCLM_lieExp (-X)

/-- `leftDexp` is `C^∞` on `𝔤`. -/
theorem contDiff_leftDexp : ContDiff ℝ ∞ (leftDexp (I := I) (G := G)) :=
  contDiff_oneSubExpNegDivSelf.comp (adCLM I G).contDiff

/-- `rightDexp` is `C^∞` on `𝔤`. -/
theorem contDiff_rightDexp : ContDiff ℝ ∞ (rightDexp (I := I) (G := G)) :=
  contDiff_oneSubExpNegDivSelf.comp (adCLM I G).contDiff.neg

/-- `leftDexpInv` is `C^∞` at any `X` where `leftDexp X` is a unit. -/
theorem contDiffAt_leftDexpInv_of_isUnit {X : LeftInvariantDerivation I G}
    (h : IsUnit (leftDexp X)) : ContDiffAt ℝ ∞ (leftDexpInv (I := I) (G := G)) X :=
  contDiff_leftDexp.contDiffAt.inverse h

/-- `rightDexpInv` is `C^∞` at any `X` where `rightDexp X` is a unit. -/
theorem contDiffAt_rightDexpInv_of_isUnit {X : LeftInvariantDerivation I G}
    (h : IsUnit (rightDexp X)) : ContDiffAt ℝ ∞ (rightDexpInv (I := I) (G := G)) X :=
  contDiff_rightDexp.contDiffAt.inverse h

end LieGroupOps

end LeftInvariantDerivation
