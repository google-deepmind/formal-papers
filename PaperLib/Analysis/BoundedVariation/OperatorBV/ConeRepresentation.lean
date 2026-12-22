/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FirstOrderElliptic.Basic
public import PaperLib.Analysis.OperatorBV.Symbol
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import PaperLib.Analysis.BoundedVariation.OperatorBV.CEllipticFactorization
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Pointwise Smith Cone Representation Inequality for $\mathbb{C}$-Elliptic Operators

For a $\mathbb{C}$-elliptic constant-coefficient homogeneous first-order symbol
`A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)` (`0 < d`), this module proves the pointwise
Smith cone representation estimate bounding `‖u x‖ₑ` for every smooth function
`u : EuclideanSpace ℝ (Fin d) → V` by an $L^1$-average of `u` over a shifted ball
`Metric.ball (x + h • v) (α * h)` together with a Riesz-potential integral of
`firstOrderApply A u` over the open cone `PaperLib.OperatorBV.coneSet x v h α`.

## Main definitions

* `PaperLib.OperatorBV.coneSet`: open truncated cone with apex `x`, axis direction `v`, height `h`,
  and aperture parameter `α`, together with `coneSet_def`, `mem_coneSet`, `coneSet_eq_biUnion_ball`,
  `isOpen_coneSet`, `measurableSet_coneSet`, `norm_sub_pos_of_mem_coneSet`,
  `norm_sub_lt_of_mem_coneSet`, and `notMem_coneSet_self`.

## Main results

* `PaperLib.OperatorBV.eNorm_le_coneRepresentation_of_isCEllipticSymbol`: pointwise Smith cone
  representation inequality for smooth maps under any $\mathbb{C}$-elliptic symbol `A`.

## References

* K. T. Smith, *Formulas to represent functions by their derivatives*, *Math. Ann.* **188** (1970),
  53–77, Theorem 4.3.
* D. Breit, L. Diening, and F. Gmeineder, *On the trace operator for functions of bounded
  $\mathbb{A}$-variation*, *Analysis & PDE* **13** (2020), no. 2, 559–594.
* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.OperatorBV

/-! ### Section 1: Open Truncated Cones -/

section ConeSet

/-- The open truncated cone with apex `x`, axis direction `v`, height `h`, and aperture ratio `α`,
formed by all segment points `x + t • (y - x)` with `t ∈ (0, 1]` and
`y ∈ Metric.ball (x + h • v) (α * h)`. -/
def coneSet {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (h α : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ y ∈ Metric.ball (x + h • v) (α * h),
    z = x + t • (y - x)}

/-- Definitional expansion of `coneSet`. -/
theorem coneSet_def {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (h α : ℝ) :
    coneSet x v h α =
      {z | ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ y ∈ Metric.ball (x + h • v) (α * h),
        z = x + t • (y - x)} := by rfl

/-- Membership characterization for `coneSet`. -/
@[simp] theorem mem_coneSet {d : ℕ} {x v z : EuclideanSpace ℝ (Fin d)} {h α : ℝ} :
    z ∈ coneSet x v h α ↔
      ∃ t ∈ Set.Ioc (0 : ℝ) 1, ∃ y ∈ Metric.ball (x + h • v) (α * h),
        z = x + t • (y - x) := by rfl

/-- Representation of `coneSet` as a union of open balls along the axis segment. -/
theorem coneSet_eq_biUnion_ball {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (h α : ℝ) :
    coneSet x v h α =
      ⋃ t ∈ Set.Ioc (0 : ℝ) 1, Metric.ball (x + (t * h) • v) (t * α * h) := by
  ext z
  simp only [mem_coneSet, Set.mem_iUnion, Metric.mem_ball, dist_eq_norm]
  constructor
  · rintro ⟨t, ht, y, hy, rfl⟩
    refine ⟨t, ht, ?_⟩
    have hsub : x + t • (y - x) - (x + (t * h) • v) = t • (y - (x + h • v)) := by
      rw [mul_smul, smul_sub, smul_sub, smul_add]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1.le, mul_assoc]
    exact mul_lt_mul_of_pos_left hy ht.1
  · rintro ⟨t, ht, hz⟩
    refine ⟨t, ht, x + t⁻¹ • (z - x), ?_, ?_⟩
    · have hsub : x + t⁻¹ • (z - x) - (x + h • v) = t⁻¹ • (z - (x + (t * h) • v)) := by
        rw [smul_sub, smul_sub, smul_add, mul_smul, smul_smul, inv_mul_cancel₀ ht.1.ne',
          one_smul]
        abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le), inv_mul_lt_iff₀ ht.1,
        ← mul_assoc]
      exact hz
    · rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul, add_sub_cancel]

/-- Every `coneSet` is an open subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_coneSet {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (h α : ℝ) :
    IsOpen (coneSet x v h α) := by
  rw [coneSet_eq_biUnion_ball]
  exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

/-- Every `coneSet` is Borel measurable. -/
theorem measurableSet_coneSet {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) (h α : ℝ) :
    MeasurableSet (coneSet x v h α) :=
  (isOpen_coneSet x v h α).measurableSet

/-- Points of `coneSet x v h α` have strictly positive distance from the apex `x` when
`‖v‖ = 1`, `α ≤ 1`, and `0 < h`. -/
theorem norm_sub_pos_of_mem_coneSet {d : ℕ} {x v z : EuclideanSpace ℝ (Fin d)} {h α : ℝ}
    (hv : ‖v‖ = 1) (hα : α ≤ 1) (hh : 0 < h) (hz : z ∈ coneSet x v h α) :
    0 < ‖z - x‖ := by
  rcases mem_coneSet.mp hz with ⟨t, ht, y, hy, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hyx : 0 < ‖y - x‖ := by
    have hhv : ‖h • v‖ = h := by rw [norm_smul, Real.norm_of_nonneg hh.le, hv, mul_one]
    have htri : ‖h • v‖ ≤ ‖y - x‖ + ‖y - (x + h • v)‖ := by
      calc ‖h • v‖ = ‖(y - x) - (y - (x + h • v))‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖y - (x + h • v)‖ := norm_sub_le _ _
    have hαh : α * h ≤ h := by nlinarith
    linarith
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
  exact mul_pos ht.1 hyx

/-- Points of `coneSet x v h α` lie within distance `(1 + α) * h` of the apex `x` when
`‖v‖ = 1` and `0 < h`. -/
theorem norm_sub_lt_of_mem_coneSet {d : ℕ} {x v z : EuclideanSpace ℝ (Fin d)} {h α : ℝ}
    (hv : ‖v‖ = 1) (hh : 0 < h) (hz : z ∈ coneSet x v h α) :
    ‖z - x‖ < (1 + α) * h := by
  rcases mem_coneSet.mp hz with ⟨t, ht, y, hy, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hyx : ‖y - x‖ < (1 + α) * h := by
    have hhv : ‖h • v‖ = h := by rw [norm_smul, Real.norm_of_nonneg hh.le, hv, mul_one]
    have htri : ‖y - x‖ ≤ ‖y - (x + h • v)‖ + ‖h • v‖ := by
      have : y - x = (y - (x + h • v)) + h • v := by abel
      rw [this]
      exact norm_add_le (y - (x + h • v)) (h • v)
    linarith
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hyx

/-- The apex `x` does not belong to `coneSet x v h α` when `‖v‖ = 1`, `α ≤ 1`, and `0 < h`. -/
theorem notMem_coneSet_self {d : ℕ} {x v : EuclideanSpace ℝ (Fin d)} {h α : ℝ}
    (hv : ‖v‖ = 1) (hα : α ≤ 1) (hh : 0 < h) :
    x ∉ coneSet x v h α := by
  intro hx
  have hpos := norm_sub_pos_of_mem_coneSet hv hα hh hx
  simp at hpos

end ConeSet

/-! ### Section 2: 1D Taylor Formula and Segment Chain Rule -/

section TaylorAndChainRule

private theorem taylor_integral_remainder {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {g : ℝ → V} (hg : ContDiff ℝ ∞ g) {m : ℕ} (hm : 1 ≤ m) (ε : ℝ) :
    g ε = ∑ k ∈ Finset.range m, ((ε - 1) ^ k / (k.factorial : ℝ)) • iteratedDeriv k g 1 +
      ((-1 : ℝ) ^ m / ((m - 1).factorial : ℝ)) •
        ∫ t in ε..1, (t - ε) ^ (m - 1) • iteratedDeriv m g t := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_smul, iteratedDeriv_zero, pow_one, Nat.sub_self,
      iteratedDeriv_one, neg_smul]
    have hderiv : ∀ t ∈ Set.uIcc ε 1, HasDerivAt g (deriv g t) t := fun t _ ↦
      (hg.differentiable (by simp) t).hasDerivAt
    have hint : IntervalIntegrable (deriv g) volume ε 1 :=
      (hg.continuous_deriv (by simp)).intervalIntegrable ε 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    abel
  | succ m hm ih =>
    have hderiv_F : ∀ t ∈ Set.uIcc ε 1,
        HasDerivAt (fun s : ℝ ↦ ((s - ε) ^ m / (m : ℝ)) • iteratedDeriv m g s)
          ((t - ε) ^ (m - 1) • iteratedDeriv m g t +
            ((t - ε) ^ m / (m : ℝ)) • iteratedDeriv (m + 1) g t) t := by
      intro t _
      have hm_pos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - ε) ^ m / (m : ℝ)) ((t - ε) ^ (m - 1)) t := by
        have hpow : HasDerivAt (fun s : ℝ ↦ (s - ε) ^ m) ((m : ℝ) * (t - ε) ^ (m - 1)) t := by
          simpa only [id_eq, mul_one] using ((hasDerivAt_id t).sub_const ε).fun_pow m
        simpa [mul_div_cancel_left₀ _ hm_pos] using hpow.div_const (m : ℝ)
      have h2 : HasDerivAt (iteratedDeriv m g) (iteratedDeriv (m + 1) g t) t := by
        rw [iteratedDeriv_succ]
        exact (hg.differentiable_iteratedDeriv m
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)) t).hasDerivAt
      simpa only [add_comm] using h1.fun_smul h2
    have hc1 : Continuous (fun t : ℝ ↦ (t - ε) ^ (m - 1) • iteratedDeriv m g t) :=
      ((continuous_id.sub continuous_const).pow _).smul (hg.continuous_iteratedDeriv m (by simp))
    have hc2 : Continuous (fun t : ℝ ↦ ((t - ε) ^ m / (m : ℝ)) • iteratedDeriv (m + 1) g t) :=
      (((continuous_id.sub continuous_const).pow _).div_const _).smul
        (hg.continuous_iteratedDeriv (m + 1) (by simp))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F
      ((hc1.add hc2).intervalIntegrable ε 1)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable ε 1)
      (hc2.intervalIntegrable ε 1)] at hftc
    have hzero : ((ε - ε) ^ m / (m : ℝ)) • iteratedDeriv m g ε = 0 := by
      rw [sub_self, zero_pow (by omega), zero_div, zero_smul]
    rw [hzero, sub_zero] at hftc
    have hpull : ∫ t in ε..1, ((t - ε) ^ m / (m : ℝ)) • iteratedDeriv (m + 1) g t =
        (m : ℝ)⁻¹ • ∫ t in ε..1, (t - ε) ^ m • iteratedDeriv (m + 1) g t := by
      rw [← intervalIntegral.integral_smul]
      congr 1 with t
      rw [smul_smul, div_eq_inv_mul]
    have hstep : ∫ t in ε..1, (t - ε) ^ (m - 1) • iteratedDeriv m g t =
        ((1 - ε) ^ m / (m : ℝ)) • iteratedDeriv m g 1 -
          (m : ℝ)⁻¹ • ∫ t in ε..1, (t - ε) ^ m • iteratedDeriv (m + 1) g t := by
      rw [← hpull]
      exact eq_sub_of_add_eq hftc
    rw [ih, hstep, Finset.sum_range_succ, Nat.add_sub_cancel, smul_sub, smul_smul, smul_smul]
    have hfac : ((m - 1).factorial : ℝ) * (m : ℝ) = (m.factorial : ℝ) := by
      cases m with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        ring
    have hcA : (-1 : ℝ) ^ m / ((m - 1).factorial : ℝ) * ((1 - ε) ^ m / (m : ℝ)) =
        (ε - 1) ^ m / (m.factorial : ℝ) := by
      rw [div_mul_div_comm, hfac, ← mul_pow]
      congr 2
      ring
    have hcB : -((-1 : ℝ) ^ m / ((m - 1).factorial : ℝ) * (m : ℝ)⁻¹) =
        (-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ) := by
      rw [div_eq_mul_inv, mul_assoc, ← mul_inv, hfac, pow_succ]
      ring
    rw [hcA, add_assoc]
    congr 1
    rw [sub_eq_add_neg, ← neg_smul, hcB]

private theorem hasDerivAt_comp_segment {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : EuclideanSpace ℝ (Fin d) → V} (hf : ContDiff ℝ ∞ f)
    (x w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • w))
      (∑ i : Fin d, w i • coordDeriv i f (x + t • w)) t := by
  have hseg : HasDerivAt (fun s : ℝ ↦ x + s • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add x
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • w)) (fderiv ℝ f (x + t • w) w) t :=
    (hf.differentiable (by simp) (x + t • w)).hasFDerivAt.comp_hasDerivAt t hseg
  have hval : fderiv ℝ f (x + t • w) w = ∑ i : Fin d, w i • coordDeriv i f (x + t • w) := by
    have hw : w = ∑ i : Fin d, w i • EuclideanSpace.basisFun (Fin d) ℝ i := by
      simpa only [EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w).symm
    conv_lhs => arg 2; rw [hw]
    simp only [map_sum, map_smul, coordDeriv_apply]
  rwa [hval] at hcomp

private theorem iteratedDeriv_comp_segment {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : EuclideanSpace ℝ (Fin d) → V} (hu : ContDiff ℝ ∞ u)
    (x w : EuclideanSpace ℝ (Fin d)) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ u (x + s • w)) t =
      ∑ s : Fin k → Fin d, (∏ j : Fin k, w (s j)) • tupleCoordDeriv s u (x + t • w) := by
  induction k generalizing t with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s : ℝ ↦ u (x + s • w)) =
        fun r ↦ ∑ s : Fin k → Fin d,
          (∏ j : Fin k, w (s j)) • tupleCoordDeriv s u (x + r • w) :=
      funext fun r ↦ ih r
    rw [hfun]
    have hderiv : HasDerivAt
        (fun r : ℝ ↦ ∑ s : Fin k → Fin d,
          (∏ j : Fin k, w (s j)) • tupleCoordDeriv s u (x + r • w))
        (∑ s : Fin k → Fin d, (∏ j : Fin k, w (s j)) •
          ∑ i : Fin d, w i • coordDeriv i (tupleCoordDeriv s u) (x + t • w)) t :=
      HasDerivAt.fun_sum fun s _ ↦
        (hasDerivAt_comp_segment (contDiff_tupleCoordDeriv hu s) x w t).const_smul _
    rw [hderiv.deriv]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    let e : (Fin d × (Fin k → Fin d)) ≃ (Fin (k + 1) → Fin d) :=
      Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin d)
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun ⟨i, s⟩ ↦ ?_
    simp only [e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      tupleCoordDeriv_succ_apply]
    congr 1
    ring

private theorem contDiff_prod_sub {d k : ℕ} (s : Fin k → Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin k, (y - x) (s j)) := by
  suffices h : ∀ S : Finset (Fin k),
      ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ j ∈ S, (y - x) (s j)) from
    h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)))
  | @insert a S ha ih =>
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ j ∈ insert a S, (y - x) (s j)) =
        fun y ↦ (y - x) (s a) * ∏ j ∈ S, (y - x) (s j) :=
      funext fun y ↦ Finset.prod_insert ha
    rw [hfun]
    exact ((EuclideanSpace.proj (s a)).contDiff.comp (contDiff_id.sub contDiff_const)).mul ih

end TaylorAndChainRule

/-! ### Section 3: Fixed Compactly Supported Smooth Mollifier and Bounds -/

section FixedBump

private def unitBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def unitMollifier (d : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (unitBump d).normed (volume : Measure (EuclideanSpace ℝ (Fin d)))

private theorem contDiff_unitMollifier (d : ℕ) : ContDiff ℝ ∞ (unitMollifier d) :=
  (unitBump d).contDiff_normed

private theorem hasCompactSupport_unitMollifier (d : ℕ) :
    HasCompactSupport (unitMollifier d) :=
  (unitBump d).hasCompactSupport_normed

private theorem unitMollifier_nonneg (d : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    0 ≤ unitMollifier d w :=
  (unitBump d).nonneg_normed w

private theorem integral_unitMollifier (d : ℕ) :
    ∫ w : EuclideanSpace ℝ (Fin d), unitMollifier d w = 1 :=
  (unitBump d).integral_normed

private theorem tsupport_unitMollifier_subset (d : ℕ) :
    tsupport (unitMollifier d) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
  have hsub : Function.support (unitMollifier d) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d))
      (1 / 2) := by
    intro w hw
    by_contra hnot
    exact hw (by
      rw [unitMollifier, ContDiffBump.normed_def,
        (unitBump d).zero_of_le_dist (by simpa [unitBump, Metric.mem_ball, not_lt] using hnot),
        zero_div])
  exact (closure_mono hsub).trans (Metric.closure_ball_subset_closedBall)

private theorem exists_unitMollifier_deriv_bound (d m : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ j ≤ m, ∀ (q : Fin j → Fin d) (w : EuclideanSpace ℝ (Fin d)),
      |tupleCoordDeriv q (unitMollifier d) w| ≤ M := by
  have hq : ∀ (j : Fin (m + 1)) (q : Fin j.val → Fin d),
      ∃ C : ℝ, ∀ w : EuclideanSpace ℝ (Fin d), |tupleCoordDeriv q (unitMollifier d) w| ≤ C := by
    intro j q
    have hc : Continuous (tupleCoordDeriv q (unitMollifier d)) :=
      (contDiff_tupleCoordDeriv (contDiff_unitMollifier d) q).continuous
    have hs : HasCompactSupport (tupleCoordDeriv q (unitMollifier d)) :=
      hasCompactSupport_tupleCoordDeriv (hasCompactSupport_unitMollifier d) q
    simpa only [Real.norm_eq_abs] using hc.bounded_above_of_compact_support hs
  choose C hC using hq
  refine ⟨1 + ∑ j : Fin (m + 1), ∑ q : Fin j.val → Fin d, max 0 (C j q), ?_, ?_⟩
  · have hsum : 0 ≤ ∑ j : Fin (m + 1), ∑ q : Fin j.val → Fin d, max 0 (C j q) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
    linarith
  · intro j hj q w
    let jf : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have h1 : |tupleCoordDeriv q (unitMollifier d) w| ≤ max 0 (C jf q) :=
      (hC jf q w).trans (le_max_right _ _)
    have h2 : max 0 (C jf q) ≤ ∑ q' : Fin jf.val → Fin d, max 0 (C jf q') :=
      Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ q)
    have h3 : (∑ q' : Fin jf.val → Fin d, max 0 (C jf q')) ≤
        ∑ j' : Fin (m + 1), ∑ q' : Fin j'.val → Fin d, max 0 (C j' q') :=
      Finset.single_le_sum
        (f := fun j' : Fin (m + 1) ↦ ∑ q' : Fin j'.val → Fin d, max 0 (C j' q'))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
        (Finset.mem_univ jf)
    linarith

private def scaledMollifier {d : ℕ} (r : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  r⁻¹ ^ d * unitMollifier d (r⁻¹ • w)

private theorem contDiff_scaledMollifier {d : ℕ} (r : ℝ) :
    ContDiff ℝ ∞ (scaledMollifier (d := d) r) :=
  contDiff_const.mul ((contDiff_unitMollifier d).comp (contDiff_id.const_smul r⁻¹))

private theorem scaledMollifier_nonneg {d : ℕ} {r : ℝ} (hr : 0 < r)
    (w : EuclideanSpace ℝ (Fin d)) : 0 ≤ scaledMollifier r w :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _) (unitMollifier_nonneg d _)

private theorem integral_scaledMollifier {d : ℕ} {r : ℝ} (hr : 0 < r) :
    ∫ w : EuclideanSpace ℝ (Fin d), scaledMollifier r w = 1 := by
  simp only [scaledMollifier, integral_const_mul]
  rw [volume.integral_comp_smul_of_nonneg (unitMollifier d) r⁻¹ (hR := inv_nonneg.mpr hr.le)]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [hfin, smul_eq_mul, inv_pow, inv_inv, integral_unitMollifier, mul_one,
    inv_mul_cancel₀ (pow_ne_zero d hr.ne')]

private theorem tsupport_scaledMollifier_subset {d : ℕ} {r : ℝ} (hr : 0 < r) :
    tsupport (scaledMollifier (d := d) r) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2) := by
  have hsub : Function.support (scaledMollifier (d := d) r) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / 2) := by
    intro w hw
    have hηw : r⁻¹ • w ∈ Function.support (unitMollifier d) := by
      intro h0
      exact hw (by simp [scaledMollifier, h0])
    have hmem := tsupport_unitMollifier_subset d (subset_closure hηw)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr] at hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  exact closure_minimal hsub Metric.isClosed_closedBall

private theorem hasCompactSupport_scaledMollifier {d : ℕ} {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (scaledMollifier (d := d) r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r / 2))
    (subset_closure.trans (tsupport_scaledMollifier_subset hr))

private theorem abs_tupleCoordDeriv_scaledMollifier_affine_le {d m j : ℕ} {M r c : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hj : j ≤ m)
    (hM : ∀ j' ≤ m, ∀ (q : Fin j' → Fin d) (w : EuclideanSpace ℝ (Fin d)),
      |tupleCoordDeriv q (unitMollifier d) w| ≤ M)
    (a : EuclideanSpace ℝ (Fin d)) (q : Fin j → Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    |tupleCoordDeriv q (fun y ↦ scaledMollifier r (a + c • y)) z| ≤
      M * r⁻¹ ^ (d + j) * c ^ j := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ scaledMollifier r (a + c • y)) =
      fun y ↦ (r⁻¹ ^ d) • unitMollifier d (r⁻¹ • a + (r⁻¹ * c) • y) := by
    ext y
    simp only [scaledMollifier, smul_eq_mul, smul_add, mul_smul]
  rw [hfun, tupleCoordDeriv_smul_const,
    tupleCoordDeriv_comp_affine (contDiff_unitMollifier d) (r⁻¹ • a) (r⁻¹ * c) q z,
    smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _),
    abs_of_nonneg (pow_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) hc.le) _),
    mul_pow, pow_add]
  have hbound := hM j hj q (r⁻¹ • a + (r⁻¹ * c) • z)
  have hnonneg : 0 ≤ r⁻¹ ^ d * (r⁻¹ ^ j * c ^ j) := by positivity
  calc
    r⁻¹ ^ d * (r⁻¹ ^ j * c ^ j * |tupleCoordDeriv q (unitMollifier d) _|)
      = (r⁻¹ ^ d * (r⁻¹ ^ j * c ^ j)) * |tupleCoordDeriv q (unitMollifier d) _| := by ring
    _ ≤ (r⁻¹ ^ d * (r⁻¹ ^ j * c ^ j)) * M := mul_le_mul_of_nonneg_left hbound hnonneg
    _ = M * (r⁻¹ ^ d * r⁻¹ ^ j) * c ^ j := by ring

end FixedBump

/-! ### Section 4: Polynomial-Term and Remainder-Term Estimates -/

section TermEstimates

private theorem poly_term_eNorm_bound {d m k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M α h ε : ℝ} (hM : ∀ j ≤ m, ∀ (q : Fin j → Fin d) (w : EuclideanSpace ℝ (Fin d)),
      |tupleCoordDeriv q (unitMollifier d) w| ≤ M)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε < 1) (hk : k < m)
    {u : EuclideanSpace ℝ (Fin d) → V} (hu : ContDiff ℝ ∞ u)
    {x v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (s : Fin k → Fin d) :
    ‖((ε - 1) ^ k / (k.factorial : ℝ)) •
        ∫ y, (scaledMollifier (α * h) (y - (x + h • v)) * ∏ j : Fin k, (y - x) (s j)) •
          tupleCoordDeriv s u y‖ₑ ≤
      ENNReal.ofReal ((M * ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * α⁻¹ ^ (d + j) * 2 ^ j) * h⁻¹ ^ d) *
        ∫⁻ y in Metric.ball (x + h • v) (α * h), ‖u y‖ₑ := by
  set y₀ : EuclideanSpace ℝ (Fin d) := x + h • v
  set r : ℝ := α * h
  have hr : 0 < r := mul_pos hα0 hh
  set Ψ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ scaledMollifier r (y - y₀) * ∏ j : Fin k, (y - x) (s j)
  have hη_sm : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ scaledMollifier r (y - y₀)) :=
    (contDiff_scaledMollifier r).comp (contDiff_id.sub contDiff_const)
  have hprod_sm : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin k, (y - x) (s j)) :=
    contDiff_prod_sub s x
  have hΨ_sm : ContDiff ℝ ∞ Ψ := hη_sm.mul hprod_sm
  have hΨ_tsupp : tsupport Ψ ⊆ Metric.closedBall y₀ (r / 2) := by
    refine tsupport_mul_subset_left.trans ?_
    have hsupp : Function.support (fun y ↦ scaledMollifier r (y - y₀)) ⊆
        Metric.closedBall y₀ (r / 2) := by
      intro y hy
      have hmem := tsupport_scaledMollifier_subset hr (subset_closure hy)
      simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
    exact closure_minimal hsupp Metric.isClosed_closedBall
  have hΨ_cs : HasCompactSupport Ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y₀ (r / 2))
      (subset_closure.trans hΨ_tsupp)
  rw [integral_smul_tupleCoordDeriv_eq hΨ_sm hΨ_cs hu s, smul_smul]
  set cK : ℝ := M * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * α⁻¹ ^ (d + j) * 2 ^ j
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator Metric.isOpen_ball.measurableSet]
  have hsmul_norm : ‖((ε - 1) ^ k / (k.factorial : ℝ) * (-1 : ℝ) ^ k)‖ ≤
      (k.factorial : ℝ)⁻¹ := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_div, abs_pow, Nat.abs_cast, div_eq_mul_inv]
    have hε1' : |ε - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hpow : |ε - 1| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hε1'
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg _)) hpow
  rw [eNorm_smul]
  calc
    ‖((ε - 1) ^ k / (k.factorial : ℝ) * (-1 : ℝ) ^ k)‖ₑ *
        ‖∫ y, tupleCoordDeriv s Ψ y • u y‖ₑ
      ≤ ENNReal.ofReal ((k.factorial : ℝ)⁻¹) *
          ∫⁻ y, ‖tupleCoordDeriv s Ψ y • u y‖ₑ := by
        refine mul_le_mul' ?_ (eNorm_integral_le_lintegral_eNorm _)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hsmul_norm
    _ = ∫⁻ y, ENNReal.ofReal ((k.factorial : ℝ)⁻¹) * (‖tupleCoordDeriv s Ψ y‖ₑ * ‖u y‖ₑ) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y ↦ by rw [eNorm_smul]
    _ ≤ ∫⁻ y, (Metric.ball y₀ r).indicator (fun y ↦ ENNReal.ofReal (cK * h⁻¹ ^ d) * ‖u y‖ₑ) y := by
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : y ∈ Metric.ball y₀ r
        · rw [Set.indicator_of_mem hy, ← mul_assoc, ← ofReal_norm,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
          have hyx : ‖y - x‖ ≤ 2 * h := by
            rw [Metric.mem_ball, dist_eq_norm] at hy
            have htri : ‖y - x‖ ≤ ‖y - y₀‖ + ‖h • v‖ := by
              calc ‖y - x‖ = ‖(y - y₀) + h • v‖ := by congr 1; simp only [y₀]; abel
                _ ≤ ‖y - y₀‖ + ‖h • v‖ := norm_add_le _ _
            have hhv : ‖h • v‖ = h := by rw [norm_smul, Real.norm_of_nonneg hh.le, hv, mul_one]
            nlinarith
          have hMf : ∀ j ≤ k, ∀ q : Fin j → Fin d,
              |tupleCoordDeriv q (fun y ↦ scaledMollifier r (y - y₀)) y| ≤
                M * r⁻¹ ^ (d + j) := by
            intro j hj q
            have heq : (fun y' : EuclideanSpace ℝ (Fin d) ↦ scaledMollifier r (y' - y₀)) =
                fun y' ↦ scaledMollifier r (-y₀ + (1 : ℝ) • y') := by
              ext y'; simp [sub_eq_add_neg, add_comm]
            rw [heq]
            simpa using abs_tupleCoordDeriv_scaledMollifier_affine_le hr one_pos
              (hj.trans hk.le) hM (-y₀) q y
          have hMg : ∀ j ≤ k, ∀ q : Fin j → Fin d,
              |tupleCoordDeriv q (fun y ↦ ∏ l : Fin k, (y - x) (s l)) y| ≤
                (k.factorial : ℝ) * (2 * h) ^ (k - j) := by
            intro j hj q
            exact (norm_tupleCoordDeriv_prod_sub_le s q x y hj).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyx _)
                (Nat.cast_nonneg _))
          have hleib := tupleCoordDeriv_mul_bound hη_sm hprod_sm hMf hMg s
          rw [Real.norm_eq_abs]
          calc
            (k.factorial : ℝ)⁻¹ * |tupleCoordDeriv s Ψ y|
              ≤ (k.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
                  (k.choose j : ℝ) * (M * r⁻¹ ^ (d + j)) *
                    ((k.factorial : ℝ) * (2 * h) ^ (k - (k - j))) :=
                mul_le_mul_of_nonneg_left hleib (inv_nonneg.mpr (Nat.cast_nonneg _))
            _ = cK * h⁻¹ ^ d := by
                simp only [cK, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                have hsub : k - (k - j) = j := by omega
                have hfac0 : (k.factorial : ℝ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
                rw [hsub, show r = α * h from rfl, mul_inv, mul_pow, mul_pow, pow_add (h⁻¹)]
                have hcancel : h⁻¹ ^ j * h ^ j = 1 := by
                  rw [← mul_pow, inv_mul_cancel₀ hh.ne', one_pow]
                calc
                  (k.factorial : ℝ)⁻¹ *
                      ((k.choose j : ℝ) * (M * (α⁻¹ ^ (d + j) * (h⁻¹ ^ d * h⁻¹ ^ j))) *
                        ((k.factorial : ℝ) * (2 ^ j * h ^ j)))
                    = ((k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)) *
                        (h⁻¹ ^ j * h ^ j) *
                        (M * ((k.choose j : ℝ) * α⁻¹ ^ (d + j) * 2 ^ j) * h⁻¹ ^ d) := by ring
                  _ = M * ((k.choose j : ℝ) * α⁻¹ ^ (d + j) * 2 ^ j) * h⁻¹ ^ d := by
                        rw [inv_mul_cancel₀ hfac0, hcancel, one_mul, one_mul]
        · rw [Set.indicator_of_notMem hy]
          have hnot : y ∉ tsupport (tupleCoordDeriv s Ψ) := by
            intro hm
            have hcl := hΨ_tsupp (tsupport_tupleCoordDeriv_subset s Ψ hm)
            rw [Metric.mem_closedBall] at hcl
            exact hy (Metric.mem_ball.mpr (by linarith))
          rw [image_eq_zero_of_notMem_tsupport hnot]
          simp

private theorem integral_change_var_cone {d m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r t : ℝ} (ht : 0 < t) {u : EuclideanSpace ℝ (Fin d) → V}
    (x y₀ : EuclideanSpace ℝ (Fin d)) (s : Fin m → Fin d) :
    ∫ y, (scaledMollifier r (y - y₀) * ∏ j : Fin m, (y - x) (s j)) •
        tupleCoordDeriv s u (x + t • (y - x)) =
      t⁻¹ ^ (d + m) • ∫ z,
        (scaledMollifier r (x - y₀ + t⁻¹ • (z - x)) * ∏ j : Fin m, (z - x) (s j)) •
          tupleCoordDeriv s u z := by
  let H : EuclideanSpace ℝ (Fin d) → V := fun z ↦
    (scaledMollifier r (x - y₀ + t⁻¹ • (z - x)) * ∏ j : Fin m, (z - x) (s j)) •
      tupleCoordDeriv s u z
  have hH_eval (y : EuclideanSpace ℝ (Fin d)) :
      H (x + t • (y - x)) =
        t ^ m • ((scaledMollifier r (y - y₀) * ∏ j : Fin m, (y - x) (s j)) •
          tupleCoordDeriv s u (x + t • (y - x))) := by
    dsimp only [H]
    have h1 : x - y₀ + t⁻¹ • (x + t • (y - x) - x) = y - y₀ := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]; abel
    have h2 : ∏ j : Fin m, (x + t • (y - x) - x) (s j) =
        t ^ m * ∏ j : Fin m, (y - x) (s j) := by
      simp_rw [add_sub_cancel_left, PiLp.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, h2, smul_smul]
    congr 1
    ring
  have hcov : ∫ y, H (x + t • (y - x)) = t⁻¹ ^ d • ∫ z, H z := by
    have hshift1 : ∫ y, H (x + t • (y - x)) = ∫ w, H (x + t • w) :=
      integral_sub_right_eq_self (fun w ↦ H (x + t • w)) x
    rw [hshift1, volume.integral_comp_smul_of_nonneg (fun w ↦ H (x + w)) t (hR := ht.le),
      integral_add_left_eq_self H x, finrank_euclideanSpace_fin, inv_pow]
  have hmul : t ^ m • ∫ y, (scaledMollifier r (y - y₀) * ∏ j : Fin m, (y - x) (s j)) •
      tupleCoordDeriv s u (x + t • (y - x)) = t⁻¹ ^ d • ∫ z, H z := by
    rw [← integral_smul, ← hcov]
    exact integral_congr_ae (.of_forall fun y ↦ (hH_eval y).symm)
  have hinv := congrArg (fun w : V ↦ t⁻¹ ^ m • w) hmul
  dsimp only at hinv
  rw [smul_smul, ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow, one_smul,
    smul_smul, ← pow_add, add_comm m d] at hinv
  exact hinv

private theorem remainder_kernel_lintegral_bound {d m : ℕ} (hd : 0 < d)
    {M α h ε : ℝ} (hM0 : 0 ≤ M) (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hh : 0 < h)
    (hε0 : 0 < ε) {x v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    (z : EuclideanSpace ℝ (Fin d)) :
    (∫⁻ t in Set.Ioc ε 1,
      {t : ℝ | x - (x + h • v) + t⁻¹ • (z - x) ∈ Metric.ball 0 (α * h)}.indicator
        (fun t ↦ ENNReal.ofReal (t⁻¹ ^ (d + 1) *
          ∑ j ∈ Finset.range m, ((m - 1).choose j : ℝ) *
            (M * (α * h)⁻¹ ^ (d + j) * t⁻¹ ^ j) * ((m.factorial : ℝ) * ‖z - x‖ ^ (j + 1)))) t) ≤
      (coneSet x v h α).indicator
        (fun z ↦ ENNReal.ofReal (∑ j ∈ Finset.range m,
            ((m - 1).choose j : ℝ) * M * (m.factorial : ℝ) * 2 ^ (d + 2 + j) * α⁻¹ ^ (d + j)) *
          (‖z - x‖ₑ ^ (d - 1))⁻¹) z := by
  set y₀ : EuclideanSpace ℝ (Fin d) := x + h • v
  set r : ℝ := α * h
  set Cker : ℝ := ∑ j ∈ Finset.range m,
    ((m - 1).choose j : ℝ) * M * (m.factorial : ℝ) * 2 ^ (d + 2 + j) * α⁻¹ ^ (d + j)
  by_cases hz : z ∈ coneSet x v h α
  · rw [Set.indicator_of_mem hz]
    have hzx : 0 < ‖z - x‖ := norm_sub_pos_of_mem_coneSet hv (by linarith) hh hz
    set b : ℝ := 2 * ‖z - x‖ / h
    set Kz : ℝ := ∑ j ∈ Finset.range m, ((m - 1).choose j : ℝ) *
      (M * r⁻¹ ^ (d + j) * (2 * h / ‖z - x‖) ^ (d + 1 + j)) *
      ((m.factorial : ℝ) * ‖z - x‖ ^ (j + 1))
    have hstep : ∀ t ∈ Set.Ioc ε 1,
        {t : ℝ | x - y₀ + t⁻¹ • (z - x) ∈ Metric.ball 0 r}.indicator
          (fun t ↦ ENNReal.ofReal (t⁻¹ ^ (d + 1) *
            ∑ j ∈ Finset.range m, ((m - 1).choose j : ℝ) *
              (M * r⁻¹ ^ (d + j) * t⁻¹ ^ j) * ((m.factorial : ℝ) * ‖z - x‖ ^ (j + 1)))) t ≤
          (Set.Ioc (0 : ℝ) b).indicator (fun _ ↦ ENNReal.ofReal Kz) t := by
      intro t ht
      by_cases hball : x - y₀ + t⁻¹ • (z - x) ∈ Metric.ball 0 r
      · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | x - y₀ + t⁻¹ • (z - x) ∈ Metric.ball 0 r}
          from hball)]
        have ht0 : 0 < t := lt_trans hε0 ht.1
        rw [Metric.mem_ball, dist_zero_right] at hball
        have hhv : ‖h • v‖ = h := by rw [norm_smul, Real.norm_of_nonneg hh.le, hv, mul_one]
        have hdiff : x - y₀ + t⁻¹ • (z - x) = t⁻¹ • (z - x) - h • v := by simp only [y₀]; abel
        rw [hdiff] at hball
        have hlow : h / 2 < t⁻¹ * ‖z - x‖ := by
          have htri : ‖h • v‖ ≤ ‖t⁻¹ • (z - x)‖ + ‖t⁻¹ • (z - x) - h • v‖ := by
            calc ‖h • v‖ = ‖t⁻¹ • (z - x) - (t⁻¹ • (z - x) - h • v)‖ := by congr 1; abel
              _ ≤ ‖t⁻¹ • (z - x)‖ + ‖t⁻¹ • (z - x) - h • v‖ := norm_sub_le _ _
          rw [hhv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)] at htri
          nlinarith
        have hhigh : t⁻¹ * ‖z - x‖ < 2 * h := by
          have htri : ‖t⁻¹ • (z - x)‖ ≤ ‖t⁻¹ • (z - x) - h • v‖ + ‖h • v‖ := by
            calc ‖t⁻¹ • (z - x)‖ = ‖(t⁻¹ • (z - x) - h • v) + h • v‖ := by congr 1; abel
              _ ≤ ‖t⁻¹ • (z - x) - h • v‖ + ‖h • v‖ := norm_add_le _ _
          rw [hhv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)] at htri
          nlinarith
        have htb : t ≤ b := by
          have h1 : t * (h / 2) < ‖z - x‖ := by
            have := mul_lt_mul_of_pos_left hlow ht0
            rwa [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at this
          rw [show b = 2 * ‖z - x‖ / h from rfl, le_div_iff₀ hh]
          linarith
        have htinv : t⁻¹ ≤ 2 * h / ‖z - x‖ := by
          rw [le_div_iff₀ hzx]
          exact hhigh.le
        rw [Set.indicator_of_mem (show t ∈ Set.Ioc (0 : ℝ) b from ⟨ht0, htb⟩)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hpow : t⁻¹ ^ (d + 1 + j) ≤ (2 * h / ‖z - x‖) ^ (d + 1 + j) :=
          pow_le_pow_left₀ (inv_nonneg.mpr ht0.le) htinv _
        have heq : t⁻¹ ^ (d + 1) * (((m - 1).choose j : ℝ) * (M * r⁻¹ ^ (d + j) * t⁻¹ ^ j) *
            ((m.factorial : ℝ) * ‖z - x‖ ^ (j + 1))) =
            ((m - 1).choose j : ℝ) * (M * r⁻¹ ^ (d + j) * t⁻¹ ^ (d + 1 + j)) *
              ((m.factorial : ℝ) * ‖z - x‖ ^ (j + 1)) := by
          rw [pow_add]; ring
        rw [heq]
        have hcoeff : 0 ≤ ((m - 1).choose j : ℝ) * M * r⁻¹ ^ (d + j) *
            ((m.factorial : ℝ) * ‖z - x‖ ^ (j + 1)) := by positivity
        nlinarith
      · rw [Set.indicator_of_notMem
          (show t ∉ {t : ℝ | x - y₀ + t⁻¹ • (z - x) ∈ Metric.ball 0 r} from hball)]
        exact zero_le
    calc
      (∫⁻ t in Set.Ioc ε 1,
          {t : ℝ | x - y₀ + t⁻¹ • (z - x) ∈ Metric.ball 0 r}.indicator
            (fun t ↦ ENNReal.ofReal (t⁻¹ ^ (d + 1) *
              ∑ j ∈ Finset.range m, ((m - 1).choose j : ℝ) *
                (M * r⁻¹ ^ (d + j) * t⁻¹ ^ j) * ((m.factorial : ℝ) * ‖z - x‖ ^ (j + 1)))) t)
        ≤ ∫⁻ t in Set.Ioc ε 1, (Set.Ioc (0 : ℝ) b).indicator (fun _ ↦ ENNReal.ofReal Kz) t :=
          setLIntegral_mono' measurableSet_Ioc hstep
      _ ≤ ∫⁻ t, (Set.Ioc (0 : ℝ) b).indicator (fun _ ↦ ENNReal.ofReal Kz) t :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal Kz * volume (Set.Ioc (0 : ℝ) b) :=
          lintegral_indicator_const measurableSet_Ioc _
      _ = ENNReal.ofReal (Kz * b) := by
          rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ by
            positivity)]
      _ = ENNReal.ofReal (Cker * ‖z - x‖⁻¹ ^ (d - 1)) := by
          congr 1
          simp only [Kz, Cker, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hdeg : d + 1 + j = (d - 1) + (j + 2) := by omega
          have hcancel_h : h ^ (d + 1 + j) * (h⁻¹ ^ (d + j) * h⁻¹) = 1 := by
            rw [← pow_succ, show d + j + 1 = d + 1 + j by omega, ← mul_pow,
              mul_inv_cancel₀ hh.ne', one_pow]
          have hcancel_z : ‖z - x‖ ^ (j + 1) * ‖z - x‖ * ‖z - x‖⁻¹ ^ (d + 1 + j) =
              ‖z - x‖⁻¹ ^ (d - 1) := by
            rw [← pow_succ, hdeg, pow_add (‖z - x‖⁻¹), ← mul_assoc, mul_comm (‖z - x‖ ^ (j + 2)),
              mul_assoc, ← mul_pow, mul_inv_cancel₀ hzx.ne', one_pow, mul_one]
          rw [show r = α * h from rfl, show b = 2 * ‖z - x‖ / h from rfl,
            div_eq_mul_inv (2 * h), div_eq_mul_inv (2 * ‖z - x‖), mul_inv, mul_pow, mul_pow,
            mul_pow]
          calc
            ((m - 1).choose j : ℝ) *
                (M * (α⁻¹ ^ (d + j) * h⁻¹ ^ (d + j)) *
                  (2 ^ (d + 1 + j) * h ^ (d + 1 + j) * ‖z - x‖⁻¹ ^ (d + 1 + j))) *
                ((m.factorial : ℝ) * ‖z - x‖ ^ (j + 1)) * (2 * ‖z - x‖ * h⁻¹)
              = ((m - 1).choose j : ℝ) * M * (m.factorial : ℝ) *
                  (2 ^ (d + 1 + j) * 2) * α⁻¹ ^ (d + j) *
                  (h ^ (d + 1 + j) * (h⁻¹ ^ (d + j) * h⁻¹)) *
                  (‖z - x‖ ^ (j + 1) * ‖z - x‖ * ‖z - x‖⁻¹ ^ (d + 1 + j)) := by ring
            _ = ((m - 1).choose j : ℝ) * M * (m.factorial : ℝ) *
                  2 ^ (d + 2 + j) * α⁻¹ ^ (d + j) * ‖z - x‖⁻¹ ^ (d - 1) := by
                  rw [hcancel_h, hcancel_z, mul_one, ← pow_succ, show d + 1 + j + 1 = d + 2 + j
                    by omega]
      _ = ENNReal.ofReal Cker * (‖z - x‖ₑ ^ (d - 1))⁻¹ := by
          rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
            ENNReal.ofReal_pow (inv_nonneg.mpr (norm_nonneg _)),
            ENNReal.ofReal_inv_of_pos hzx, ofReal_norm, ENNReal.inv_pow]
  · rw [Set.indicator_of_notMem hz]
    refine le_of_eq ?_
    refine setLIntegral_eq_zero measurableSet_Ioc fun t ht ↦ ?_
    dsimp only [Pi.zero_apply]
    refine Set.indicator_of_notMem ?_ _
    intro hball
    change x - y₀ + t⁻¹ • (z - x) ∈ Metric.ball 0 r at hball
    apply hz
    refine mem_coneSet.mpr ⟨t, ⟨lt_trans hε0 ht.1, ht.2⟩, x + t⁻¹ • (z - x), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
      have heq : x + t⁻¹ • (z - x) - (x + h • v) = x - y₀ + t⁻¹ • (z - x) := by
        simp only [y₀]; abel
      rw [heq]
      rwa [sub_zero] at hball
    · have ht0 : 0 < t := lt_trans hε0 ht.1
      rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, add_sub_cancel]

private theorem remainder_term_eNorm_bound {d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m)
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)}
    {L : (Fin m → Fin d) → (Fin (m - 1) → Fin d) → (W →L[ℝ] V)}
    (hfact : ∀ (u : EuclideanSpace ℝ (Fin d) → V), ContDiff ℝ ∞ u →
      ∀ (s : Fin m → Fin d) (z : EuclideanSpace ℝ (Fin d)),
        tupleCoordDeriv s u z =
          ∑ r : Fin (m - 1) → Fin d, L s r (tupleCoordDeriv r (firstOrderApply A u) z))
    {M α h ε : ℝ} (hM : ∀ j ≤ m, ∀ (q : Fin j → Fin d) (w : EuclideanSpace ℝ (Fin d)),
      |tupleCoordDeriv q (unitMollifier d) w| ≤ M)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε < 1)
    {u : EuclideanSpace ℝ (Fin d) → V} (hu : ContDiff ℝ ∞ u)
    {x v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (s : Fin m → Fin d) :
    ‖∫ y, scaledMollifier (α * h) (y - (x + h • v)) •
        ∫ t in ε..1, (t - ε) ^ (m - 1) • (∏ j : Fin m, (y - x) (s j)) •
          tupleCoordDeriv s u (x + t • (y - x))‖ₑ ≤
      ENNReal.ofReal ((∑ q : Fin (m - 1) → Fin d, ‖L s q‖) *
        ∑ j ∈ Finset.range m, ((m - 1).choose j : ℝ) * M * (m.factorial : ℝ) *
          2 ^ (d + 2 + j) * α⁻¹ ^ (d + j)) *
        ∫⁻ z in coneSet x v h α,
          ‖firstOrderApply A u z‖ₑ * (‖z - x‖ₑ ^ (d - 1))⁻¹ := by
  set y₀ : EuclideanSpace ℝ (Fin d) := x + h • v
  set r : ℝ := α * h
  have hr : 0 < r := mul_pos hα0 hh
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Nat.zero_le m) Fin.elim0 0)
  set F : EuclideanSpace ℝ (Fin d) → ℝ → V := fun y t ↦
    (t - ε) ^ (m - 1) •
      ((scaledMollifier r (y - y₀) * ∏ j : Fin m, (y - x) (s j)) •
        tupleCoordDeriv s u (x + t • (y - x)))
  have hpull : ∀ y, scaledMollifier r (y - y₀) •
      ∫ t in ε..1, (t - ε) ^ (m - 1) • (∏ j : Fin m, (y - x) (s j)) •
        tupleCoordDeriv s u (x + t • (y - x)) = ∫ t in Set.Ioc ε 1, F y t := by
    intro y
    rw [intervalIntegral.integral_of_le hε1.le, ← integral_smul]
    congr 1 with t
    simp only [F, smul_smul]
    congr 1; ring
  simp_rw [hpull]
  have hF_cont : Continuous (Function.uncurry F) := by
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (p.2 - ε) ^ (m - 1)) :=
      (continuous_snd.sub continuous_const).pow _
    have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        scaledMollifier r (p.1 - y₀)) :=
      (contDiff_scaledMollifier r).continuous.comp (continuous_fst.sub continuous_const)
    have h3 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ∏ j : Fin m, (p.1 - x) (s j)) :=
      continuous_finsetProd _ fun j _ ↦
        (EuclideanSpace.proj (s j)).continuous.comp (continuous_fst.sub continuous_const)
    have h4 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        tupleCoordDeriv s u (x + p.2 • (p.1 - x))) :=
      (contDiff_tupleCoordDeriv hu s).continuous.comp
        (continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const)))
    exact h1.smul ((h2.mul h3).smul h4)
  have hF_int : Integrable (Function.uncurry F)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (Set.Ioc ε 1))) := by
    have hK : IntegrableOn (Function.uncurry F)
        (Metric.closedBall y₀ (r / 2) ×ˢ Set.Icc ε 1) (volume.prod volume) :=
      hF_cont.continuousOn.integrableOn_compact
        ((isCompact_closedBall y₀ (r / 2)).prod isCompact_Icc)
    have hK' : IntegrableOn (Function.uncurry F)
        (Metric.closedBall y₀ (r / 2) ×ˢ Set.Ioc ε 1) (volume.prod volume) :=
      hK.mono_set (Set.prod_mono Subset.rfl Set.Ioc_subset_Icc_self)
    have hmeas : (volume.prod volume).restrict (Metric.closedBall y₀ (r / 2) ×ˢ Set.Ioc ε 1) =
        (volume.prod (volume.restrict (Set.Ioc ε 1))).restrict
          (Metric.closedBall y₀ (r / 2) ×ˢ Set.univ) := by
      rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [IntegrableOn, hmeas] at hK'
    refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall y₀ (r / 2) ×ˢ
      Set.univ) ?_).mp hK'
    rintro ⟨y, t⟩ hyt
    refine ⟨?_, trivial⟩
    have hηy : y - y₀ ∈ Function.support (scaledMollifier r) := by
      intro h0
      exact hyt (by simp [Function.uncurry, F, h0])
    simpa [Metric.mem_closedBall, dist_eq_norm] using
      tsupport_scaledMollifier_subset hr (subset_closure hηy)
  rw [MeasureTheory.integral_integral_swap hF_int]
  set K : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun t z ↦
    {t : ℝ | x - y₀ + t⁻¹ • (z - x) ∈ Metric.ball 0 r}.indicator
      (fun t ↦ ENNReal.ofReal (t⁻¹ ^ (d + 1) *
        ∑ j ∈ Finset.range m, ((m - 1).choose j : ℝ) *
          (M * r⁻¹ ^ (d + j) * t⁻¹ ^ j) * ((m.factorial : ℝ) * ‖z - x‖ ^ (j + 1)))) t
  have hK_meas : Measurable (Function.uncurry K) := by
    have hset : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin d) |
        x - y₀ + p.1⁻¹ • (p.2 - x) ∈ Metric.ball 0 r} :=
      Metric.isOpen_ball.measurableSet.preimage
        (measurable_const.add ((measurable_fst.inv).smul (measurable_snd.sub measurable_const)))
    have hbase : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (p.1⁻¹ ^ (d + 1) *
          ∑ j ∈ Finset.range m, ((m - 1).choose j : ℝ) *
            (M * r⁻¹ ^ (d + j) * p.1⁻¹ ^ j) * ((m.factorial : ℝ) * ‖p.2 - x‖ ^ (j + 1)))) := by
      refine ENNReal.measurable_ofReal.comp ((measurable_fst.inv.pow_const _).mul ?_)
      exact Finset.measurable_sum _ fun j _ ↦
        ((measurable_const.mul (measurable_const.mul (measurable_fst.inv.pow_const j))).mul
          (measurable_const.mul ((measurable_snd.sub measurable_const).norm.pow_const _)))
    have heq : Function.uncurry K =
        {p : ℝ × EuclideanSpace ℝ (Fin d) |
          x - y₀ + p.1⁻¹ • (p.2 - x) ∈ Metric.ball 0 r}.indicator
        (fun p ↦ ENNReal.ofReal (p.1⁻¹ ^ (d + 1) *
          ∑ j ∈ Finset.range m, ((m - 1).choose j : ℝ) *
            (M * r⁻¹ ^ (d + j) * p.1⁻¹ ^ j) * ((m.factorial : ℝ) * ‖p.2 - x‖ ^ (j + 1)))) := by
      ext ⟨t, z⟩
      by_cases hball : x - y₀ + t⁻¹ • (z - x) ∈ Metric.ball 0 r
      · rw [Function.uncurry_apply_pair,
          Set.indicator_of_mem
            (show (t, z) ∈ {p : ℝ × EuclideanSpace ℝ (Fin d) |
              x - y₀ + p.1⁻¹ • (p.2 - x) ∈ Metric.ball 0 r} from hball)]
        dsimp only [K]
        rw [Set.indicator_of_mem
          (show t ∈ {t : ℝ | x - y₀ + t⁻¹ • (z - x) ∈ Metric.ball 0 r} from hball)]
      · rw [Function.uncurry_apply_pair,
          Set.indicator_of_notMem
            (show (t, z) ∉ {p : ℝ × EuclideanSpace ℝ (Fin d) |
              x - y₀ + p.1⁻¹ • (p.2 - x) ∈ Metric.ball 0 r} from hball)]
        dsimp only [K]
        rw [Set.indicator_of_notMem
          (show t ∉ {t : ℝ | x - y₀ + t⁻¹ • (z - x) ∈ Metric.ball 0 r} from hball)]
    rw [heq]
    exact hbase.indicator hset
  set ML : ℝ := ∑ q : Fin (m - 1) → Fin d, ‖L s q‖
  have hslice (t : ℝ) (ht : t ∈ Set.Ioc ε 1) :
      ‖∫ y, F y t‖ₑ ≤ ENNReal.ofReal ML * ∫⁻ z, K t z * ‖firstOrderApply A u z‖ₑ := by
    have ht0 : 0 < t := lt_trans hε0 ht.1
    set Φ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      scaledMollifier r (x - y₀ + t⁻¹ • (z - x)) * ∏ j : Fin m, (z - x) (s j)
    have hη_aff : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) ↦
        scaledMollifier r (x - y₀ + t⁻¹ • (z - x))) :=
      (contDiff_scaledMollifier r).comp
        (contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul t⁻¹))
    have hprod_sm : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) ↦
        ∏ j : Fin m, (z - x) (s j)) := contDiff_prod_sub s x
    have hΦ_sm : ContDiff ℝ ∞ Φ := hη_aff.mul hprod_sm
    have hΦ_tsupp : tsupport Φ ⊆ Metric.closedBall (x + t • (y₀ - x)) (t * r / 2) := by
      refine tsupport_mul_subset_left.trans ?_
      have hsupp : Function.support (fun z ↦ scaledMollifier r (x - y₀ + t⁻¹ • (z - x))) ⊆
          Metric.closedBall (x + t • (y₀ - x)) (t * r / 2) := by
        intro z hz
        have hmem := tsupport_scaledMollifier_subset hr (subset_closure hz)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hrew : z - (x + t • (y₀ - x)) = t • (x - y₀ + t⁻¹ • (z - x)) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, smul_sub, smul_sub]; abel
        rw [hrew, norm_smul, Real.norm_of_nonneg ht0.le]
        have := mul_le_mul_of_nonneg_left hmem ht0.le
        linarith
      exact closure_minimal hsupp Metric.isClosed_closedBall
    have hΦ_cs : HasCompactSupport Φ :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (x + t • (y₀ - x)) (t * r / 2))
        (subset_closure.trans hΦ_tsupp)
    have hrewrite : ∫ y, F y t =
        ((t - ε) ^ (m - 1) * t⁻¹ ^ (d + m) * (-1 : ℝ) ^ (m - 1)) •
          ∑ q : Fin (m - 1) → Fin d,
            L s q (∫ z, tupleCoordDeriv q Φ z • firstOrderApply A u z) := by
      simp only [F, integral_smul]
      rw [integral_change_var_cone ht0 x y₀ s]
      have hfact_int : ∫ z, Φ z • tupleCoordDeriv s u z =
          (-1 : ℝ) ^ (m - 1) • ∑ q : Fin (m - 1) → Fin d,
            L s q (∫ z, tupleCoordDeriv q Φ z • firstOrderApply A u z) := by
        have h1 : (fun z ↦ Φ z • tupleCoordDeriv s u z) =
            fun z ↦ ∑ q : Fin (m - 1) → Fin d,
              L s q (Φ z • tupleCoordDeriv q (firstOrderApply A u) z) := by
          ext z
          rw [hfact u hu s z, Finset.smul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ (map_smul _ _ _).symm
        rw [h1, integral_finsetSum]
        · rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          have hint_q : Integrable (fun z ↦ Φ z • tupleCoordDeriv q (firstOrderApply A u) z) :=
            (hΦ_sm.continuous.smul (contDiff_tupleCoordDeriv (contDiff_firstOrderApply A hu)
              q).continuous).integrable_of_hasCompactSupport hΦ_cs.smul_right
          rw [ContinuousLinearMap.integral_comp_comm _ hint_q,
            integral_smul_tupleCoordDeriv_eq hΦ_sm hΦ_cs (contDiff_firstOrderApply A hu) q,
            map_smul]
        · intro q _
          exact ((L s q).continuous.comp (hΦ_sm.continuous.smul
            (contDiff_tupleCoordDeriv (contDiff_firstOrderApply A hu)
              q).continuous)).integrable_of_hasCompactSupport
            (hΦ_cs.smul_right.comp_left (map_zero (L s q)))
      rw [hfact_int, smul_smul, smul_smul, mul_assoc]
    rw [hrewrite, eNorm_smul]
    have hcoeff : ‖(t - ε) ^ (m - 1) * t⁻¹ ^ (d + m) * (-1 : ℝ) ^ (m - 1)‖ ≤ t⁻¹ ^ (d + 1) := by
      have hte0 : 0 ≤ t - ε := sub_nonneg.mpr ht.1.le
      have hte1 : t - ε ≤ t := by linarith
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hte0 _), abs_of_nonneg (pow_nonneg (inv_nonneg.mpr ht0.le) _),
        abs_pow, abs_neg, abs_one, one_pow, mul_one]
      have hpow : (t - ε) ^ (m - 1) ≤ t ^ (m - 1) := pow_le_pow_left₀ hte0 hte1 _
      calc
        (t - ε) ^ (m - 1) * t⁻¹ ^ (d + m)
          ≤ t ^ (m - 1) * t⁻¹ ^ (d + m) :=
            mul_le_mul_of_nonneg_right hpow (pow_nonneg (inv_nonneg.mpr ht0.le) _)
        _ = t⁻¹ ^ (d + 1) := by
            rw [show d + m = (d + 1) + (m - 1) by omega, pow_add, ← mul_assoc,
              mul_comm (t ^ (m - 1)), mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0.ne',
              one_pow, mul_one]
    have hq_bound (q : Fin (m - 1) → Fin d) :
        ENNReal.ofReal (t⁻¹ ^ (d + 1)) *
          ‖L s q (∫ z, tupleCoordDeriv q Φ z • firstOrderApply A u z)‖ₑ ≤
          ENNReal.ofReal ‖L s q‖ * ∫⁻ z, K t z * ‖firstOrderApply A u z‖ₑ := by
      have hclm : ‖L s q (∫ z, tupleCoordDeriv q Φ z • firstOrderApply A u z)‖ₑ ≤
          ENNReal.ofReal ‖L s q‖ * ‖∫ z, tupleCoordDeriv q Φ z • firstOrderApply A u z‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm _ _)
      calc
        ENNReal.ofReal (t⁻¹ ^ (d + 1)) *
            ‖L s q (∫ z, tupleCoordDeriv q Φ z • firstOrderApply A u z)‖ₑ
          ≤ ENNReal.ofReal (t⁻¹ ^ (d + 1)) *
              (ENNReal.ofReal ‖L s q‖ *
                ∫⁻ z, ‖tupleCoordDeriv q Φ z • firstOrderApply A u z‖ₑ) :=
            mul_le_mul_of_nonneg_left
              (hclm.trans (mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm _)
                zero_le)) zero_le
        _ = ENNReal.ofReal ‖L s q‖ *
              ∫⁻ z, ENNReal.ofReal (t⁻¹ ^ (d + 1)) *
                (‖tupleCoordDeriv q Φ z‖ₑ * ‖firstOrderApply A u z‖ₑ) := by
            rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1; refine lintegral_congr fun z ↦ by rw [eNorm_smul]
        _ ≤ ENNReal.ofReal ‖L s q‖ * ∫⁻ z, K t z * ‖firstOrderApply A u z‖ₑ := by
            refine mul_le_mul_of_nonneg_left (lintegral_mono fun z ↦ ?_) zero_le
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ zero_le
            by_cases hball : x - y₀ + t⁻¹ • (z - x) ∈ Metric.ball 0 r
            · dsimp only [K]
              rw [Set.indicator_of_mem (show t ∈ {t : ℝ | x - y₀ + t⁻¹ • (z - x) ∈ Metric.ball 0 r}
                from hball), ← ofReal_norm,
                ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr ht0.le) _)]
              refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
                (pow_nonneg (inv_nonneg.mpr ht0.le) _))
              rw [Real.norm_eq_abs]
              have hMf : ∀ j ≤ m - 1, ∀ q' : Fin j → Fin d,
                  |tupleCoordDeriv q' (fun z' ↦ scaledMollifier r (x - y₀ + t⁻¹ • (z' - x))) z| ≤
                    M * r⁻¹ ^ (d + j) * t⁻¹ ^ j := by
                intro j hj q'
                have heq : (fun z' : EuclideanSpace ℝ (Fin d) ↦
                    scaledMollifier r (x - y₀ + t⁻¹ • (z' - x))) =
                    fun z' ↦ scaledMollifier r ((x - y₀ - t⁻¹ • x) + t⁻¹ • z') := by
                  ext z'; simp [smul_sub]; abel_nf
                rw [heq]
                exact abs_tupleCoordDeriv_scaledMollifier_affine_le hr (inv_pos.mpr ht0)
                  (hj.trans (Nat.sub_le m 1)) hM (x - y₀ - t⁻¹ • x) q' z
              have hMg : ∀ j ≤ m - 1, ∀ q' : Fin j → Fin d,
                  |tupleCoordDeriv q' (fun z' ↦ ∏ l : Fin m, (z' - x) (s l)) z| ≤
                    (m.factorial : ℝ) * ‖z - x‖ ^ (m - j) :=
                fun j hj q' ↦ norm_tupleCoordDeriv_prod_sub_le s q' x z (hj.trans (Nat.sub_le m 1))
              have hleib := tupleCoordDeriv_mul_bound hη_aff hprod_sm hMf hMg q
              rw [Nat.sub_add_cancel hm] at hleib
              refine hleib.trans_eq (Finset.sum_congr rfl fun j hj ↦ ?_)
              have hjm : j < m := Finset.mem_range.mp hj
              rw [show m - (m - 1 - j) = j + 1 by omega]
            · dsimp only [K]
              rw [Set.indicator_of_notMem
                (show t ∉ {t : ℝ | x - y₀ + t⁻¹ • (z - x) ∈ Metric.ball 0 r} from hball)]
              have hnot : z ∉ tsupport (tupleCoordDeriv q Φ) := by
                intro hm'
                have hcl := hΦ_tsupp (tsupport_tupleCoordDeriv_subset q Φ hm')
                rw [Metric.mem_closedBall, dist_eq_norm] at hcl
                have hrew : z - (x + t • (y₀ - x)) = t • (x - y₀ + t⁻¹ • (z - x)) := by
                  rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, smul_sub, smul_sub]
                  abel
                rw [hrew, norm_smul, Real.norm_of_nonneg ht0.le] at hcl
                have hlt : ‖x - y₀ + t⁻¹ • (z - x)‖ < r := by nlinarith
                exact hball (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
              rw [image_eq_zero_of_notMem_tsupport hnot]
              simp
    calc
      ‖(t - ε) ^ (m - 1) * t⁻¹ ^ (d + m) * (-1 : ℝ) ^ (m - 1)‖ₑ *
          ‖∑ q : Fin (m - 1) → Fin d,
            L s q (∫ z, tupleCoordDeriv q Φ z • firstOrderApply A u z)‖ₑ
        ≤ ENNReal.ofReal (t⁻¹ ^ (d + 1)) *
            ∑ q : Fin (m - 1) → Fin d,
              ‖L s q (∫ z, tupleCoordDeriv q Φ z • firstOrderApply A u z)‖ₑ := by
          refine mul_le_mul' ?_ (eNorm_sum_le _ _)
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hcoeff
      _ = ∑ q : Fin (m - 1) → Fin d, ENNReal.ofReal (t⁻¹ ^ (d + 1)) *
            ‖L s q (∫ z, tupleCoordDeriv q Φ z • firstOrderApply A u z)‖ₑ := Finset.mul_sum _ _ _
      _ ≤ ∑ q : Fin (m - 1) → Fin d,
            ENNReal.ofReal ‖L s q‖ * ∫⁻ z, K t z * ‖firstOrderApply A u z‖ₑ :=
          Finset.sum_le_sum fun q _ ↦ hq_bound q
      _ = ENNReal.ofReal ML * ∫⁻ z, K t z * ‖firstOrderApply A u z‖ₑ := by
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
  set Cker : ℝ := ∑ j ∈ Finset.range m,
    ((m - 1).choose j : ℝ) * M * (m.factorial : ℝ) * 2 ^ (d + 2 + j) * α⁻¹ ^ (d + j)
  have hML0 : 0 ≤ ML := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hprod_meas : AEMeasurable (Function.uncurry fun t z ↦ K t z * ‖firstOrderApply A u z‖ₑ)
      ((volume.restrict (Set.Ioc ε 1)).prod volume) :=
    (hK_meas.mul ((contDiff_firstOrderApply A hu).continuous.eNorm.measurable.comp
      measurable_snd)).aemeasurable
  calc
    ‖∫ t in Set.Ioc ε 1, ∫ y, F y t‖ₑ
      ≤ ∫⁻ t in Set.Ioc ε 1, ‖∫ y, F y t‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ t in Set.Ioc ε 1, ENNReal.ofReal ML * ∫⁻ z, K t z * ‖firstOrderApply A u z‖ₑ :=
        setLIntegral_mono' measurableSet_Ioc hslice
    _ = ENNReal.ofReal ML * ∫⁻ t in Set.Ioc ε 1, ∫⁻ z, K t z * ‖firstOrderApply A u z‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ML * ∫⁻ z, ∫⁻ t in Set.Ioc ε 1, K t z * ‖firstOrderApply A u z‖ₑ := by
        rw [lintegral_lintegral_swap hprod_meas]
    _ = ENNReal.ofReal ML *
          ∫⁻ z, (∫⁻ t in Set.Ioc ε 1, K t z) * ‖firstOrderApply A u z‖ₑ := by
        congr 1
        refine lintegral_congr fun z ↦ lintegral_mul_const' _ _ eNorm_ne_top
    _ ≤ ENNReal.ofReal ML *
          ∫⁻ z, (coneSet x v h α).indicator
            (fun z ↦ ENNReal.ofReal Cker * (‖z - x‖ₑ ^ (d - 1))⁻¹) z *
            ‖firstOrderApply A u z‖ₑ := by
        refine mul_le_mul_of_nonneg_left (lintegral_mono fun z ↦
          mul_le_mul_of_nonneg_right
            (remainder_kernel_lintegral_bound hd hM0 hα0 hα1 hh hε0 hv z) zero_le) zero_le
    _ = ENNReal.ofReal (ML * Cker) *
          ∫⁻ z in coneSet x v h α, ‖firstOrderApply A u z‖ₑ * (‖z - x‖ₑ ^ (d - 1))⁻¹ := by
        rw [ENNReal.ofReal_mul hML0, mul_assoc]
        congr 1
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator (measurableSet_coneSet x v h α)]
        refine lintegral_congr fun z ↦ ?_
        by_cases hz : z ∈ coneSet x v h α
        · simp only [Set.indicator_of_mem hz]; ring
        · simp [Set.indicator_of_notMem hz]

end TermEstimates

/-! ### Section 5: Main Pointwise Smith Cone Representation Inequality -/

section MainTheorem

private theorem tendsto_mollified_eval {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {α h : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hh : 0 < h)
    {u : EuclideanSpace ℝ (Fin d) → V} (hu : Continuous u)
    {x v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    Tendsto (fun n : ℕ ↦
      ∫ y, scaledMollifier (α * h) (y - (x + h • v)) •
        u (x + ((n + 3 : ℕ) : ℝ)⁻¹ • (y - x)))
      atTop (𝓝 (u x)) := by
  set y₀ : EuclideanSpace ℝ (Fin d) := x + h • v
  set r : ℝ := α * h
  have hr : 0 < r := mul_pos hα0 hh
  have h1 : ∫ y, scaledMollifier r (y - y₀) • u x = u x := by
    rw [integral_smul_const, integral_sub_right_eq_self (scaledMollifier r) y₀,
      integral_scaledMollifier hr, one_smul]
  rw [← h1]
  obtain ⟨Mu, hMu⟩ := (isCompact_closedBall x (2 * h)).exists_bound_of_continuousOn hu.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun y ↦ Mu * scaledMollifier r (y - y₀))
    ?_ ?_ ?_ ?_
  · intro n
    have hc : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
        scaledMollifier r (y - y₀) • u (x + ((n + 3 : ℕ) : ℝ)⁻¹ • (y - x)) := by
      have hη : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ scaledMollifier r (y - y₀) :=
        (contDiff_scaledMollifier r).continuous.comp (continuous_id.sub continuous_const)
      have hu' : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
          u (x + ((n + 3 : ℕ) : ℝ)⁻¹ • (y - x)) := by fun_prop
      exact hη.smul hu'
    exact hc.aestronglyMeasurable
  · exact (continuous_const.mul ((contDiff_scaledMollifier r).continuous.comp
      (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
      (((hasCompactSupport_scaledMollifier hr).comp_homeomorph
        (Homeomorph.subRight y₀)).mul_left)
  · intro n
    refine .of_forall fun y ↦ ?_
    by_cases hy : y ∈ Metric.closedBall y₀ (r / 2)
    · rw [norm_smul, Real.norm_of_nonneg (scaledMollifier_nonneg hr _), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (scaledMollifier_nonneg hr _)
      refine hMu _ ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have hyx : ‖y - x‖ ≤ 2 * h := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        have htri : ‖y - x‖ ≤ ‖y - y₀‖ + ‖h • v‖ := by
          calc ‖y - x‖ = ‖(y - y₀) + h • v‖ := by congr 1; simp only [y₀]; abel
            _ ≤ ‖y - y₀‖ + ‖h • v‖ := norm_add_le _ _
        have hhv : ‖h • v‖ = h := by rw [norm_smul, Real.norm_of_nonneg hh.le, hv, mul_one]
        nlinarith
      have hinv1 : ((n + 3 : ℕ) : ℝ)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]; norm_cast; omega
      nlinarith [norm_nonneg (y - x)]
    · have hnot : y - y₀ ∉ tsupport (scaledMollifier r) := fun hm ↦
        hy (by simpa [Metric.mem_closedBall, dist_eq_norm] using
          tsupport_scaledMollifier_subset hr hm)
      rw [image_eq_zero_of_notMem_tsupport hnot]
      simp
  · refine .of_forall fun y ↦ ?_
    have hε : Tendsto (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 3))
    have hpt : Tendsto (fun n : ℕ ↦ x + ((n + 3 : ℕ) : ℝ)⁻¹ • (y - x)) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add (hε.smul_const (y - x))
    exact tendsto_const_nhds.smul ((hu.tendsto x).comp hpt)

/-- **Pointwise Smith cone representation inequality for $\mathbb{C}$-elliptic operators.**
For any $\mathbb{C}$-elliptic constant-coefficient homogeneous first-order symbol
`A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)` (`0 < d`) and aperture `0 < α ≤ 1 / 2`, there
exist positive constants `C₁, C₂` such that for every smooth `u : EuclideanSpace ℝ (Fin d) → V`,
every apex `x`, every unit axis direction `v`, and every height `h > 0`, `‖u x‖ₑ` is bounded by
an `L¹`-average of `u` over `Metric.ball (x + h • v) (α * h)` plus a Riesz-potential integral of
`firstOrderApply A u` over `coneSet x v h α`. -/
theorem eNorm_le_coneRepresentation_of_isCEllipticSymbol {d : ℕ} (hd : 0 < d) {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    ∃ (C₁ C₂ : ℝ), 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (u : EuclideanSpace ℝ (Fin d) → V), ContDiff ℝ ∞ u →
        ∀ (x v : EuclideanSpace ℝ (Fin d)), ‖v‖ = 1 →
          ∀ {h : ℝ}, 0 < h →
            ‖u x‖ₑ ≤
              ENNReal.ofReal (C₁ * h⁻¹ ^ d) *
                (∫⁻ y in Metric.ball (x + h • v) (α * h), ‖u y‖ₑ) +
              ENNReal.ofReal C₂ *
                ∫⁻ z in coneSet x v h α,
                  ‖firstOrderApply A u z‖ₑ * (‖z - x‖ₑ ^ (d - 1))⁻¹ := by
  obtain ⟨m, L, hm, hfact⟩ := exists_cElliptic_tupleCoordDeriv_factorization hA
  obtain ⟨M, hMpos, hM⟩ := exists_unitMollifier_deriv_bound d m
  set C₁_raw : ℝ := ∑ k ∈ Finset.range m,
    (d ^ k : ℝ) * (M * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * α⁻¹ ^ (d + j) * 2 ^ j)
  set Cker : ℝ := ∑ j ∈ Finset.range m,
    ((m - 1).choose j : ℝ) * M * (m.factorial : ℝ) * 2 ^ (d + 2 + j) * α⁻¹ ^ (d + j)
  set C₂_raw : ℝ := ∑ s : Fin m → Fin d, (∑ q : Fin (m - 1) → Fin d, ‖L s q‖) * Cker
  have hC₁_nn : 0 ≤ C₁_raw := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hCker_nn : 0 ≤ Cker := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hC₂_nn : 0 ≤ C₂_raw := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hCker_nn
  refine ⟨C₁_raw + 1, C₂_raw + 1, by linarith, by linarith, fun u hu x v hv {h} hh ↦ ?_⟩
  set y₀ : EuclideanSpace ℝ (Fin d) := x + h • v
  set r : ℝ := α * h
  have hr : 0 < r := mul_pos hα0 hh
  set RHS : ℝ≥0∞ :=
    ENNReal.ofReal ((C₁_raw + 1) * h⁻¹ ^ d) * (∫⁻ y in Metric.ball y₀ r, ‖u y‖ₑ) +
      ENNReal.ofReal (C₂_raw + 1) *
        ∫⁻ z in coneSet x v h α, ‖firstOrderApply A u z‖ₑ * (‖z - x‖ₑ ^ (d - 1))⁻¹
  have happrox (n : ℕ) :
      ‖∫ y, scaledMollifier r (y - y₀) • u (x + ((n + 3 : ℕ) : ℝ)⁻¹ • (y - x))‖ₑ ≤ RHS := by
    set ε : ℝ := ((n + 3 : ℕ) : ℝ)⁻¹
    have hε0 : 0 < ε := inv_pos.mpr (by positivity)
    have hε1 : ε < 1 := by
      rw [inv_lt_one₀ (by positivity)]; norm_cast; omega
    have hη_cont : Continuous (fun y ↦ scaledMollifier r (y - y₀)) :=
      (contDiff_scaledMollifier r).continuous.comp (continuous_id.sub continuous_const)
    have hη_cs : HasCompactSupport (fun y ↦ scaledMollifier r (y - y₀)) :=
      (hasCompactSupport_scaledMollifier hr).comp_homeomorph (Homeomorph.subRight y₀)
    have hpt (y : EuclideanSpace ℝ (Fin d)) :
        scaledMollifier r (y - y₀) • u (x + ε • (y - x)) =
          (∑ k ∈ Finset.range m, ((ε - 1) ^ k / (k.factorial : ℝ)) •
            ∑ s : Fin k → Fin d,
              (scaledMollifier r (y - y₀) * ∏ j : Fin k, (y - x) (s j)) •
                tupleCoordDeriv s u y) +
          ((-1 : ℝ) ^ m / ((m - 1).factorial : ℝ)) •
            ∑ s : Fin m → Fin d, scaledMollifier r (y - y₀) •
              ∫ t in ε..1, (t - ε) ^ (m - 1) • (∏ j : Fin m, (y - x) (s j)) •
                tupleCoordDeriv s u (x + t • (y - x)) := by
      have hg : ContDiff ℝ ∞ (fun t : ℝ ↦ u (x + t • (y - x))) :=
        hu.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
      have htay := taylor_integral_remainder hg hm ε
      have hderiv1 (k : ℕ) : iteratedDeriv k (fun t : ℝ ↦ u (x + t • (y - x))) 1 =
          ∑ s : Fin k → Fin d, (∏ j : Fin k, (y - x) (s j)) • tupleCoordDeriv s u y := by
        simpa using iteratedDeriv_comp_segment hu x (y - x) k 1
      have hderiv_t (t : ℝ) : iteratedDeriv m (fun s : ℝ ↦ u (x + s • (y - x))) t =
          ∑ s : Fin m → Fin d,
            (∏ j : Fin m, (y - x) (s j)) • tupleCoordDeriv s u (x + t • (y - x)) :=
        iteratedDeriv_comp_segment hu x (y - x) m t
      have hint_sum :
          ∫ t in ε..1, (t - ε) ^ (m - 1) • iteratedDeriv m (fun s : ℝ ↦ u (x + s • (y - x))) t =
            ∑ s : Fin m → Fin d, ∫ t in ε..1, (t - ε) ^ (m - 1) •
              (∏ j : Fin m, (y - x) (s j)) • tupleCoordDeriv s u (x + t • (y - x)) := by
        simp_rw [hderiv_t, Finset.smul_sum, intervalIntegral.integral_of_le hε1.le]
        refine integral_finsetSum _ fun s _ ↦ ?_
        have hc_s : Continuous fun t : ℝ ↦ (t - ε) ^ (m - 1) •
            (∏ j : Fin m, (y - x) (s j)) • tupleCoordDeriv s u (x + t • (y - x)) := by
          have htu : Continuous fun t : ℝ ↦ tupleCoordDeriv s u (x + t • (y - x)) := by
            have := (contDiff_tupleCoordDeriv hu s).continuous
            fun_prop
          exact ((continuous_id.sub continuous_const).pow _).smul (continuous_const.smul htu)
        exact (hc_s.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self
      rw [htay, hint_sum, smul_add, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hderiv1 k, smul_comm, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ by rw [smul_smul]
      · rw [smul_comm, Finset.smul_sum]
    have hint_poly_ks (k : ℕ) (s : Fin k → Fin d) :
        Integrable (fun y ↦ (scaledMollifier r (y - y₀) * ∏ j : Fin k, (y - x) (s j)) •
          tupleCoordDeriv s u y) :=
      ((hη_cont.mul (continuous_finsetProd _ fun j _ ↦
        (EuclideanSpace.proj (s j)).continuous.comp (continuous_id.sub continuous_const))).smul
        (contDiff_tupleCoordDeriv hu s).continuous).integrable_of_hasCompactSupport
        ((hη_cs.mul_right).smul_right)
    have hint_rem_s (s : Fin m → Fin d) :
        Integrable (fun y ↦ scaledMollifier r (y - y₀) •
          ∫ t in ε..1, (t - ε) ^ (m - 1) • (∏ j : Fin m, (y - x) (s j)) •
            tupleCoordDeriv s u (x + t • (y - x))) := by
      have hcont_int : Continuous (fun y ↦
          ∫ t in ε..1, (t - ε) ^ (m - 1) • (∏ j : Fin m, (y - x) (s j)) •
            tupleCoordDeriv s u (x + t • (y - x))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (((continuous_snd.sub continuous_const).pow _).smul
            ((continuous_finsetProd _ fun j _ ↦
              (EuclideanSpace.proj (s j)).continuous.comp
                (continuous_fst.sub continuous_const)).smul
              ((contDiff_tupleCoordDeriv hu s).continuous.comp
                (continuous_const.add (continuous_snd.smul
                  (continuous_fst.sub continuous_const)))))) ε 1
      exact (hη_cont.smul hcont_int).integrable_of_hasCompactSupport hη_cs.smul_right
    have hint_P_k (k : ℕ) : Integrable (fun y ↦ ((ε - 1) ^ k / (k.factorial : ℝ)) •
        ∑ s : Fin k → Fin d, (scaledMollifier r (y - y₀) * ∏ j : Fin k, (y - x) (s j)) •
          tupleCoordDeriv s u y) :=
      (integrable_finsetSum _ fun s _ ↦ hint_poly_ks k s).smul _
    have hint_P : Integrable (fun y ↦ ∑ k ∈ Finset.range m, ((ε - 1) ^ k / (k.factorial : ℝ)) •
        ∑ s : Fin k → Fin d, (scaledMollifier r (y - y₀) * ∏ j : Fin k, (y - x) (s j)) •
          tupleCoordDeriv s u y) :=
      integrable_finsetSum _ fun k _ ↦ hint_P_k k
    have hint_R : Integrable (fun y ↦ ((-1 : ℝ) ^ m / ((m - 1).factorial : ℝ)) •
        ∑ s : Fin m → Fin d, scaledMollifier r (y - y₀) •
          ∫ t in ε..1, (t - ε) ^ (m - 1) • (∏ j : Fin m, (y - x) (s j)) •
            tupleCoordDeriv s u (x + t • (y - x))) :=
      (integrable_finsetSum _ fun s _ ↦ hint_rem_s s).smul _
    have hsplit :
        ∫ y, scaledMollifier r (y - y₀) • u (x + ε • (y - x)) =
          (∑ k ∈ Finset.range m, ∑ s : Fin k → Fin d,
            ((ε - 1) ^ k / (k.factorial : ℝ)) •
              ∫ y, (scaledMollifier r (y - y₀) * ∏ j : Fin k, (y - x) (s j)) •
                tupleCoordDeriv s u y) +
          ((-1 : ℝ) ^ m / ((m - 1).factorial : ℝ)) •
            ∑ s : Fin m → Fin d,
              ∫ y, scaledMollifier r (y - y₀) •
                ∫ t in ε..1, (t - ε) ^ (m - 1) • (∏ j : Fin m, (y - x) (s j)) •
                  tupleCoordDeriv s u (x + t • (y - x)) := by
      rw [integral_congr_ae (.of_forall hpt), integral_add hint_P hint_R]
      congr 1
      · rw [integral_finsetSum _ fun k _ ↦ hint_P_k k]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_smul, integral_finsetSum _ fun s _ ↦ hint_poly_ks k s, Finset.smul_sum]
      · rw [integral_smul, integral_finsetSum _ fun s _ ↦ hint_rem_s s]
    rw [hsplit]
    have hP : ‖∑ k ∈ Finset.range m, ∑ s : Fin k → Fin d,
        ((ε - 1) ^ k / (k.factorial : ℝ)) •
          ∫ y, (scaledMollifier r (y - y₀) * ∏ j : Fin k, (y - x) (s j)) •
            tupleCoordDeriv s u y‖ₑ ≤
        ENNReal.ofReal ((C₁_raw + 1) * h⁻¹ ^ d) * ∫⁻ y in Metric.ball y₀ r, ‖u y‖ₑ := by
      calc
        ‖∑ k ∈ Finset.range m, ∑ s : Fin k → Fin d,
            ((ε - 1) ^ k / (k.factorial : ℝ)) •
              ∫ y, (scaledMollifier r (y - y₀) * ∏ j : Fin k, (y - x) (s j)) •
                tupleCoordDeriv s u y‖ₑ
          ≤ ∑ k ∈ Finset.range m, ∑ s : Fin k → Fin d,
              ‖((ε - 1) ^ k / (k.factorial : ℝ)) •
                ∫ y, (scaledMollifier r (y - y₀) * ∏ j : Fin k, (y - x) (s j)) •
                  tupleCoordDeriv s u y‖ₑ :=
            (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ eNorm_sum_le _ _)
        _ ≤ ∑ k ∈ Finset.range m, ∑ _s : Fin k → Fin d,
              ENNReal.ofReal ((M * ∑ j ∈ Finset.range (k + 1),
                  (k.choose j : ℝ) * α⁻¹ ^ (d + j) * 2 ^ j) * h⁻¹ ^ d) *
                ∫⁻ y in Metric.ball y₀ r, ‖u y‖ₑ :=
            Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun s _ ↦
              poly_term_eNorm_bound hM hα0 hα1 hh hε0 hε1 (Finset.mem_range.mp hk) hu hv s
        _ = ENNReal.ofReal (C₁_raw * h⁻¹ ^ d) * ∫⁻ y in Metric.ball y₀ r, ‖u y‖ₑ := by
            simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
            congr 1
            rw [show C₁_raw * h⁻¹ ^ d = ∑ k ∈ Finset.range m, (d ^ k : ℝ) *
                ((M * ∑ j ∈ Finset.range (k + 1),
                  (k.choose j : ℝ) * α⁻¹ ^ (d + j) * 2 ^ j) * h⁻¹ ^ d) by
                simp only [C₁_raw, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring,
              ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), Nat.cast_pow]
        _ ≤ ENNReal.ofReal ((C₁_raw + 1) * h⁻¹ ^ d) * ∫⁻ y in Metric.ball y₀ r, ‖u y‖ₑ :=
            mul_le_mul_of_nonneg_right
              (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
              zero_le
    have hR : ‖((-1 : ℝ) ^ m / ((m - 1).factorial : ℝ)) •
        ∑ s : Fin m → Fin d,
          ∫ y, scaledMollifier r (y - y₀) •
            ∫ t in ε..1, (t - ε) ^ (m - 1) • (∏ j : Fin m, (y - x) (s j)) •
              tupleCoordDeriv s u (x + t • (y - x))‖ₑ ≤
        ENNReal.ofReal (C₂_raw + 1) *
          ∫⁻ z in coneSet x v h α, ‖firstOrderApply A u z‖ₑ * (‖z - x‖ₑ ^ (d - 1))⁻¹ := by
      have hfac1 : ‖(-1 : ℝ) ^ m / ((m - 1).factorial : ℝ)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)), div_le_one
            (Nat.cast_pos.mpr (Nat.factorial_pos _))]
        exact_mod_cast Nat.factorial_pos (m - 1)
      rw [eNorm_smul]
      calc
        ‖(-1 : ℝ) ^ m / ((m - 1).factorial : ℝ)‖ₑ *
            ‖∑ s : Fin m → Fin d,
              ∫ y, scaledMollifier r (y - y₀) •
                ∫ t in ε..1, (t - ε) ^ (m - 1) • (∏ j : Fin m, (y - x) (s j)) •
                  tupleCoordDeriv s u (x + t • (y - x))‖ₑ
          ≤ 1 * ∑ s : Fin m → Fin d,
              ‖∫ y, scaledMollifier r (y - y₀) •
                ∫ t in ε..1, (t - ε) ^ (m - 1) • (∏ j : Fin m, (y - x) (s j)) •
                  tupleCoordDeriv s u (x + t • (y - x))‖ₑ := by
            refine mul_le_mul' ?_ (eNorm_sum_le _ _)
            rw [← ofReal_norm, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal hfac1
        _ ≤ ∑ s : Fin m → Fin d,
              ENNReal.ofReal ((∑ q : Fin (m - 1) → Fin d, ‖L s q‖) * Cker) *
                ∫⁻ z in coneSet x v h α,
                  ‖firstOrderApply A u z‖ₑ * (‖z - x‖ₑ ^ (d - 1))⁻¹ := by
            rw [one_mul]
            exact Finset.sum_le_sum fun s _ ↦
              remainder_term_eNorm_bound hd hm hfact hM hα0 hα1 hh hε0 hε1 hu hv s
        _ = ENNReal.ofReal C₂_raw *
              ∫⁻ z in coneSet x v h α,
                ‖firstOrderApply A u z‖ₑ * (‖z - x‖ₑ ^ (d - 1))⁻¹ := by
            rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
              mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hCker_nn]
        _ ≤ ENNReal.ofReal (C₂_raw + 1) *
              ∫⁻ z in coneSet x v h α,
                ‖firstOrderApply A u z‖ₑ * (‖z - x‖ₑ ^ (d - 1))⁻¹ :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) zero_le
    dsimp only [RHS]
    exact (eNorm_add_le _ _).trans (add_le_add hP hR)
  exact le_of_tendsto
    ((continuous_eNorm.tendsto (u x)).comp (tendsto_mollified_eval hα0 hα1 hh hu.continuous hv))
    (.of_forall happrox)

end MainTheorem

end PaperLib.OperatorBV

end
