/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import Mathlib.Topology.MetricSpace.Basic
public import TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor
public import TauCeti.Analysis.Complex.FiniteOrder
public import TauCeti.Analysis.Complex.GrowthOrder

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.GrowthOrder.Exponential
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.Analysis.Complex.Liouville
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Meromorphic.Conj
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Hadamard Factorization for Entire Functions of Order at Most Two

This module develops exponential rigidity at order at most two, the numerical growth order
`Complex.growthOrder` and zero convergence exponent `Complex.zeroConvergenceExponent`, the
genus-one canonical product `Complex.canonicalProductGenusOne`, minimum-modulus lower bounds
outside excluded disks, Hadamard factorization for entire functions of order at most two with
strictly sub-quadratic zero convergence exponent, and the characteristic-function specialization
with global quadratic Gaussian lower bounds outside summably small excluded disks.

## Main declarations

* `Complex.eq_quadratic_of_cexp_orderLE_two`: an entire function `H` whose exponential has
  order at most `2` is a quadratic polynomial `q₀ + q₁ * z + q₂ * z ^ 2`.
* `Complex.exists_eq_cexp_quadratic_of_orderLE_two_ne_zero`: every zero-free entire function
  of order at most `2` is the exponential of a quadratic polynomial.
* `Complex.growthOrder`, `Complex.growthOrder_def`: the numerical growth order
  `sInf {A : ℝ | 0 ≤ A ∧ TauCeti.OrderLE f A}`.
* `Complex.zeroConvergenceExponent`, `Complex.zeroConvergenceExponent_def`: the zero convergence
  exponent `sInf {r : ℝ | 0 < r ∧ Summable (fun ρ ↦ m(ρ) * ‖ρ‖ ^ (-r))}`.
* `Complex.zeroConvergenceExponent_le_growthOrder`,
  `Complex.zeroConvergenceExponent_lt_two_of_lt_or_eq_lt`: comparison `ρ₁(f) ≤ ρ(f)` for
  entire functions with `f 0 ≠ 0` and strict inequality `ρ₁(f) < 2` when `ρ(f) ≤ 2` and
  either `ρ₁(f) < ρ(f)` or `ρ(f) < 2`.
* `Complex.canonicalProductGenusOne`, `Complex.canonicalProductGenusOne_def`,
  `Complex.canonicalProductGenusOne_zero`, `Complex.canonicalProductGenusOne_const`:
  the genus-one canonical product over `(MeromorphicOn.divisor f Set.univ).support`.
* `Complex.multipliable_canonicalProductGenusOne`,
  `Complex.differentiable_canonicalProductGenusOne`,
  `Complex.analyticOrderNatAt_canonicalProductGenusOne`,
  `Complex.orderLE_canonicalProductGenusOne`: convergence, entirety, divisor matching, and
  growth order of `Complex.canonicalProductGenusOne`.
* `Complex.exists_norm_canonicalProductGenusOne_ge_exp_neg_rpow`: Dupuy--Levin minimum-modulus
  lower bound `c * exp (-C * ‖z‖ ^ r') ≤ ‖canonicalProductGenusOne f z‖` outside the union
  of excluded disks `Metric.ball ρ (‖ρ‖ ^ (-r))` for all `r' > r`.
* `Complex.exists_hadamard_factorization_orderTwo`: Hadamard factorization
  `f z = exp (q₂ * z ^ 2 + q₁ * z) * canonicalProductGenusOne f z` for entire `f` with
  `f 0 = 1`, `TauCeti.OrderLE f 2`, and `zeroConvergenceExponent f < 2`.
* `Complex.exists_hadamard_factorization_charFun`,
  `Complex.exists_norm_ge_exp_neg_sq_of_orderLE_two`: Hermitian-symmetric and real-bounded
  characteristic-function specialization with `p₁, p₂ ∈ ℝ`, `0 ≤ p₂`, and global Gaussian lower
  bound `c * exp (-c_pi * ‖z‖ ^ 2) ≤ ‖f z‖` outside summably small excluded disks.

## References

* Chiara Amorino, Denis Belomestny, Vytautė Pilipauskaitė, Mark Podolskij, Shi-Yuan Zhou,
  *Polynomial rates via deconvolution for nonparametric estimation in McKean-Vlasov SDEs*,
  arXiv:2401.04667 (2024) (source licensed under CC BY 4.0).
-/

public section

open Complex ComplexConjugate Filter MeasureTheory Metric Bornology Set Topology Asymptotics
open scoped BigOperators

namespace Complex

/-! ### 1. Exponential rigidity at order at most two -/

/-- If `H : ℂ → ℂ` is entire and `z ↦ Complex.exp (H z)` has order at most `2`, then `H` is a
complex quadratic polynomial. -/
theorem eq_quadratic_of_cexp_orderLE_two {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (h : TauCeti.OrderLE (fun z ↦ Complex.exp (H z)) 2) :
    ∃ q₀ q₁ q₂ : ℂ, ∀ z : ℂ, H z = q₀ + q₁ * z + q₂ * z ^ 2 := by
  have hg : H =O[cobounded ℂ] fun z : ℂ ↦ ‖z‖ ^ ((5 : ℝ) / 2) :=
    hH.isBigO_of_cexp_isBigO (by norm_num : (0 : ℝ) ≤ 5 / 2)
      (h.isBigO (by norm_num : (2 : ℝ) < 5 / 2))
  have hr_real : (fun r : ℝ ↦ r ^ ((5 : ℝ) / 2)) =o[atTop] fun r : ℝ ↦ r ^ (3 : ℕ) := by
    refine (isLittleO_iff_tendsto' ?_).mpr
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr hz
      exact False.elim ((pow_ne_zero 3 hr.ne') hz)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [← Real.rpow_natCast, ← Real.rpow_sub hr]; norm_num
  have hr : (fun z : ℂ ↦ ‖z‖ ^ ((5 : ℝ) / 2)) =o[cobounded ℂ] fun z : ℂ ↦ ‖z‖ ^ (3 : ℕ) :=
    (hr_real.comp_tendsto
      (tendsto_norm_cobounded_atTop : Tendsto (fun z : ℂ ↦ ‖z‖) (cobounded ℂ) atTop)).congr
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hHo : H =o[cobounded ℂ] (· ^ (2 + 1)) :=
    hg.trans_isLittleO (hr.trans_isBigO (isBigO_of_le _ fun z ↦ by simp [norm_pow]))
  obtain ⟨p, hp, hpeq⟩ := hH.exists_eq_polynomial_eval_of_isLittleO_pow (n := 2) hHo
  refine ⟨p.coeff 0, p.coeff 1, p.coeff 2, fun z ↦ ?_⟩
  rw [congrFun hpeq z, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, mul_one, pow_one]

/-- A zero-free entire function of order at most `2` is the exponential of a complex quadratic
polynomial. -/
theorem exists_eq_cexp_quadratic_of_orderLE_two_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ho : TauCeti.OrderLE f 2) (hf0 : ∀ z : ℂ, f z ≠ 0) :
    ∃ q₀ q₁ q₂ : ℂ, ∀ z : ℂ, f z = Complex.exp (q₀ + q₁ * z + q₂ * z ^ 2) := by
  obtain ⟨H, hH, heq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hf.differentiableOn
    (by simpa only [Set.mem_image, Set.mem_univ, true_and, not_exists] using hf0)
  have he : (fun z ↦ Complex.exp (H z)) = f := funext fun z ↦ heq (mem_univ z)
  obtain ⟨q₀, q₁, q₂, hquad⟩ := eq_quadratic_of_cexp_orderLE_two (differentiableOn_univ.mp hH)
    (he.symm ▸ ho)
  exact ⟨q₀, q₁, q₂, fun z ↦ (heq (mem_univ z)).symm.trans (congrArg Complex.exp (hquad z))⟩

/-! ### 2. Growth order and zero convergence exponent -/

/-- The numerical growth order of `f : ℂ → ℂ`, defined as the infimum of nonnegative exponents `A`
for which `TauCeti.OrderLE f A` holds. -/
@[expose] noncomputable def growthOrder (f : ℂ → ℂ) : ℝ :=
  sInf {A : ℝ | 0 ≤ A ∧ TauCeti.OrderLE f A}

/-- Definitional unfolding of `Complex.growthOrder`. -/
theorem growthOrder_def (f : ℂ → ℂ) :
    growthOrder f = sInf {A : ℝ | 0 ≤ A ∧ TauCeti.OrderLE f A} :=
  rfl

/-- The numerical growth order is always nonnegative. -/
theorem growthOrder_nonneg (f : ℂ → ℂ) : 0 ≤ growthOrder f :=
  Real.sInf_nonneg fun _ hA ↦ hA.1

/-- If `f` is pointwise dominated by `g` in norm and `g` has finite order, then
`growthOrder f ≤ growthOrder g`. -/
theorem growthOrder_mono {f g : ℂ → ℂ} (hg : TauCeti.IsFiniteOrder g)
    (hfg : ∀ z : ℂ, ‖f z‖ ≤ ‖g z‖) : growthOrder f ≤ growthOrder g := by
  obtain ⟨B, hB0, hB⟩ := hg.exists_nonneg
  have hle : f =O[cobounded ℂ] g := IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ by
    simpa using hfg z)
  exact csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ ⟨B, hB0, hB⟩ fun _ ⟨hA0, hA⟩ ↦ ⟨hA0, hle.orderLE hA⟩

/-- If `0 ≤ A` and `TauCeti.OrderLE f A`, then `growthOrder f ≤ A`. -/
theorem growthOrder_le_of_orderLE {f : ℂ → ℂ} {A : ℝ} (hA : 0 ≤ A) (ho : TauCeti.OrderLE f A) :
    growthOrder f ≤ A :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hA, ho⟩

/-- If `f` has finite order and `growthOrder f < A`, then `TauCeti.OrderLE f A`. -/
theorem orderLE_of_growthOrder_lt {f : ℂ → ℂ} {A : ℝ} (hf : TauCeti.IsFiniteOrder f)
    (h : growthOrder f < A) : TauCeti.OrderLE f A := by
  obtain ⟨B, hB0, hB⟩ := hf.exists_nonneg
  have hne : {C : ℝ | 0 ≤ C ∧ TauCeti.OrderLE f C}.Nonempty := ⟨B, hB0, hB⟩
  obtain ⟨C, ⟨_, hC⟩, hCA⟩ := exists_lt_of_csInf_lt hne h
  exact hC.mono hCA.le

/-- The zero convergence exponent of `f : ℂ → ℂ`, defined as the infimum of positive exponents
`r` for which the divisor-weighted reciprocal `r`-powers over the support of
`MeromorphicOn.divisor f Set.univ` are summable. -/
@[expose] noncomputable def zeroConvergenceExponent (f : ℂ → ℂ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
    (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))}

/-- Definitional unfolding of `Complex.zeroConvergenceExponent`. -/
theorem zeroConvergenceExponent_def (f : ℂ → ℂ) :
    zeroConvergenceExponent f = sInf {r : ℝ | 0 < r ∧
      Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
        (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))} :=
  rfl

/-- The zero convergence exponent is always nonnegative. -/
theorem zeroConvergenceExponent_nonneg (f : ℂ → ℂ) : 0 ≤ zeroConvergenceExponent f :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

private theorem divisor_univ_pos_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ρ : (MeromorphicOn.divisor f Set.univ).support) :
    0 < (MeromorphicOn.divisor f Set.univ ρ : ℝ) := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  exact_mod_cast lt_of_le_of_ne (MeromorphicOn.AnalyticOnNhd.divisor_nonneg han
    (ρ : ℂ)) ρ.property.symm

private theorem divisor_eq_zero_of_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z : ℂ} (hz : f z ≠ 0) : MeromorphicOn.divisor f Set.univ z = 0 := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun w _ ↦ hf.analyticAt w
  rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn (hf.analyticAt z) (mem_univ z),
    analyticOrderNatAt, (hf.analyticAt z).analyticOrderAt_eq_zero.mpr hz]
  simp

private theorem mem_divisor_support_of_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0) {z : ℂ} (hz : f z = 0) :
    z ∈ (MeromorphicOn.divisor f Set.univ).support := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun w _ ↦ hf.analyticAt w
  have hm := han.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
    ⟨0, mem_univ 0, hf0⟩ (mem_univ z)
  rw [(hf.analyticAt z).meromorphicOrderAt_eq] at hm
  have hne_top : analyticOrderAt f z ≠ ⊤ := fun h ↦ hm (by simp [h])
  have hpos : analyticOrderNatAt f z ≠ 0 := by
    rw [ne_eq, analyticOrderNatAt, ENat.toNat_eq_zero]
    rintro (h | h)
    · exact ((hf.analyticAt z).analyticOrderAt_eq_zero.mp h) hz
    · exact hne_top h
  rw [Function.mem_support, MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn
    (hf.analyticAt z) (mem_univ z)]
  exact Nat.cast_ne_zero.mpr hpos

private theorem summable_divisor_of_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (hsum : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r₁))) :
    Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r₂)) := by
  refine Summable.of_norm_bounded_eventually hsum ?_
  filter_upwards [(MeromorphicOn.divisor_norm_sublevel_finite f 1).eventually_cofinite_notMem]
    with ρ hρ
  have hρ1 : 1 ≤ ‖(ρ : ℂ)‖ := le_of_lt (lt_of_not_ge hρ)
  have hm_pos := divisor_univ_pos_of_differentiable hf ρ
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm_pos.le (Real.rpow_nonneg (norm_nonneg _) _))]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hρ1 (neg_le_neg hr)) hm_pos.le

private theorem summable_norm_rpow_of_summable_divisor {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} (hsum : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))) :
    Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦ ‖(ρ : ℂ)‖ ^ (-r)) := by
  refine hsum.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun ρ ↦ ?_
  have hpos : (1 : ℤ) ≤ MeromorphicOn.divisor f Set.univ (ρ : ℂ) :=
    lt_of_le_of_ne (MeromorphicOn.AnalyticOnNhd.divisor_nonneg (fun w _ ↦ hf.analyticAt w) _)
      ρ.property.symm
  have hm1 : (1 : ℝ) ≤ (MeromorphicOn.divisor f Set.univ ρ : ℝ) := by exact_mod_cast hpos
  simpa using mul_le_mul_of_nonneg_right hm1 (Real.rpow_nonneg (norm_nonneg _) _)

/-- If `0 < r` and the divisor-weighted reciprocal `r`-power series converges, then
`zeroConvergenceExponent f ≤ r`. -/
theorem zeroConvergenceExponent_le_of_summable {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))) :
    zeroConvergenceExponent f ≤ r :=
  csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hr, hsum⟩

/-- For an entire function with `f 0 ≠ 0` and finite growth order, if
`zeroConvergenceExponent f < r`, then the divisor-weighted reciprocal `r`-power series converges. -/
theorem summable_divisor_of_zeroConvergenceExponent_lt {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0) (hfin : TauCeti.IsFiniteOrder f) {r : ℝ}
    (hr : zeroConvergenceExponent f < r) :
    Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)) := by
  let _ := hf0
  obtain ⟨A, hA0, hA⟩ := hfin.exists_nonneg
  have hne : {s : ℝ | 0 < s ∧ Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-s))}.Nonempty :=
    ⟨A + 1, by linarith, hA.summable_divisor_mul_norm_rpow hf (by linarith)⟩
  obtain ⟨s, ⟨_, hs⟩, hsr⟩ := exists_lt_of_csInf_lt hne hr
  exact summable_divisor_of_le hf hsr.le hs

private theorem exists_exponent_between_one_two {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0) (ho : TauCeti.OrderLE f 2) (hρ : zeroConvergenceExponent f < 2) :
    ∃ r : ℝ, 1 < r ∧ r < 2 ∧ zeroConvergenceExponent f < r ∧
      Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
        (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)) ∧
      Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
        (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ)) ∧
      Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦ ‖(ρ : ℂ)‖ ^ (-r)) := by
  set r : ℝ := (max 1 (zeroConvergenceExponent f) + 2) / 2
  have hmax : max (1 : ℝ) (zeroConvergenceExponent f) < 2 := max_lt (by norm_num) hρ
  have hr1 : 1 < r := by
    have := le_max_left (1 : ℝ) (zeroConvergenceExponent f); dsimp [r]; linarith
  have hr2 : r < 2 := by dsimp [r]; linarith
  have hr_gt : zeroConvergenceExponent f < r := by
    have := le_max_right (1 : ℝ) (zeroConvergenceExponent f); dsimp [r]; linarith
  have hsum_r := summable_divisor_of_zeroConvergenceExponent_lt hf hf0 ho.isFiniteOrder hr_gt
  exact ⟨r, hr1, hr2, hr_gt, hsum_r, summable_divisor_of_le hf hr2.le hsum_r,
    summable_norm_rpow_of_summable_divisor hf hsum_r⟩

/-- For an entire function of finite order with `f 0 ≠ 0`, the zero convergence exponent is at
most the growth order: `zeroConvergenceExponent f ≤ growthOrder f`. -/
theorem zeroConvergenceExponent_le_growthOrder {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0) (hfin : TauCeti.IsFiniteOrder f) :
    zeroConvergenceExponent f ≤ growthOrder f := by
  let _ := hf0
  refine le_of_forall_gt_imp_ge_of_dense fun p hp ↦ ?_
  have hp2 : TauCeti.OrderLE f ((growthOrder f + p) / 2) :=
    orderLE_of_growthOrder_lt hfin (by linarith)
  exact zeroConvergenceExponent_le_of_summable ((growthOrder_nonneg f).trans_lt hp)
    (hp2.summable_divisor_mul_norm_rpow hf (by linarith))

/-- If `f` is entire with `f 0 ≠ 0`, `TauCeti.OrderLE f 2`, and either
`zeroConvergenceExponent f < growthOrder f` or
`zeroConvergenceExponent f = growthOrder f ∧ growthOrder f < 2`, then
`zeroConvergenceExponent f < 2` and there exists `r ∈ Set.Ioo 1 2` with summable divisor-weighted
reciprocal `r`-powers. -/
theorem zeroConvergenceExponent_lt_two_of_lt_or_eq_lt {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0) (ho : TauCeti.OrderLE f 2)
    (hlt : zeroConvergenceExponent f < growthOrder f ∨
      (zeroConvergenceExponent f = growthOrder f ∧ growthOrder f < 2)) :
    zeroConvergenceExponent f < 2 ∧ ∃ r ∈ Set.Ioo (1 : ℝ) 2,
      Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
        (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)) := by
  have hg2 : growthOrder f ≤ 2 := growthOrder_le_of_orderLE (by norm_num) ho
  have hρ2 : zeroConvergenceExponent f < 2 :=
    hlt.elim (fun h ↦ h.trans_le hg2) (fun ⟨h1, h2⟩ ↦ by linarith)
  obtain ⟨r, hr1, hr2, _, hsum_r, _, _⟩ := exists_exponent_between_one_two hf hf0 ho hρ2
  exact ⟨hρ2, r, ⟨hr1, hr2⟩, hsum_r⟩

/-! ### 3. Genus-one canonical product and minimum-modulus lower bound -/

/-- The genus-one Weierstrass canonical product over the support of the whole-plane divisor
`MeromorphicOn.divisor f Set.univ`, weighted by divisor multiplicities. -/
@[expose] noncomputable def canonicalProductGenusOne (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∏' ρ : (MeromorphicOn.divisor f Set.univ).support,
    Complex.weierstrassFactor 1 (z / (ρ : ℂ)) ^ (MeromorphicOn.divisor f Set.univ ρ).toNat

/-- Definitional unfolding of `Complex.canonicalProductGenusOne`. -/
theorem canonicalProductGenusOne_def (f : ℂ → ℂ) (z : ℂ) :
    canonicalProductGenusOne f z =
      ∏' ρ : (MeromorphicOn.divisor f Set.univ).support,
        Complex.weierstrassFactor 1 (z / (ρ : ℂ)) ^ (MeromorphicOn.divisor f Set.univ ρ).toNat :=
  rfl

/-- The genus-one canonical product is normalized to `1` at the origin. -/
@[simp]
theorem canonicalProductGenusOne_zero (f : ℂ → ℂ) : canonicalProductGenusOne f 0 = 1 := by
  simp [canonicalProductGenusOne_def]

/-- A constant function has trivial genus-one canonical product. -/
@[simp]
theorem canonicalProductGenusOne_const (c : ℂ) (z : ℂ) :
    canonicalProductGenusOne (fun _ : ℂ ↦ c) z = 1 := by
  simp [canonicalProductGenusOne_def, MeromorphicOn.divisor_const]

private noncomputable def genusOneTerm (f : ℂ → ℂ)
    (ρ : (MeromorphicOn.divisor f Set.univ).support) (z : ℂ) : ℂ :=
  Complex.weierstrassFactor 1 (z / (ρ : ℂ)) ^ (MeromorphicOn.divisor f Set.univ ρ).toNat

private theorem differentiable_genusOneTerm (f : ℂ → ℂ)
    (ρ : (MeromorphicOn.divisor f Set.univ).support) :
    Differentiable ℂ (genusOneTerm f ρ) :=
  ((Complex.differentiable_weierstrassFactor 1).comp
    (differentiable_id.div_const (ρ : ℂ))).pow _

private theorem norm_pow_sub_one_le_two_mul {u : ℂ} {m : ℕ} (hum : (m : ℝ) * ‖u‖ ≤ 1) :
    ‖(1 + u) ^ m - 1‖ ≤ 2 * (m : ℝ) * ‖u‖ := by
  have h1 : ‖(1 + u) ^ m - 1‖ ≤ Real.exp ((m : ℝ) * ‖u‖) - 1 := by
    simpa [Finset.prod_const, Finset.sum_const, nsmul_eq_mul] using
      Finset.norm_prod_one_add_sub_one_le (Finset.range m) (fun _ ↦ u)
  have hnorm : ‖(((m : ℝ) * ‖u‖ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hum
  have h2 := Complex.norm_exp_sub_one_le (x := (((m : ℝ) * ‖u‖ : ℝ) : ℂ)) hnorm
  have hexp_eq : ‖Complex.exp (((m : ℝ) * ‖u‖ : ℝ) : ℂ) - 1‖ =
      Real.exp ((m : ℝ) * ‖u‖) - 1 := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity)))]
  rw [hexp_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h2
  linarith

private theorem divisor_support_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (ρ : (MeromorphicOn.divisor f Set.univ).support) : (ρ : ℂ) ≠ 0 :=
  fun h0 ↦ ρ.property (h0.symm ▸ divisor_eq_zero_of_ne_zero hf hf0)

private theorem divisor_toNat_eq_coe {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ρ : (MeromorphicOn.divisor f Set.univ).support) :
    ((MeromorphicOn.divisor f Set.univ ρ).toNat : ℝ) =
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) := by
  have hpos := divisor_univ_pos_of_differentiable hf ρ
  exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hpos.le)

private theorem summable_scale_divisor_sq {f : ℂ → ℂ}
    (hsum2 : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ))) (R : ℝ) :
    Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      6 * (max R 0) ^ 2 * (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ)) :=
  (hsum2.mul_left (6 * (max R 0) ^ 2)).congr fun _ ↦ by ring

private theorem eventually_norm_genusOneTerm_sub_one_le {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (hsum2 : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ))) (R : ℝ) :
    ∀ᶠ ρ : (MeromorphicOn.divisor f Set.univ).support in cofinite,
      ∀ z ∈ closedBall (0 : ℂ) R, ‖genusOneTerm f ρ z - 1‖ ≤
        6 * (max R 0) ^ 2 * (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ) := by
  set R' : ℝ := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  have hsmall : ∀ᶠ ρ : (MeromorphicOn.divisor f Set.univ).support in cofinite,
      3 * R' ^ 2 * ((MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ)) ≤ 1 := by
    have ht := hsum2.tendsto_cofinite_zero.const_mul (3 * R' ^ 2)
    rw [mul_zero] at ht
    exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  filter_upwards
    [hsmall, (MeromorphicOn.divisor_norm_sublevel_finite f R').eventually_cofinite_notMem]
    with ρ hρ_small hρ_far z hz
  have hρpos : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr (divisor_support_ne_zero hf hf0 ρ)
  have hρR : R' < ‖(ρ : ℂ)‖ := lt_of_not_ge hρ_far
  have hzR' : ‖z‖ ≤ R' := (mem_closedBall_zero_iff.mp hz).trans (le_max_left R 0)
  have hw1 : ‖z / (ρ : ℂ)‖ ≤ 1 := by rw [norm_div, div_le_one hρpos]; exact hzR'.trans hρR.le
  have hu : ‖Complex.weierstrassFactor 1 (z / (ρ : ℂ)) - 1‖ ≤
      3 * R' ^ 2 * ‖(ρ : ℂ)‖ ^ (-2 : ℝ) := by
    calc ‖Complex.weierstrassFactor 1 (z / (ρ : ℂ)) - 1‖
        ≤ 3 * ‖z / (ρ : ℂ)‖ ^ 2 :=
          (Complex.norm_weierstrassFactor_sub_one_le 1 hw1).trans
            (by nlinarith [sq_nonneg ‖z / (ρ : ℂ)‖])
      _ = 3 * ‖z‖ ^ 2 * ‖(ρ : ℂ)‖ ^ (-2 : ℝ) := by
          rw [norm_div, div_pow, Real.rpow_neg hρpos.le, Real.rpow_two, div_eq_mul_inv, mul_assoc]
      _ ≤ 3 * R' ^ 2 * ‖(ρ : ℂ)‖ ^ (-2 : ℝ) := by gcongr
  set m : ℕ := (MeromorphicOn.divisor f Set.univ ρ).toNat
  have hum : (m : ℝ) * ‖Complex.weierstrassFactor 1 (z / (ρ : ℂ)) - 1‖ ≤
      3 * R' ^ 2 * ((MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ)) := by
    rw [divisor_toNat_eq_coe hf ρ]
    have hmul := mul_le_mul_of_nonneg_left hu (divisor_univ_pos_of_differentiable hf ρ).le
    linarith
  have hstep := norm_pow_sub_one_le_two_mul (hum.trans hρ_small)
  rw [add_sub_cancel] at hstep
  change ‖Complex.weierstrassFactor 1 (z / (ρ : ℂ)) ^ m - 1‖ ≤ _
  linarith

private theorem hasProdLocallyUniformlyOn_sub {ι : Type*} {g : ι → ℂ → ℂ} {u : ι → ℝ} (R : ℝ)
    (hu : Summable u) (hg_diff : ∀ i : ι, Differentiable ℂ (g i))
    (hbd : ∀ᶠ i : ι in cofinite, ∀ z ∈ closedBall (0 : ℂ) R, ‖g i z - 1‖ ≤ u i) :
    HasProdLocallyUniformlyOn g (fun z ↦ ∏' i : ι, g i z) (ball (0 : ℂ) R) := by
  have hprod := Summable.hasProdLocallyUniformlyOn_one_add isOpen_ball hu
    (hbd.mono fun _ h z hz ↦ h z (ball_subset_closedBall hz))
    (fun i ↦ ((hg_diff i).continuous.sub continuous_const).continuousOn)
  have h1 : (fun i z ↦ 1 + (g i z - 1)) = g := by ext i z; ring
  have h2 : (fun z ↦ ∏' i : ι, (1 + (g i z - 1))) = fun z ↦ ∏' i : ι, g i z := by
    funext z; exact tprod_congr fun i ↦ by ring
  rwa [h1, h2] at hprod

private theorem differentiable_tprod_sub {ι : Type*} {g : ι → ℂ → ℂ}
    (hg_diff : ∀ i : ι, Differentiable ℂ (g i))
    (hloc : ∀ R : ℝ, HasProdLocallyUniformlyOn g (fun z ↦ ∏' i : ι, g i z) (ball (0 : ℂ) R)) :
    Differentiable ℂ (fun z ↦ ∏' i : ι, g i z) := fun z ↦
  ((hloc (‖z‖ + 1)).differentiableOn
    (Eventually.of_forall fun _ ↦ (Differentiable.fun_finsetProd fun i _ ↦
      hg_diff i).differentiableOn) isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds (by simp [mem_ball]))

/-- The genus-one canonical product converges locally uniformly on every open disk `ball 0 R`
when `f 0 ≠ 0` and `∑ m(ρ) ‖ρ‖ ^ (-2) < ∞`. -/
theorem hasProdLocallyUniformlyOn_canonicalProductGenusOne {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (hsum2 : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ))) (R : ℝ) :
    HasProdLocallyUniformlyOn
      (fun (ρ : (MeromorphicOn.divisor f Set.univ).support) (z : ℂ) ↦
        Complex.weierstrassFactor 1 (z / (ρ : ℂ)) ^
          (MeromorphicOn.divisor f Set.univ ρ).toNat)
      (canonicalProductGenusOne f) (ball (0 : ℂ) R) :=
  hasProdLocallyUniformlyOn_sub R (summable_scale_divisor_sq hsum2 R)
    (differentiable_genusOneTerm f) (eventually_norm_genusOneTerm_sub_one_le hf hf0 hsum2 R)

private theorem summable_norm_genusOneTerm_sub_one {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (hsum2 : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ))) (z : ℂ) :
    Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦ ‖genusOneTerm f ρ z - 1‖) := by
  refine (summable_scale_divisor_sq hsum2 ‖z‖).of_norm_bounded_eventually ?_
  filter_upwards [eventually_norm_genusOneTerm_sub_one_le hf hf0 hsum2 ‖z‖] with ρ hρ
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
    hρ z (mem_closedBall_zero_iff.mpr le_rfl)

/-- The genus-one canonical product converges at every `z : ℂ` when `f 0 ≠ 0` and
`∑ m(ρ) ‖ρ‖ ^ (-2) < ∞`. -/
theorem multipliable_canonicalProductGenusOne {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0)
    (hsum2 : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ))) (z : ℂ) :
    Multipliable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      Complex.weierstrassFactor 1 (z / (ρ : ℂ)) ^ (MeromorphicOn.divisor f Set.univ ρ).toNat) := by
  simpa only [add_sub_cancel, genusOneTerm] using
    multipliable_one_add_of_summable (summable_norm_genusOneTerm_sub_one hf hf0 hsum2 z)

/-- The genus-one canonical product is an entire function when `f 0 ≠ 0` and
`∑ m(ρ) ‖ρ‖ ^ (-2) < ∞`. -/
theorem differentiable_canonicalProductGenusOne {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0)
    (hsum2 : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ))) :
    Differentiable ℂ (canonicalProductGenusOne f) :=
  differentiable_tprod_sub (differentiable_genusOneTerm f)
    (hasProdLocallyUniformlyOn_canonicalProductGenusOne hf hf0 hsum2)

private theorem canonicalProductGenusOne_eq_mul_compl {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (hsum2 : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ)))
    (w : (MeromorphicOn.divisor f Set.univ).support) :
    ∃ P_w : ℂ → ℂ, Differentiable ℂ P_w ∧ P_w (w : ℂ) ≠ 0 ∧
      ∀ z : ℂ, canonicalProductGenusOne f z = genusOneTerm f w z * P_w z := by
  classical
  let g : (MeromorphicOn.divisor f Set.univ).support → ℂ → ℂ :=
    fun ρ z ↦ if ρ = w then 1 else genusOneTerm f ρ z
  have hg_diff (ρ : (MeromorphicOn.divisor f Set.univ).support) : Differentiable ℂ (g ρ) := by
    by_cases hρ : ρ = w
    · subst hρ; simp [g]
    · simpa [g, hρ] using differentiable_genusOneTerm f ρ
  have hg_bd (R : ℝ) :
      ∀ᶠ ρ : (MeromorphicOn.divisor f Set.univ).support in cofinite,
        ∀ z ∈ closedBall (0 : ℂ) R, ‖g ρ z - 1‖ ≤
          6 * (max R 0) ^ 2 * (MeromorphicOn.divisor f Set.univ ρ : ℝ) *
            ‖(ρ : ℂ)‖ ^ (-2 : ℝ) := by
    filter_upwards [eventually_norm_genusOneTerm_sub_one_le hf hf0 hsum2 R] with ρ hρ z hz
    by_cases hρw : ρ = w
    · simp only [g, ite_eq_left hρw, sub_self, norm_zero]
      have hm_nn := (divisor_univ_pos_of_differentiable hf ρ).le
      positivity
    · simpa [g, hρw] using hρ z hz
  have hPw_diff : Differentiable ℂ
      (fun z ↦ ∏' ρ : (MeromorphicOn.divisor f Set.univ).support, g ρ z) :=
    differentiable_tprod_sub hg_diff fun R ↦
      hasProdLocallyUniformlyOn_sub R (summable_scale_divisor_sq hsum2 R) hg_diff (hg_bd R)
  have hg_norm_sum (z : ℂ) :
      Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦ ‖g ρ z - 1‖) := by
    refine (summable_scale_divisor_sq hsum2 ‖z‖).of_norm_bounded_eventually ?_
    filter_upwards [hg_bd ‖z‖] with ρ hρ
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      hρ z (mem_closedBall_zero_iff.mpr le_rfl)
  have hPw_ne : (∏' ρ : (MeromorphicOn.divisor f Set.univ).support, g ρ (w : ℂ)) ≠ 0 := by
    have hne_all (ρ : (MeromorphicOn.divisor f Set.univ).support) :
        1 + (g ρ (w : ℂ) - 1) ≠ 0 := by
      rw [add_sub_cancel]
      by_cases hρw : ρ = w
      · simp [g, hρw]
      · simp only [g, ite_eq_right hρw, genusOneTerm]
        refine pow_ne_zero _ ((Complex.weierstrassFactor_eq_zero_iff 1).not.mpr fun hdiv ↦ ?_)
        have hρ0 := divisor_support_ne_zero hf hf0 ρ
        exact hρw (Subtype.ext ((div_eq_one_iff_eq hρ0).mp hdiv).symm)
    simpa only [add_sub_cancel] using
      tprod_one_add_ne_zero_of_summable hne_all (hg_norm_sum (w : ℂ))
  refine ⟨fun z ↦ ∏' ρ : (MeromorphicOn.divisor f Set.univ).support, g ρ z,
    hPw_diff, hPw_ne, fun z ↦ ?_⟩
  have hm_upd : Multipliable
      (Function.update
        (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦ genusOneTerm f ρ z) w 1) := by
    have heq : Function.update
        (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦ genusOneTerm f ρ z) w 1 =
        fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦ 1 + (g ρ z - 1) := by
      funext ρ; by_cases hρw : ρ = w <;> simp [Function.update, g, hρw]
    rw [heq]
    exact multipliable_one_add_of_summable (hg_norm_sum z)
  exact Multipliable.tprod_eq_mul_tprod_ite' w hm_upd

/-- The genus-one canonical product does not vanish away from the zeros of `f`. -/
theorem canonicalProductGenusOne_ne_zero_of_ne_zero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (hsum2 : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ)))
    {z : ℂ} (hz : f z ≠ 0) : canonicalProductGenusOne f z ≠ 0 := by
  have hne_all (ρ : (MeromorphicOn.divisor f Set.univ).support) :
      1 + (genusOneTerm f ρ z - 1) ≠ 0 := by
    rw [add_sub_cancel, genusOneTerm]
    refine pow_ne_zero _ ((Complex.weierstrassFactor_eq_zero_iff 1).not.mpr fun hdiv ↦ ?_)
    have hzρ : z = (ρ : ℂ) := (div_eq_one_iff_eq (divisor_support_ne_zero hf hf0 ρ)).mp hdiv
    exact ρ.property (hzρ ▸ divisor_eq_zero_of_ne_zero hf hz)
  simpa only [canonicalProductGenusOne_def, genusOneTerm, add_sub_cancel] using
    tprod_one_add_ne_zero_of_summable hne_all (summable_norm_genusOneTerm_sub_one hf hf0 hsum2 z)

/-- At every `z : ℂ`, the analytic order of vanishing of `canonicalProductGenusOne f` equals
`analyticOrderNatAt f z`. -/
theorem analyticOrderNatAt_canonicalProductGenusOne {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (hsum2 : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ)))
    (z : ℂ) :
    analyticOrderNatAt (canonicalProductGenusOne f) z = analyticOrderNatAt f z := by
  have hP_diff := differentiable_canonicalProductGenusOne hf hf0 hsum2
  have han : AnalyticOnNhd ℂ f Set.univ := fun w _ ↦ hf.analyticAt w
  by_cases hz : z ∈ (MeromorphicOn.divisor f Set.univ).support
  · set w : (MeromorphicOn.divisor f Set.univ).support := ⟨z, hz⟩
    obtain ⟨P_w, hPw_diff, hPw_ne, hfac⟩ := canonicalProductGenusOne_eq_mul_compl hf hf0 hsum2 w
    have hw0 : (w : ℂ) ≠ 0 := divisor_support_ne_zero hf hf0 w
    have hlin : AnalyticAt ℂ (fun ζ : ℂ ↦ ζ / (w : ℂ)) (w : ℂ) := by fun_prop
    have hwf_ord :
        analyticOrderAt (fun ζ : ℂ ↦ Complex.weierstrassFactor 1 (ζ / (w : ℂ))) (w : ℂ) = 1 := by
      have hcomp := analyticOrderAt_comp_of_deriv_ne_zero (f := Complex.weierstrassFactor 1)
        (g := fun ζ : ℂ ↦ ζ / (w : ℂ)) hlin
        (by rw [deriv_div_const, deriv_id'']; exact one_div_ne_zero hw0)
      rwa [div_self hw0, Complex.analyticOrderAt_weierstrassFactor_one 1] at hcomp
    set m : ℕ := (MeromorphicOn.divisor f Set.univ w).toNat
    have hcf_ord : analyticOrderAt (genusOneTerm f w) (w : ℂ) = (m : ENat) := by
      have hcf_eq : genusOneTerm f w =
          (fun ζ : ℂ ↦ Complex.weierstrassFactor 1 (ζ / (w : ℂ))) ^ m := rfl
      rw [hcf_eq,
        analyticOrderAt_pow (f := fun ζ : ℂ ↦ Complex.weierstrassFactor 1 (ζ / (w : ℂ)))
          ((Complex.analyticAt_weierstrassFactor 1 _).comp hlin) m,
        hwf_ord, nsmul_eq_mul, mul_one]
    have htot : analyticOrderAt (canonicalProductGenusOne f) (w : ℂ) = (m : ENat) := by
      rw [show canonicalProductGenusOne f = genusOneTerm f w * P_w from funext hfac,
        analyticOrderAt_mul ((differentiable_genusOneTerm f w).analyticAt (w : ℂ))
          (hPw_diff.analyticAt (w : ℂ)), hcf_ord,
        (hPw_diff.analyticAt (w : ℂ)).analyticOrderAt_eq_zero.mpr hPw_ne, add_zero]
    have hm_eq : m = analyticOrderNatAt f z := by
      dsimp [m, w]
      rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn (hf.analyticAt z)
        (mem_univ z), Int.toNat_natCast]
    change analyticOrderNatAt (canonicalProductGenusOne f) (w : ℂ) = analyticOrderNatAt f z
    rw [analyticOrderNatAt, htot, ENat.toNat_natCast, hm_eq]
  · have hfz : f z ≠ 0 := fun h0 ↦ hz (mem_divisor_support_of_eq_zero hf hf0 h0)
    have hPz := canonicalProductGenusOne_ne_zero_of_ne_zero hf hf0 hsum2 hfz
    rw [analyticOrderNatAt, (hP_diff.analyticAt z).analyticOrderAt_eq_zero.mpr hPz,
      analyticOrderNatAt, (hf.analyticAt z).analyticOrderAt_eq_zero.mpr hfz]

private theorem norm_weierstrassFactorOne_le_exp_rpow_of_le_two {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (w : ℂ) : ‖Complex.weierstrassFactor 1 w‖ ≤ Real.exp (3 * ‖w‖ ^ r) := by
  rcases le_or_gt ‖w‖ 1 with hw | hw
  · refine (Complex.norm_weierstrassFactor_le_exp 1 w).trans (Real.exp_le_exp.mpr ?_)
    have hexp : ((1 : ℕ) + 1 : ℝ) * ‖w‖ ^ (1 + 1) = 2 * ‖w‖ ^ 2 := by norm_num
    rw [hexp]
    refine mul_le_mul (by norm_num) ?_ (by positivity) (by positivity)
    rcases eq_or_ne w 0 with rfl | hw0
    · simp [show r ≠ 0 by linarith]
    · rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hw0) hw hr2
  · refine (Complex.norm_weierstrassFactor_one_le_exp w).trans (Real.exp_le_exp.mpr ?_)
    have hpow : ‖w‖ ≤ ‖w‖ ^ r := by simpa using Real.rpow_le_rpow_of_exponent_le hw.le hr1
    linarith [norm_nonneg w]

private theorem norm_div_rpow (z w : ℂ) (r : ℝ) : ‖z / w‖ ^ r = ‖z‖ ^ r * ‖w‖ ^ (-r) := by
  rw [norm_div, div_eq_mul_inv, Real.mul_rpow (norm_nonneg z) (inv_nonneg.mpr (norm_nonneg w)),
    Real.inv_rpow (norm_nonneg w), Real.rpow_neg (norm_nonneg w)]

/-- If the divisor-weighted reciprocal `r`-powers converge for some `r ∈ [1, 2]`, then
`canonicalProductGenusOne f` has growth order at most `r`. -/
theorem orderLE_canonicalProductGenusOne {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hsum : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))) :
    TauCeti.OrderLE (canonicalProductGenusOne f) r := by
  have hsum2 := summable_divisor_of_le hf hr2 hsum
  set M : ℝ := ∑' ρ : (MeromorphicOn.divisor f Set.univ).support,
    (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)
  have hbound (z : ℂ) : ‖canonicalProductGenusOne f z‖ ≤ Real.exp ((3 * M) * ‖z‖ ^ r) := by
    have hprod_norm :
        Tendsto (fun s : Finset (MeromorphicOn.divisor f Set.univ).support ↦
            ∏ ρ ∈ s, ‖genusOneTerm f ρ z‖)
          (SummationFilter.unconditional (MeromorphicOn.divisor f Set.univ).support).filter
          (𝓝 ‖canonicalProductGenusOne f z‖) := by
      rw [canonicalProductGenusOne_def]
      exact ((multipliable_canonicalProductGenusOne hf hf0 hsum2 z).hasProd.norm).congr
        fun _ ↦ by simp [genusOneTerm]
    refine le_of_tendsto hprod_norm (Eventually.of_forall fun s ↦ ?_)
    have hterm (ρ : (MeromorphicOn.divisor f Set.univ).support) :
        ‖genusOneTerm f ρ z‖ ≤ Real.exp (3 * ‖z‖ ^ r *
          ((MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))) := by
      simp only [genusOneTerm, norm_pow]
      calc ‖Complex.weierstrassFactor 1 (z / (ρ : ℂ))‖ ^
              (MeromorphicOn.divisor f Set.univ ρ).toNat
          ≤ (Real.exp (3 * ‖z / (ρ : ℂ)‖ ^ r)) ^ (MeromorphicOn.divisor f Set.univ ρ).toNat :=
            pow_le_pow_left₀ (norm_nonneg _)
              (norm_weierstrassFactorOne_le_exp_rpow_of_le_two hr1 hr2 (z / (ρ : ℂ))) _
        _ = Real.exp (3 * ‖z‖ ^ r *
              ((MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))) := by
            rw [← Real.exp_natCast_mul, norm_div_rpow, divisor_toNat_eq_coe hf ρ]; congr 1; ring
    calc ∏ ρ ∈ s, ‖genusOneTerm f ρ z‖
        ≤ ∏ ρ ∈ s, Real.exp (3 * ‖z‖ ^ r *
            ((MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun ρ _ ↦ hterm ρ)
      _ = Real.exp (3 * ‖z‖ ^ r * ∑ ρ ∈ s,
            ((MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))) := by
          rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp ((3 * M) * ‖z‖ ^ r) := by
          rw [show (3 * M) * ‖z‖ ^ r = 3 * ‖z‖ ^ r * M by ring]
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (hsum.sum_le_tsum s fun ρ _ ↦ mul_nonneg (divisor_univ_pos_of_differentiable hf ρ).le
              (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity))
  rw [TauCeti.orderLE_def]
  intro A' hA'
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_)).trans
    (TauCeti.isBigO_exp_mul_norm_rpow (3 * M) hA')
  simpa only [one_mul, Real.norm_eq_abs, Real.abs_exp] using hbound z

private theorem exp_neg_six_mul_sq_le_norm_weierstrassFactorOne {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    Real.exp (-6 * ‖w‖ ^ 2) ≤ ‖Complex.weierstrassFactor 1 w‖ := by
  have hsub : ‖Complex.weierstrassFactor 1 w - 1‖ ≤ ‖w‖ ^ 2 :=
    Complex.norm_weierstrassFactor_sub_one_le 1 (hw.trans (by norm_num))
  have htri := norm_sub_norm_le (1 : ℂ) (Complex.weierstrassFactor 1 w)
  rw [norm_one, norm_sub_rev] at htri
  have hpos : 0 < 1 + 6 * ‖w‖ ^ 2 := by positivity
  have hinv : Real.exp (-6 * ‖w‖ ^ 2) ≤ (1 + 6 * ‖w‖ ^ 2)⁻¹ := by
    rw [show -6 * ‖w‖ ^ 2 = -(6 * ‖w‖ ^ 2) by ring, Real.exp_neg]
    exact inv_anti₀ hpos (by simpa [add_comm] using Real.add_one_le_exp (6 * ‖w‖ ^ 2))
  have hsq : ‖w‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg w]
  have h1 : (1 + 6 * ‖w‖ ^ 2)⁻¹ ≤ 1 - 3 * ‖w‖ ^ 2 :=
    (inv_le_iff_one_le_mul₀' hpos).mpr (by nlinarith [sq_nonneg ‖w‖])
  linarith [sq_nonneg ‖w‖]

private theorem log_le_rpow_div_pos {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at hlog; rw [le_div_iff₀ hδ]; linarith

/-- **Dupuy--Levin minimum-modulus estimate for genus-one canonical products.**
Given entire `f` with `f 0 ≠ 0` and `Summable (fun ρ ↦ m(ρ) * ‖ρ‖ ^ (-r))` for some `1 ≤ r ≤ 2`,
for every `r' > r`, there exist constants `c > 0` and `C > 0` such that for all `z : ℂ` outside
the union of excluded disks `⋃ ρ, Metric.ball (ρ : ℂ) (‖(ρ : ℂ)‖ ^ (-r))`,
`c * Real.exp (-C * ‖z‖ ^ r') ≤ ‖canonicalProductGenusOne f z‖`. -/
theorem exists_norm_canonicalProductGenusOne_ge_exp_neg_rpow {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0) {r r' : ℝ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hrr' : r < r')
    (hsum : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))) :
    ∃ c > 0, ∃ C > 0, ∀ z : ℂ,
      (∀ ρ : (MeromorphicOn.divisor f Set.univ).support,
        z ∉ Metric.ball (ρ : ℂ) (‖(ρ : ℂ)‖ ^ (-r))) →
      c * Real.exp (-C * ‖z‖ ^ r') ≤ ‖canonicalProductGenusOne f z‖ := by
  classical
  set S := (MeromorphicOn.divisor f Set.univ).support
  have hsum2 := summable_divisor_of_le hf hr2 hsum
  have hP_diff := differentiable_canonicalProductGenusOne hf hf0 hsum2
  set M_r : ℝ := ∑' ρ : S, (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)
  have hMr_nn : 0 ≤ M_r := tsum_nonneg fun ρ ↦
    mul_nonneg (divisor_univ_pos_of_differentiable hf ρ).le (Real.rpow_nonneg (norm_nonneg _) _)
  have hsum_nonneg (ρ : S) :
      0 ≤ (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r) :=
    mul_nonneg (divisor_univ_pos_of_differentiable hf ρ).le (Real.rpow_nonneg (norm_nonneg _) _)
  set δ : ℝ := (r' - r) / (r + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hrr') (by linarith)
  set A_log : ℝ := 4 ^ (r + 1)
  have hA_pos : 0 < A_log := by positivity
  set C₁ : ℝ := 6 * M_r
  set C₂ : ℝ := 4 ^ (r - 1) * M_r
  set C₃ : ℝ := 4 ^ r * M_r * (A_log ^ δ / δ)
  set C : ℝ := C₁ + C₂ + C₃ + 1
  have hC_pos : 0 < C := by positivity
  set U : Set ℂ := ⋃ ρ : S, Metric.ball (ρ : ℂ) (‖(ρ : ℂ)‖ ^ (-r))
  set K : Set ℂ := closedBall (0 : ℂ) 1 \ U
  have hK_cpct : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) 1).diff (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)
  have hP_pos_on_K : ∀ z ∈ K, 0 < ‖canonicalProductGenusOne f z‖ := by
    intro z ⟨_, hzU⟩
    refine norm_pos_iff.mpr (canonicalProductGenusOne_ne_zero_of_ne_zero hf hf0 hsum2 fun hfz ↦ ?_)
    have hzS : z ∈ S := mem_divisor_support_of_eq_zero hf hf0 hfz
    refine hzU (Set.mem_iUnion.mpr ⟨⟨z, hzS⟩, ?_⟩)
    have hρpos : 0 < ‖z‖ := norm_pos_iff.mpr (fun h0 ↦ hf0 (h0 ▸ hfz))
    simp [Metric.mem_ball, Real.rpow_pos_of_pos hρpos (-r)]
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ : ∃ c₀ > 0, ∀ z ∈ K, c₀ ≤ ‖canonicalProductGenusOne f z‖ := by
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀K, hz₀min⟩ := hK_cpct.exists_isMinOn hKne hP_diff.continuous.norm.continuousOn
      exact ⟨‖canonicalProductGenusOne f z₀‖, hP_pos_on_K z₀ hz₀K, fun z hz ↦ hz₀min hz⟩
    · exact ⟨1, zero_lt_one, fun z hz ↦ by simp [Set.not_nonempty_iff_eq_empty.mp hKne] at hz⟩
  refine ⟨min c₀ 1, lt_min hc₀_pos zero_lt_one, C, hC_pos, fun z hz_avoid ↦ ?_⟩
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · have hzK : z ∈ K := ⟨mem_closedBall_zero_iff.mpr hz1, fun hzU ↦
      let ⟨ρ, hρ⟩ := Set.mem_iUnion.mp hzU; hz_avoid ρ hρ⟩
    have hexp_le : Real.exp (-C * ‖z‖ ^ r') ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [Real.rpow_nonneg (norm_nonneg z) r']
    calc min c₀ 1 * Real.exp (-C * ‖z‖ ^ r')
        ≤ c₀ * 1 := mul_le_mul (min_le_left _ _) hexp_le (Real.exp_pos _).le hc₀_pos.le
      _ ≤ ‖canonicalProductGenusOne f z‖ := by simpa using hc₀_le z hzK
  · have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz1
    have hfin_in := MeromorphicOn.divisor_norm_sublevel_finite f (4 * ‖z‖)
    set S_in : Finset S := hfin_in.toFinset
    have hSin_mem {ρ : S} : ρ ∈ S_in ↔ ‖(ρ : ℂ)‖ ≤ 4 * ‖z‖ := hfin_in.mem_toFinset
    have hmult_out :
        Multipliable ((fun ρ : S ↦ genusOneTerm f ρ z) ∘ (↑) : ↥(S_in : Set S)ᶜ → ℂ) := by
      have hsub := (summable_norm_genusOneTerm_sub_one hf hf0 hsum2 z).subtype (· ∈ (S_in : Set S)ᶜ)
      simpa only [Function.comp_def, add_sub_cancel] using multipliable_one_add_of_summable hsub
    have hsplit : canonicalProductGenusOne f z =
        (∏ ρ ∈ S_in, genusOneTerm f ρ z) * (∏' ρ : ↥(S_in : Set S)ᶜ, genusOneTerm f ρ z) := by
      have h := Multipliable.tprod_mul_tprod_compl (s := (S_in : Set S))
        Multipliable.of_finite hmult_out
      rw [S_in.tprod_subtype' (fun ρ ↦ genusOneTerm f ρ z)] at h
      simpa only [canonicalProductGenusOne_def, genusOneTerm] using h.symm
    have hout : Real.exp (-C₁ * ‖z‖ ^ r) ≤ ‖∏' ρ : ↥(S_in : Set S)ᶜ, genusOneTerm f ρ z‖ := by
      have hprod_norm :
          Tendsto (fun t : Finset ↥(S_in : Set S)ᶜ ↦ ∏ ρ ∈ t, ‖genusOneTerm f ρ z‖)
            (SummationFilter.unconditional ↥(S_in : Set S)ᶜ).filter
            (𝓝 ‖∏' ρ : ↥(S_in : Set S)ᶜ, genusOneTerm f ρ z‖) :=
        (hmult_out.hasProd.norm).congr fun t ↦ by simp
      refine ge_of_tendsto hprod_norm (Eventually.of_forall fun t ↦ ?_)
      have hterm (ρ : ↥(S_in : Set S)ᶜ) :
          Real.exp (-6 * ‖z‖ ^ r *
            ((MeromorphicOn.divisor f Set.univ (ρ : S) : ℝ) * ‖((ρ : S) : ℂ)‖ ^ (-r))) ≤
            ‖genusOneTerm f (ρ : S) z‖ := by
        have hρ_gt : 4 * ‖z‖ < ‖((ρ : S) : ℂ)‖ :=
          lt_of_not_ge (fun hle ↦ ρ.property (hSin_mem.mpr hle))
        have hρpos : 0 < ‖((ρ : S) : ℂ)‖ := by linarith
        have hw14 : ‖z / ((ρ : S) : ℂ)‖ ≤ 1 / 4 := by
          rw [norm_div, div_le_div_iff₀ hρpos (by norm_num : (0 : ℝ) < 4)]; linarith
        have hwpos : 0 < ‖z / ((ρ : S) : ℂ)‖ := by rw [norm_div]; exact div_pos hz_pos hρpos
        have hrpow_le : ‖z / ((ρ : S) : ℂ)‖ ^ 2 ≤ ‖z / ((ρ : S) : ℂ)‖ ^ r := by
          rw [← Real.rpow_two]
          exact Real.rpow_le_rpow_of_exponent_ge hwpos (hw14.trans (by norm_num)) hr2
        have hwf : Real.exp (-6 * (‖z‖ ^ r * ‖((ρ : S) : ℂ)‖ ^ (-r))) ≤
            ‖Complex.weierstrassFactor 1 (z / ((ρ : S) : ℂ))‖ :=
          (Real.exp_le_exp.mpr (by rw [← norm_div_rpow]; linarith)).trans
            (exp_neg_six_mul_sq_le_norm_weierstrassFactorOne hw14)
        simp only [genusOneTerm, norm_pow]
        calc Real.exp (-6 * ‖z‖ ^ r *
                ((MeromorphicOn.divisor f Set.univ (ρ : S) : ℝ) * ‖((ρ : S) : ℂ)‖ ^ (-r)))
            = (Real.exp (-6 * (‖z‖ ^ r * ‖((ρ : S) : ℂ)‖ ^ (-r)))) ^
                (MeromorphicOn.divisor f Set.univ (ρ : S)).toNat := by
              rw [← Real.exp_natCast_mul, divisor_toNat_eq_coe hf (ρ : S)]; congr 1; ring
          _ ≤ ‖Complex.weierstrassFactor 1 (z / ((ρ : S) : ℂ))‖ ^
                (MeromorphicOn.divisor f Set.univ (ρ : S)).toNat :=
              pow_le_pow_left₀ (Real.exp_nonneg _) hwf _
      have hsum_le : ∑ ρ ∈ t, (MeromorphicOn.divisor f Set.univ (ρ : S) : ℝ) *
            ‖((ρ : S) : ℂ)‖ ^ (-r) ≤ M_r := by
        simpa [Finset.sum_map] using
          hsum.sum_le_tsum (t.map (Function.Embedding.subtype _)) fun ρ _ ↦ hsum_nonneg ρ
      calc Real.exp (-C₁ * ‖z‖ ^ r)
          ≤ Real.exp (-6 * ‖z‖ ^ r * ∑ ρ ∈ t,
              (MeromorphicOn.divisor f Set.univ (ρ : S) : ℝ) * ‖((ρ : S) : ℂ)‖ ^ (-r)) := by
            refine Real.exp_le_exp.mpr ?_
            have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 6 * ‖z‖ ^ r)
            dsimp [C₁]; linarith
        _ = ∏ ρ ∈ t, Real.exp (-6 * ‖z‖ ^ r *
              ((MeromorphicOn.divisor f Set.univ (ρ : S) : ℝ) * ‖((ρ : S) : ℂ)‖ ^ (-r))) := by
            rw [Finset.mul_sum, Real.exp_sum]
        _ ≤ ∏ ρ ∈ t, ‖genusOneTerm f (ρ : S) z‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Real.exp_nonneg _) (fun ρ _ ↦ hterm ρ)
    have hSin_m_le : ∑ ρ ∈ S_in, (MeromorphicOn.divisor f Set.univ ρ : ℝ) ≤
        4 ^ r * M_r * ‖z‖ ^ r := by
      have hterm (ρ : S) (hρ : ρ ∈ S_in) : (MeromorphicOn.divisor f Set.univ ρ : ℝ) ≤
          (4 * ‖z‖) ^ r * ((MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)) := by
        have hρpos : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr (divisor_support_ne_zero hf hf0 ρ)
        have h1 : 1 ≤ (4 * ‖z‖) ^ r * ‖(ρ : ℂ)‖ ^ (-r) := by
          rw [Real.rpow_neg hρpos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hρpos r)]
          exact Real.rpow_le_rpow hρpos.le (hSin_mem.mp hρ) (by linarith)
        linarith [mul_le_mul_of_nonneg_left h1 (divisor_univ_pos_of_differentiable hf ρ).le]
      calc ∑ ρ ∈ S_in, (MeromorphicOn.divisor f Set.univ ρ : ℝ)
          ≤ (4 * ‖z‖) ^ r * ∑ ρ ∈ S_in,
              (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ (4 * ‖z‖) ^ r * M_r := mul_le_mul_of_nonneg_left
              (hsum.sum_le_tsum S_in fun ρ _ ↦ hsum_nonneg ρ) (by positivity)
        _ = 4 ^ r * M_r * ‖z‖ ^ r := by rw [Real.mul_rpow (by norm_num) hz_pos.le]; ring
    have hlog_bound : Real.log (A_log * ‖z‖ ^ (r + 1)) ≤ (A_log ^ δ / δ) * ‖z‖ ^ (r' - r) := by
      have h1 := log_le_rpow_div_pos (by positivity : 0 < A_log * ‖z‖ ^ (r + 1)) hδ
      have hpow : (A_log * ‖z‖ ^ (r + 1)) ^ δ = A_log ^ δ * ‖z‖ ^ (r' - r) := by
        rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hz_pos.le _), ← Real.rpow_mul hz_pos.le,
          show (r + 1) * δ = r' - r from mul_div_cancel₀ (r' - r) (by linarith)]
      rwa [hpow, mul_div_right_comm] at h1
    have hterm_in (ρ : S) (hρ : ρ ∈ S_in) :
        Real.exp (-((MeromorphicOn.divisor f Set.univ ρ : ℝ) *
          (4 ^ (r - 1) * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r) + Real.log (A_log * ‖z‖ ^ (r + 1))))) ≤
          ‖genusOneTerm f ρ z‖ := by
      have hρ_le := hSin_mem.mp hρ
      have hρ0 : (ρ : ℂ) ≠ 0 := divisor_support_ne_zero hf hf0 ρ
      have hρpos : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr hρ0
      have hdist : ‖(ρ : ℂ)‖ ^ (-r) ≤ ‖z - (ρ : ℂ)‖ := by
        have hout_ball := hz_avoid ρ; rwa [Metric.mem_ball, dist_eq_norm, not_lt] at hout_ball
      have h1sub : (A_log * ‖z‖ ^ (r + 1))⁻¹ ≤ ‖1 - z / (ρ : ℂ)‖ := by
        rw [show (1 : ℂ) - z / (ρ : ℂ) = -(z - (ρ : ℂ)) / (ρ : ℂ) by field_simp [hρ0]; ring,
          norm_div, norm_neg]
        calc (A_log * ‖z‖ ^ (r + 1))⁻¹
            = (4 * ‖z‖) ^ (-(r + 1)) := by
              dsimp [A_log]
              rw [← Real.mul_rpow (by norm_num) hz_pos.le, Real.rpow_neg (by positivity)]
          _ ≤ ‖(ρ : ℂ)‖ ^ (-(r + 1)) := Real.rpow_le_rpow_of_nonpos hρpos hρ_le (by linarith)
          _ = ‖(ρ : ℂ)‖ ^ (-r) / ‖(ρ : ℂ)‖ := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hρpos]; congr 1; ring
          _ ≤ ‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ := div_le_div_of_nonneg_right hdist hρpos.le
      have hexp_ge : Real.exp (-(4 ^ (r - 1) * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r))) ≤
          Real.exp (z / (ρ : ℂ)).re := by
        refine Real.exp_le_exp.mpr ?_
        have hre := neg_le_of_abs_le (Complex.abs_re_le_norm (z / (ρ : ℂ)))
        have hpow1 : 1 ≤ (4 * ‖z‖ / ‖(ρ : ℂ)‖) ^ (r - 1) :=
          Real.one_le_rpow ((one_le_div hρpos).mpr hρ_le) (by linarith)
        have hnorm_le : ‖z / (ρ : ℂ)‖ ≤ 4 ^ (r - 1) * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r) := by
          have hfac : (4 * ‖z‖ / ‖(ρ : ℂ)‖) ^ (r - 1) =
              4 ^ (r - 1) * (‖z‖ ^ (r - 1) * ‖(ρ : ℂ)‖ ^ (-(r - 1))) := by
            rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity), ← norm_div,
              norm_div_rpow]
          rw [norm_div]
          calc ‖z‖ / ‖(ρ : ℂ)‖
              ≤ (‖z‖ / ‖(ρ : ℂ)‖) * (4 * ‖z‖ / ‖(ρ : ℂ)‖) ^ (r - 1) :=
                le_mul_of_one_le_right (by positivity) hpow1
            _ = 4 ^ (r - 1) * (‖z‖ * ‖z‖ ^ (r - 1)) *
                  (‖(ρ : ℂ)‖⁻¹ * ‖(ρ : ℂ)‖ ^ (-(r - 1))) := by
                rw [hfac, div_eq_mul_inv]; ring
            _ = 4 ^ (r - 1) * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r) := by
                rw [mul_comm ‖z‖, ← Real.rpow_add_one hz_pos.ne', ← Real.rpow_neg_one,
                  ← Real.rpow_add hρpos, show r - 1 + 1 = r by ring,
                  show (-1 : ℝ) + -(r - 1) = -r by ring]
        linarith
      have hwf : Real.exp (-(4 ^ (r - 1) * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r) +
            Real.log (A_log * ‖z‖ ^ (r + 1)))) ≤
          ‖Complex.weierstrassFactor 1 (z / (ρ : ℂ))‖ := by
        rw [Complex.weierstrassFactor_one_left, norm_mul, Complex.norm_exp,
          show -(4 ^ (r - 1) * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r) + Real.log (A_log * ‖z‖ ^ (r + 1))) =
            -Real.log (A_log * ‖z‖ ^ (r + 1)) + -(4 ^ (r - 1) * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r)) by
              ring,
          Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
        exact mul_le_mul h1sub hexp_ge (Real.exp_pos _).le (norm_nonneg _)
      simp only [genusOneTerm, norm_pow]
      calc Real.exp (-((MeromorphicOn.divisor f Set.univ ρ : ℝ) *
              (4 ^ (r - 1) * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r) + Real.log (A_log * ‖z‖ ^ (r + 1)))))
          = (Real.exp (-(4 ^ (r - 1) * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r) +
              Real.log (A_log * ‖z‖ ^ (r + 1))))) ^
              (MeromorphicOn.divisor f Set.univ ρ).toNat := by
            rw [← Real.exp_natCast_mul, divisor_toNat_eq_coe hf ρ]; congr 1; ring
        _ ≤ ‖Complex.weierstrassFactor 1 (z / (ρ : ℂ))‖ ^
              (MeromorphicOn.divisor f Set.univ ρ).toNat :=
            pow_le_pow_left₀ (Real.exp_nonneg _) hwf _
    have hlog_ge0 : 0 ≤ Real.log (A_log * ‖z‖ ^ (r + 1)) := Real.log_nonneg <|
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by linarith))
        (Real.one_le_rpow hz1.le (by linarith))
    have hprod_log : (∑ ρ ∈ S_in, (MeromorphicOn.divisor f Set.univ ρ : ℝ)) *
          Real.log (A_log * ‖z‖ ^ (r + 1)) ≤ C₃ * ‖z‖ ^ r' := by
      have hzr : ‖z‖ ^ r * ‖z‖ ^ (r' - r) = ‖z‖ ^ r' := by
        rw [← Real.rpow_add hz_pos, add_sub_cancel]
      calc (∑ ρ ∈ S_in, (MeromorphicOn.divisor f Set.univ ρ : ℝ)) *
              Real.log (A_log * ‖z‖ ^ (r + 1))
          ≤ (4 ^ r * M_r * ‖z‖ ^ r) * ((A_log ^ δ / δ) * ‖z‖ ^ (r' - r)) :=
            mul_le_mul hSin_m_le hlog_bound hlog_ge0 (by positivity)
        _ = C₃ * ‖z‖ ^ r' := by rw [← hzr]; dsimp [C₃]; ring
    have hin : Real.exp (-(C₂ * ‖z‖ ^ r + C₃ * ‖z‖ ^ r')) ≤
        ∏ ρ ∈ S_in, ‖genusOneTerm f ρ z‖ := by
      have hsum_in_r : ∑ ρ ∈ S_in,
          (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r) ≤ M_r :=
        hsum.sum_le_tsum S_in fun ρ _ ↦ hsum_nonneg ρ
      calc Real.exp (-(C₂ * ‖z‖ ^ r + C₃ * ‖z‖ ^ r'))
          ≤ Real.exp (-(4 ^ (r - 1) * ‖z‖ ^ r *
                (∑ ρ ∈ S_in,
                  (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)) +
              (∑ ρ ∈ S_in, (MeromorphicOn.divisor f Set.univ ρ : ℝ)) *
                Real.log (A_log * ‖z‖ ^ (r + 1)))) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 := mul_le_mul_of_nonneg_left hsum_in_r
              (by positivity : 0 ≤ 4 ^ (r - 1) * ‖z‖ ^ r)
            dsimp [C₂]; linarith
        _ = ∏ ρ ∈ S_in, Real.exp (-((MeromorphicOn.divisor f Set.univ ρ : ℝ) *
              (4 ^ (r - 1) * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r) + Real.log (A_log * ‖z‖ ^ (r + 1))))) := by
            rw [← Real.exp_sum]; congr 1
            rw [Finset.sum_neg_distrib, neg_inj, Finset.mul_sum, Finset.sum_mul,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun ρ _ ↦ by ring
        _ ≤ ∏ ρ ∈ S_in, ‖genusOneTerm f ρ z‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Real.exp_nonneg _) hterm_in
    have hzr_le : ‖z‖ ^ r ≤ ‖z‖ ^ r' := Real.rpow_le_rpow_of_exponent_le hz1.le hrr'.le
    rw [hsplit, norm_mul, norm_prod]
    calc min c₀ 1 * Real.exp (-C * ‖z‖ ^ r')
        ≤ Real.exp (-C * ‖z‖ ^ r') := mul_le_of_le_one_left (Real.exp_pos _).le (min_le_right _ _)
      _ ≤ Real.exp (-(C₂ * ‖z‖ ^ r + C₃ * ‖z‖ ^ r')) * Real.exp (-C₁ * ‖z‖ ^ r) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 := mul_le_mul_of_nonneg_left hzr_le (by positivity : 0 ≤ C₁)
          have h2 := mul_le_mul_of_nonneg_left hzr_le (by positivity : 0 ≤ C₂)
          have h3 := Real.rpow_nonneg (norm_nonneg z) r'
          dsimp [C]; linarith
      _ ≤ (∏ ρ ∈ S_in, ‖genusOneTerm f ρ z‖) *
            ‖∏' ρ : ↥(S_in : Set S)ᶜ, genusOneTerm f ρ z‖ :=
          mul_le_mul hin hout (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-! ### 4. Hadamard factorization for order at most two and characteristic functions -/

private theorem exists_real_avoiding_balls_of_summable {ι : Type*}
    (c : ι → ℂ) (ε : ι → ℝ) (hε : Summable ε) (R₀ : ℝ) :
    ∃ R : ℝ, max R₀ 0 ≤ R ∧
      R ≤ max R₀ 0 + (2 * (∑' i : ι, max (ε i) 0) + 1) ∧
      ∀ (i : ι) (z : ℂ), ‖z‖ = R → z ∉ Metric.ball (c i) (ε i) := by
  have : Countable ε.support := hε.countable_support
  have hsum_max : Summable (fun i : ι ↦ max (ε i) 0) :=
    hε.norm.of_nonneg_of_le (fun _ ↦ le_max_right _ _) fun i ↦
      max_le (le_abs_self _) (abs_nonneg _)
  set M : ℝ := ∑' i : ι, max (ε i) 0
  have hM_nn : 0 ≤ M := tsum_nonneg fun _ ↦ le_max_right _ _
  set L : ℝ := 2 * M + 1
  have hL_pos : 0 < L := by positivity
  set R₁ : ℝ := max R₀ 0
  have hmeas : ¬ (Set.Icc R₁ (R₁ + L) ⊆
      ⋃ i : ε.support, Set.Ioo (‖c i‖ - max (ε i) 0) (‖c i‖ + max (ε i) 0)) := by
    intro hsub
    have hvol := MeasureTheory.measure_mono (μ := volume) hsub
    rw [Real.volume_Icc, add_sub_cancel_left] at hvol
    have hunion : volume (⋃ i : ε.support, Set.Ioo (‖c i‖ - max (ε i) 0) (‖c i‖ + max (ε i) 0)) ≤
        ∑' i : ε.support, ENNReal.ofReal (2 * max (ε i) 0) := by
      refine (measure_iUnion_le _).trans (tsum_le_tsum fun i ↦ ?_)
      rw [Real.volume_Ioo]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    have htsum_eq :
        ∑' i : ε.support, ENNReal.ofReal (2 * max (ε i) 0) = ENNReal.ofReal (2 * M) := by
      have hsum_pos : Summable (fun i : ι ↦ 2 * max (ε i) 0) := hsum_max.mul_left 2
      have hsup : ∑' i : ε.support, (2 * max (ε (i : ι)) 0) = ∑' i : ι, (2 * max (ε i) 0) := by
        refine tsum_subtype_eq_of_support_subset (f := fun i ↦ 2 * max (ε i) 0) (s := ε.support)
          fun i hi ↦ ?_
        by_contra hi0
        rw [Function.mem_support, not_not] at hi0
        exact hi (by simp [hi0])
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg zero_le_two (le_max_right _ _))
          (hsum_pos.subtype (· ∈ ε.support)), hsup, tsum_mul_left]
    have hlt : ENNReal.ofReal (2 * M) < ENNReal.ofReal L :=
      ENNReal.ofReal_lt_ofReal_iff hL_pos |>.mpr (by dsimp [L]; linarith)
    exact lt_irrefl _ ((hvol.trans (hunion.trans_eq htsum_eq)).trans_lt hlt)
  obtain ⟨R, ⟨hR_lo, hR_hi⟩, hR_not⟩ := Set.not_subset.mp hmeas
  refine ⟨R, hR_lo, hR_hi, fun i z hz hzball ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hzball
  have htri : |R - ‖c i‖| ≤ ‖z - c i‖ := hz ▸ abs_norm_sub_norm_le z (c i)
  have hε_pos : 0 < ε i := lt_of_le_of_lt (norm_nonneg _) hzball
  have habs : |R - ‖c i‖| < max (ε i) 0 := by rw [max_eq_left hε_pos.le]; exact htri.trans_lt hzball
  rw [abs_sub_lt_iff] at habs
  exact hR_not (Set.mem_iUnion.mpr ⟨⟨i, Function.mem_support.mpr hε_pos.ne'⟩,
    by linarith, by linarith⟩)

/-- **Hadamard factorization theorem for order at most two with `zeroConvergenceExponent f < 2`.**
Every entire function `f` normalized by `f 0 = 1` with `TauCeti.OrderLE f 2` and
`zeroConvergenceExponent f < 2` factors as
`f z = Complex.exp (q₂ * z ^ 2 + q₁ * z) * canonicalProductGenusOne f z`. -/
theorem exists_hadamard_factorization_orderTwo {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 = 1) (ho : TauCeti.OrderLE f 2) (hρ : zeroConvergenceExponent f < 2) :
    ∃ q₁ q₂ : ℂ, ∀ z : ℂ,
      f z = Complex.exp (q₂ * z ^ 2 + q₁ * z) * canonicalProductGenusOne f z := by
  have hf0_ne : f 0 ≠ 0 := by rw [hf0]; exact one_ne_zero
  obtain ⟨r, hr1, hr2, _, hsum_r, hsum2, hsum_eps⟩ :=
    exists_exponent_between_one_two hf hf0_ne ho hρ
  set P : ℂ → ℂ := canonicalProductGenusOne f
  have hP_diff : Differentiable ℂ P := differentiable_canonicalProductGenusOne hf hf0_ne hsum2
  have hf_an : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have hP_an : AnalyticOnNhd ℂ P Set.univ := fun z _ ↦ hP_diff.analyticAt z
  have hdiv_eq : MeromorphicOn.divisor f Set.univ = MeromorphicOn.divisor P Set.univ := by
    ext z
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hf_an.meromorphicOn (hf.analyticAt z)
        (mem_univ z),
      MeromorphicOn.divisor_eq_analyticOrderNatAt hP_an.meromorphicOn (hP_diff.analyticAt z)
        (mem_univ z),
      analyticOrderNatAt_canonicalProductGenusOne hf hf0_ne hsum2 z]
  obtain ⟨H, hH_on, hfac⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hf_an hP_an
    ⟨0, mem_univ 0, hf0_ne⟩ ⟨0, mem_univ 0, by simp [P]⟩ hdiv_eq
  have hH_diff : Differentiable ℂ H := differentiableOn_univ.mp hH_on
  set r' : ℝ := (r + 2) / 2
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr'2 : r' < 2 := by dsimp [r']; linarith
  obtain ⟨c, hc_pos, C_P, _, hP_low⟩ :=
    exists_norm_canonicalProductGenusOne_ge_exp_neg_rpow hf hf0_ne hr1.le hr2.le hrr' hsum_r
  have hcexp_ord : TauCeti.OrderLE (fun z ↦ Complex.exp (H z)) 2 := by
    rw [TauCeti.orderLE_def]
    intro A' hA'
    set p : ℝ := (2 + min A' 3) / 2
    have hp2 : 2 < p := by have := lt_min hA' (by norm_num : (2 : ℝ) < 3); dsimp [p]; linarith
    have hpA' : p < A' := by have := min_le_left A' 3; dsimp [p]; linarith
    obtain ⟨C_f, hCf_pos, hCf_O⟩ := (ho.isBigO hp2).exists_pos
    obtain ⟨L₀, _, hL₀⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hCf_O.bound
    set C_f' : ℝ := max C_f 1
    have hCf'_pos : 0 < C_f' := zero_lt_one.trans_le (le_max_right _ _)
    set M_eps : ℝ := ∑' ρ : (MeromorphicOn.divisor f Set.univ).support, ‖(ρ : ℂ)‖ ^ (-r)
    set K : ℝ := (2 : ℝ) ^ p + C_P * (2 : ℝ) ^ p
    have hcexp_bound : (fun w ↦ Complex.exp (H w)) =O[cobounded ℂ]
        fun w : ℂ ↦ Real.exp (K * ‖w‖ ^ p) := by
      refine IsBigO.of_bound (C_f' / c) ?_
      filter_upwards [eventually_cobounded_le_norm (max L₀ (2 * M_eps + 2))] with w hw
      have hwL₀ : L₀ ≤ ‖w‖ := (le_max_left L₀ _).trans hw
      have hwM : 2 * M_eps + 2 ≤ ‖w‖ := (le_max_right L₀ _).trans hw
      obtain ⟨R, hR_lo, hR_hi, hR_avoid⟩ := exists_real_avoiding_balls_of_summable
        (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦ (ρ : ℂ))
        (fun ρ ↦ ‖(ρ : ℂ)‖ ^ (-r)) hsum_eps (‖w‖ + 1)
      rw [max_eq_left (by positivity : (0 : ℝ) ≤ ‖w‖ + 1)] at hR_lo hR_hi
      rw [show (∑' ρ : (MeromorphicOn.divisor f Set.univ).support,
          max (‖(ρ : ℂ)‖ ^ (-r)) 0) = M_eps from
        tsum_congr fun ρ ↦ max_eq_left (Real.rpow_nonneg (norm_nonneg _) _)] at hR_hi
      have hR_w : ‖w‖ < R := by linarith
      have hR_le_2w : R ≤ 2 * ‖w‖ := by linarith
      have hR_L₀ : L₀ ≤ R := hwL₀.trans hR_w.le
      have hR_pos : 0 < R := (norm_nonneg w).trans_lt hR_w
      have hR_ge1 : 1 ≤ R := by linarith [norm_nonneg w]
      have hsph : ∀ ζ ∈ sphere (0 : ℂ) R,
          ‖Complex.exp (H ζ)‖ ≤ (C_f' / c) * Real.exp (K * ‖w‖ ^ p) := by
        intro ζ hζ
        have hζ_norm : ‖ζ‖ = R := by simpa [mem_sphere_zero_iff_norm] using hζ
        have hPζ : c * Real.exp (-C_P * R ^ r') ≤ ‖P ζ‖ := by
          simpa [hζ_norm] using hP_low ζ (fun ρ ↦ hR_avoid ρ ζ hζ_norm)
        have hPζ_pos : 0 < ‖P ζ‖ := lt_of_lt_of_le (by positivity) hPζ
        have hfζ : ‖f ζ‖ ≤ C_f' * Real.exp (R ^ p) := by
          have h := hL₀ (hζ_norm.symm ▸ hR_L₀)
          simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp, hζ_norm] at h
          exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
        have hdiv : ‖Complex.exp (H ζ)‖ = ‖f ζ‖ / ‖P ζ‖ :=
          (eq_div_iff hPζ_pos.ne').mpr (by rw [mul_comm, hfac (mem_univ ζ), norm_mul])
        have hRr'p : R ^ r' ≤ R ^ p :=
          Real.rpow_le_rpow_of_exponent_le hR_ge1 (hr'2.le.trans hp2.le)
        have hRp_2w : R ^ p ≤ 2 ^ p * ‖w‖ ^ p := by
          rw [← Real.mul_rpow zero_le_two (norm_nonneg w)]
          exact Real.rpow_le_rpow hR_pos.le hR_le_2w (by positivity)
        rw [hdiv, div_le_iff₀ hPζ_pos]
        calc ‖f ζ‖ ≤ C_f' * Real.exp (R ^ p) := hfζ
          _ = (C_f' / c) * Real.exp (R ^ p + C_P * R ^ r') * (c * Real.exp (-C_P * R ^ r')) := by
              have h1 : Real.exp (R ^ p + C_P * R ^ r') * Real.exp (-C_P * R ^ r') =
                  Real.exp (R ^ p) := by rw [← Real.exp_add]; congr 1; ring
              calc C_f' * Real.exp (R ^ p)
                  = (C_f' / c) * c * (Real.exp (R ^ p + C_P * R ^ r') *
                      Real.exp (-C_P * R ^ r')) := by rw [div_mul_cancel₀ _ hc_pos.ne', h1]
                _ = (C_f' / c) * Real.exp (R ^ p + C_P * R ^ r') *
                      (c * Real.exp (-C_P * R ^ r')) := by ring
          _ ≤ (C_f' / c) * Real.exp (K * ‖w‖ ^ p) * ‖P ζ‖ := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
                (div_nonneg hCf'_pos.le hc_pos.le)) hPζ (by positivity) (by positivity)
              calc R ^ p + C_P * R ^ r' ≤ R ^ p + C_P * R ^ p := by gcongr
                _ = (1 + C_P) * R ^ p := by ring
                _ ≤ (1 + C_P) * (2 ^ p * ‖w‖ ^ p) := by gcongr
                _ = K * ‖w‖ ^ p := by dsimp [K]; ring
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) R)
        Metric.isBounded_ball ⟨hH_diff.cexp.differentiableOn, hH_diff.cexp.continuous.continuousOn⟩
        (fun ζ hζ ↦ hsph ζ (Metric.frontier_ball_subset_sphere hζ))
        (subset_closure (by simpa [mem_ball] using hR_w))
      simpa only [Real.norm_eq_abs, Real.abs_exp] using hmax
    exact hcexp_bound.trans (TauCeti.isBigO_exp_mul_norm_rpow K hpA')
  obtain ⟨q₀, q₁, q₂, hH_quad⟩ := eq_quadratic_of_cexp_orderLE_two hH_diff hcexp_ord
  have hexp_q₀ : Complex.exp q₀ = 1 := by
    have h0 := hfac (mem_univ 0)
    change f 0 = P 0 * Complex.exp (H 0) at h0
    rw [hf0, show P 0 = 1 from canonicalProductGenusOne_zero f, one_mul,
      show H 0 = q₀ by simpa using hH_quad 0] at h0
    exact h0.symm
  refine ⟨q₁, q₂, fun z ↦ ?_⟩
  have hz := hfac (mem_univ z)
  change f z = P z * Complex.exp (H z) at hz
  rw [hz, hH_quad z, show q₀ + q₁ * z + q₂ * z ^ 2 = q₀ + (q₂ * z ^ 2 + q₁ * z) by ring,
    Complex.exp_add, hexp_q₀, one_mul, mul_comm (P z)]

private theorem canonicalProductGenusOne_neg_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0)
    (hsum2 : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-2 : ℝ)))
    (hsym : ∀ z : ℂ, f (-starRingEnd ℂ z) = starRingEnd ℂ (f z)) (z : ℂ) :
    canonicalProductGenusOne f (-starRingEnd ℂ z) =
      starRingEnd ℂ (canonicalProductGenusOne f z) := by
  classical
  have hcomp_neg : (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) = fun u : ℂ ↦ f (-u) := by
    ext u; simpa using (hsym (starRingEnd ℂ u)).symm
  have hdiv_sym (w : ℂ) :
      MeromorphicOn.divisor f Set.univ (-starRingEnd ℂ w) =
        MeromorphicOn.divisor f Set.univ w := by
    have han : AnalyticOnNhd ℂ f Set.univ := fun u _ ↦ hf.analyticAt u
    rw [MeromorphicOn.divisor_apply han.meromorphicOn (mem_univ _),
      MeromorphicOn.divisor_apply han.meromorphicOn (mem_univ _)]
    congr 1
    have hneg_at (u : ℂ) :
        meromorphicOrderAt (fun x : ℂ ↦ f (-x)) u = meromorphicOrderAt f (-u) := by
      have hlin : AnalyticAt ℂ (fun x : ℂ ↦ -x) u := analyticAt_id.neg
      have hcomp : AnalyticAt ℂ (fun x : ℂ ↦ f (-x)) u := (hf.analyticAt (-u)).comp hlin
      rw [hcomp.meromorphicOrderAt_eq, (hf.analyticAt (-u)).meromorphicOrderAt_eq]
      congr 1
      exact analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := fun x : ℂ ↦ -x) hlin (by simp)
    have h1 : meromorphicOrderAt (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) (-w) =
        meromorphicOrderAt f (starRingEnd ℂ (-w)) := TauCeti.meromorphicOrderAt_conj_conj
    rw [hcomp_neg, hneg_at (-w), neg_neg, map_neg] at h1
    exact h1.symm
  set S := (MeromorphicOn.divisor f Set.univ).support
  let f_inv : S → S := fun ρ ↦ ⟨-starRingEnd ℂ (ρ : ℂ), by
    rw [Function.mem_support, hdiv_sym (ρ : ℂ)]; exact ρ.property⟩
  let e : S ≃ S :=
    { toFun := f_inv, invFun := f_inv
      left_inv := fun _ ↦ Subtype.ext (by simp [f_inv])
      right_inv := fun _ ↦ Subtype.ext (by simp [f_inv]) }
  have hmap : starRingEnd ℂ (canonicalProductGenusOne f z) =
      ∏' ρ : S, starRingEnd ℂ (genusOneTerm f ρ z) := by
    rw [canonicalProductGenusOne_def]
    exact ((multipliable_canonicalProductGenusOne hf hf0 hsum2 z).hasProd.map
      (starRingEnd ℂ) Complex.continuous_conj).tprod_eq.symm
  rw [hmap, canonicalProductGenusOne_def, ← e.tprod_eq]
  refine tprod_congr fun ρ ↦ ?_
  have hdiv_conj : (-starRingEnd ℂ z) / ((e ρ : S) : ℂ) = starRingEnd ℂ (z / (ρ : ℂ)) := by
    change (-starRingEnd ℂ z) / (-starRingEnd ℂ (ρ : ℂ)) = starRingEnd ℂ (z / (ρ : ℂ))
    rw [neg_div_neg_eq, map_div₀]
  have hm_eq : (MeromorphicOn.divisor f Set.univ ((e ρ : S) : ℂ)).toNat =
      (MeromorphicOn.divisor f Set.univ (ρ : ℂ)).toNat := congrArg Int.toNat (hdiv_sym (ρ : ℂ))
  simp only [genusOneTerm, hdiv_conj, hm_eq, Complex.weierstrassFactor_one_left,
    map_pow, map_mul, map_sub, map_one, Complex.exp_conj]

/-- **Hadamard factorization for Hermitian-symmetric real-bounded functions of order at most two.**
If `f` is entire with `f 0 = 1`, `TauCeti.OrderLE f 2`, `zeroConvergenceExponent f < 2`,
Hermitian symmetry `f (-conj z) = conj (f z)`, and `‖f x‖ ≤ 1` on `ℝ`, then
`f z = Complex.exp (-p₂ * z ^ 2 + I * p₁ * z) * canonicalProductGenusOne f z`
with `p₁ p₂ : ℝ` and `0 ≤ p₂`. -/
theorem exists_hadamard_factorization_charFun {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 = 1) (ho : TauCeti.OrderLE f 2) (hρ : zeroConvergenceExponent f < 2)
    (hsym : ∀ z : ℂ, f (-starRingEnd ℂ z) = starRingEnd ℂ (f z))
    (hbd : ∀ x : ℝ, ‖f x‖ ≤ 1) :
    ∃ (p₁ p₂ : ℝ), 0 ≤ p₂ ∧ ∀ z : ℂ,
      f z = Complex.exp (-(p₂ : ℂ) * z ^ 2 + Complex.I * (p₁ : ℂ) * z) *
        canonicalProductGenusOne f z := by
  have hf0_ne : f 0 ≠ 0 := by rw [hf0]; exact one_ne_zero
  obtain ⟨q₁, q₂, hfac⟩ := exists_hadamard_factorization_orderTwo hf hf0 ho hρ
  obtain ⟨r, hr1, hr2, _, hsum_r, hsum2, hsum_eps⟩ :=
    exists_exponent_between_one_two hf hf0_ne ho hρ
  set P : ℂ → ℂ := canonicalProductGenusOne f
  have hP_diff : Differentiable ℂ P := differentiable_canonicalProductGenusOne hf hf0_ne hsum2
  have hP_sym : ∀ z : ℂ, P (-starRingEnd ℂ z) = starRingEnd ℂ (P z) :=
    canonicalProductGenusOne_neg_conj hf hf0_ne hsum2 hsym
  obtain ⟨δ, hδ_pos, hP_ball⟩ := Metric.eventually_nhds_iff.mp
    (hP_diff.continuous.continuousAt.eventually_ne (by simp [P] : P 0 ≠ 0))
  have hexp_ball : ∀ w ∈ ball (0 : ℂ) δ,
      Complex.exp ((q₂ - starRingEnd ℂ q₂) * w ^ 2 + (-q₁ - starRingEnd ℂ q₁) * w) = 1 := by
    intro w hw
    have hPconj : starRingEnd ℂ (P (starRingEnd ℂ w)) ≠ 0 :=
      (map_ne_zero (starRingEnd ℂ)).mpr (hP_ball (by simpa [mem_ball, dist_zero_right] using hw))
    have h1 : Complex.exp (q₂ * w ^ 2 - q₁ * w) * starRingEnd ℂ (P (starRingEnd ℂ w)) =
        Complex.exp (starRingEnd ℂ q₂ * w ^ 2 + starRingEnd ℂ q₁ * w) *
          starRingEnd ℂ (P (starRingEnd ℂ w)) := by
      calc Complex.exp (q₂ * w ^ 2 - q₁ * w) * starRingEnd ℂ (P (starRingEnd ℂ w))
          = Complex.exp (q₂ * w ^ 2 + q₁ * (-w)) * P (-starRingEnd ℂ (starRingEnd ℂ w)) := by
              rw [hP_sym (starRingEnd ℂ w)]; simp [sub_eq_add_neg]
        _ = f (-w) := by rw [hfac (-w)]; simp [mul_comm]
        _ = f (-starRingEnd ℂ (starRingEnd ℂ w)) := by simp
        _ = starRingEnd ℂ (f (starRingEnd ℂ w)) := hsym (starRingEnd ℂ w)
        _ = starRingEnd ℂ (Complex.exp (q₂ * (starRingEnd ℂ w) ^ 2 +
              q₁ * starRingEnd ℂ w) * P (starRingEnd ℂ w)) := by rw [hfac (starRingEnd ℂ w)]
        _ = Complex.exp (starRingEnd ℂ q₂ * w ^ 2 + starRingEnd ℂ q₁ * w) *
              starRingEnd ℂ (P (starRingEnd ℂ w)) := by
              rw [map_mul, ← Complex.exp_conj, map_add, map_mul, map_mul, map_pow,
                RingHomCompTriple.comp_apply, RingHom.id_apply]
    have h2 := mul_right_cancel₀ hPconj h1
    rw [show (q₂ - starRingEnd ℂ q₂) * w ^ 2 + (-q₁ - starRingEnd ℂ q₁) * w =
          (q₂ * w ^ 2 - q₁ * w) - (starRingEnd ℂ q₂ * w ^ 2 + starRingEnd ℂ q₁ * w) by ring,
      Complex.exp_sub, h2, div_self (Complex.exp_ne_zero _)]
  set a : ℂ := -q₁ - starRingEnd ℂ q₁
  set b : ℂ := q₂ - starRingEnd ℂ q₂
  have hev_one : (fun w : ℂ ↦ Complex.exp (b * w ^ 2 + a * w)) =ᶠ[𝓝 0] fun _ ↦ (1 : ℂ) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) hexp_ball
  have ha0 : a = 0 := by
    have hd1 : deriv (fun w : ℂ ↦ Complex.exp (b * w ^ 2 + a * w)) 0 = 0 := by
      rw [hev_one.deriv_eq, deriv_const']
    have hhas : HasDerivAt (fun w : ℂ ↦ Complex.exp (b * w ^ 2 + a * w)) a 0 := by
      simpa using
        (((hasDerivAt_pow 2 (0 : ℂ)).const_mul b).add ((hasDerivAt_id (0 : ℂ)).const_mul a)).cexp
    rwa [hhas.deriv] at hd1
  have hb0 : b = 0 := by
    have hev_b : (fun w : ℂ ↦ Complex.exp (b * w ^ 2)) =ᶠ[𝓝 0] fun _ ↦ (1 : ℂ) := by
      simpa [ha0] using hev_one
    have hd1_ev : deriv (fun w : ℂ ↦ Complex.exp (b * w ^ 2)) =ᶠ[𝓝 0]
        fun w : ℂ ↦ (2 * b * w) * Complex.exp (b * w ^ 2) := by
      refine Eventually.of_forall fun w ↦ ?_
      have hpoly : HasDerivAt (fun u : ℂ ↦ b * u ^ 2) (2 * b * w) w := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using (hasDerivAt_pow 2 w).const_mul b
      rw [hpoly.cexp.deriv, mul_comm]
    have hd2 : deriv (deriv (fun w : ℂ ↦ Complex.exp (b * w ^ 2))) 0 = 0 := by
      have hev_d : deriv (fun w : ℂ ↦ Complex.exp (b * w ^ 2)) =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hev_b.deriv] with w hw; simpa using hw
      rw [hev_d.deriv_eq, deriv_const']
    have hhas2 : HasDerivAt (fun w : ℂ ↦ (2 * b * w) * Complex.exp (b * w ^ 2)) (2 * b) 0 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ 2 * b * w) (2 * b) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 * b)
      have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (b * w ^ 2)) 0 0 := by
        have hp : HasDerivAt (fun w : ℂ ↦ b * w ^ 2) 0 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℂ)).const_mul b
        simpa using hp.cexp
      simpa using h1.fun_mul h2
    rw [hd1_ev.deriv_eq, hhas2.deriv] at hd2
    exact (mul_eq_zero.mp hd2).resolve_left two_ne_zero
  have hq₁_eq : q₁ = Complex.I * (q₁.im : ℂ) := by
    have hre : q₁.re = 0 := by have := congrArg Complex.re ha0; simp [a] at this; linarith
    apply Complex.ext <;> simp [hre]
  have hq₂_eq : q₂ = (q₂.re : ℂ) := by
    have him : q₂.im = 0 := by have := congrArg Complex.im hb0; simp [b] at this; linarith
    apply Complex.ext <;> simp [him]
  have hq₂_re_le : q₂.re ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set r' : ℝ := (r + 2) / 2
    have hrr' : r < r' := by dsimp [r']; linarith
    have hr'2 : r' < 2 := by dsimp [r']; linarith
    obtain ⟨c, hc_pos, C_P, _, hP_low⟩ :=
      exists_norm_canonicalProductGenusOne_ge_exp_neg_rpow hf hf0_ne hr1.le hr2.le hrr' hsum_r
    have htend : Tendsto (fun x : ℝ ↦ q₂.re * x ^ 2 - C_P * x ^ r') atTop atTop := by
      have hfactor : (fun x : ℝ ↦ x ^ r' * (q₂.re * x ^ (2 - r') - C_P)) =ᶠ[atTop]
          fun x : ℝ ↦ q₂.re * x ^ 2 - C_P * x ^ r' := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have h2r : x ^ r' * x ^ (2 - r') = x ^ (2 : ℝ) := by
          rw [← Real.rpow_add hx, add_sub_cancel]
        rw [mul_sub, ← mul_assoc, mul_comm (x ^ r') q₂.re, mul_assoc, h2r, Real.rpow_two,
          mul_comm (x ^ r') C_P]
      refine Filter.Tendsto.congr' hfactor ?_
      refine Filter.Tendsto.atTop_mul_atTop₀ (tendsto_rpow_atTop (by linarith : 0 < r')) ?_
      exact tendsto_atTop_add_const_right _ (-C_P)
        ((tendsto_rpow_atTop (by linarith : 0 < 2 - r')).const_mul_atTop hpos)
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop (Real.log (2 / c)))
    obtain ⟨R, hR_lo, _, hR_avoid⟩ := exists_real_avoiding_balls_of_summable
      (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦ (ρ : ℂ))
      (fun ρ ↦ ‖(ρ : ℂ)‖ ^ (-r)) hsum_eps (max R₀ 1)
    have hR1 : 1 ≤ R := (le_max_right R₀ 1).trans (hR_lo.trans' (le_max_left _ 0))
    have hRR₀ : R₀ ≤ R := (le_max_left R₀ 1).trans (hR_lo.trans' (le_max_left _ 0))
    have hR_norm : ‖(R : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hR1)]
    have hPR : c * Real.exp (-C_P * R ^ r') ≤ ‖P R‖ := by
      have h := hP_low (R : ℂ) (fun ρ ↦ hR_avoid ρ (R : ℂ) hR_norm)
      rwa [hR_norm] at h
    have hfR : ‖f R‖ ≤ 1 := hbd R
    have hexp_re : ((q₂ * (R : ℂ) ^ 2 + q₁ * (R : ℂ))).re = q₂.re * R ^ 2 := by
      rw [hq₁_eq, hq₂_eq]; simp [← Complex.ofReal_pow]
    have hfR_eq : ‖f R‖ = Real.exp (q₂.re * R ^ 2) * ‖P R‖ := by
      rw [hfac (R : ℂ), norm_mul, Complex.norm_exp, hexp_re]
    have hbig : 2 ≤ ‖f R‖ := by
      calc (2 : ℝ) = c * Real.exp (Real.log (2 / c)) := by
            rw [Real.exp_log (div_pos two_pos hc_pos), mul_div_cancel₀ _ hc_pos.ne']
        _ ≤ c * Real.exp (q₂.re * R ^ 2 - C_P * R ^ r') :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hR₀ R hRR₀).le) hc_pos.le
        _ = Real.exp (q₂.re * R ^ 2) * (c * Real.exp (-C_P * R ^ r')) := by
            rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]; ring
        _ ≤ Real.exp (q₂.re * R ^ 2) * ‖P R‖ :=
            mul_le_mul_of_nonneg_left hPR (Real.exp_pos _).le
        _ = ‖f R‖ := hfR_eq.symm
    linarith
  refine ⟨q₁.im, -q₂.re, neg_nonneg.mpr hq₂_re_le, fun z ↦ ?_⟩
  rw [hfac z, hq₁_eq, hq₂_eq]; simp [mul_assoc]

/-- **Global Gaussian lower bound outside summably small excluded disks for entire functions of
order at most two.**
Under the hypotheses of `exists_hadamard_factorization_charFun`, there exist `c > 0`, `c_pi > 0`,
and radii `ε : (MeromorphicOn.divisor f Set.univ).support → ℝ` with `∀ ρ, 0 < ε ρ` and
`Summable ε` such that for all `z : ℂ` outside `⋃ ρ, Metric.ball (ρ : ℂ) (ε ρ)`,
`c * Real.exp (-c_pi * ‖z‖ ^ 2) ≤ ‖f z‖`. -/
theorem exists_norm_ge_exp_neg_sq_of_orderLE_two {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : f 0 = 1) (ho : TauCeti.OrderLE f 2) (hρ : zeroConvergenceExponent f < 2)
    (hsym : ∀ z : ℂ, f (-starRingEnd ℂ z) = starRingEnd ℂ (f z))
    (hbd : ∀ x : ℝ, ‖f x‖ ≤ 1) :
    ∃ c > 0, ∃ c_pi > 0, ∃ ε : (MeromorphicOn.divisor f Set.univ).support → ℝ,
      (∀ ρ : (MeromorphicOn.divisor f Set.univ).support, 0 < ε ρ) ∧ Summable ε ∧
      ∀ z : ℂ, (∀ ρ : (MeromorphicOn.divisor f Set.univ).support,
        z ∉ Metric.ball (ρ : ℂ) (ε ρ)) →
      c * Real.exp (-c_pi * ‖z‖ ^ 2) ≤ ‖f z‖ := by
  have hf0_ne : f 0 ≠ 0 := by rw [hf0]; exact one_ne_zero
  obtain ⟨p₁, p₂, hp₂, hfac⟩ := exists_hadamard_factorization_charFun hf hf0 ho hρ hsym hbd
  obtain ⟨r, hr1, hr2, _, hsum_r, _, hsum_eps⟩ :=
    exists_exponent_between_one_two hf hf0_ne ho hρ
  obtain ⟨c_P, hcP_pos, C_P, _, hP_low⟩ :=
    exists_norm_canonicalProductGenusOne_ge_exp_neg_rpow hf hf0_ne hr1.le hr2.le hr2 hsum_r
  refine ⟨c_P * Real.exp (-|p₁|), mul_pos hcP_pos (Real.exp_pos _), p₂ + |p₁| + C_P + 1,
    by positivity, fun ρ ↦ ‖(ρ : ℂ)‖ ^ (-r), fun ρ ↦ ?_, hsum_eps, fun z hz_avoid ↦ ?_⟩
  · exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (divisor_support_ne_zero hf hf0_ne ρ)) (-r)
  · have hPz : c_P * Real.exp (-C_P * ‖z‖ ^ (2 : ℕ)) ≤ ‖canonicalProductGenusOne f z‖ := by
      simpa only [Real.rpow_two] using hP_low z hz_avoid
    have hexp_norm : Real.exp (-|p₁|) * Real.exp (-(p₂ + |p₁|) * ‖z‖ ^ 2) ≤
        ‖Complex.exp (-(p₂ : ℂ) * z ^ 2 + Complex.I * (p₁ : ℂ) * z)‖ := by
      rw [← Real.exp_add, Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre_eq : (-(p₂ : ℂ) * z ^ 2 + Complex.I * (p₁ : ℂ) * z).re =
          -p₂ * (z ^ 2).re - p₁ * z.im := by
        simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, sub_eq_add_neg]
      have hz2_le : (z ^ 2).re ≤ ‖z‖ ^ 2 := by rw [← norm_pow]; exact Complex.re_le_norm (z ^ 2)
      have hp2_term : -p₂ * ‖z‖ ^ 2 ≤ -p₂ * (z ^ 2).re :=
        mul_le_mul_of_nonpos_left hz2_le (neg_nonpos.mpr hp₂)
      have hp1_term : -(|p₁| * ‖z‖) ≤ -(p₁ * z.im) := neg_le_neg <|
        (le_abs_self _).trans <| (abs_mul p₁ z.im).le.trans <|
          mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (abs_nonneg p₁)
      have hnorm_sq : ‖z‖ ≤ ‖z‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖z‖ - 1 / 2)]
      nlinarith [abs_nonneg p₁]
    rw [hfac z, norm_mul]
    calc (c_P * Real.exp (-|p₁|)) * Real.exp (-(p₂ + |p₁| + C_P + 1) * ‖z‖ ^ 2)
        ≤ (c_P * Real.exp (-|p₁|)) * Real.exp (-(p₂ + |p₁| + C_P) * ‖z‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith [sq_nonneg ‖z‖]
      _ = c_P * Real.exp (-|p₁| + -(p₂ + |p₁|) * ‖z‖ ^ 2 + -C_P * ‖z‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ = (Real.exp (-|p₁|) * Real.exp (-(p₂ + |p₁|) * ‖z‖ ^ 2)) *
            (c_P * Real.exp (-C_P * ‖z‖ ^ 2)) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ ‖Complex.exp (-(p₂ : ℂ) * z ^ 2 + Complex.I * (p₁ : ℂ) * z)‖ *
            ‖canonicalProductGenusOne f z‖ :=
          mul_le_mul hexp_norm hPz (by positivity) (norm_nonneg _)

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- The standard Gaussian `z ↦ Complex.exp (-z ^ 2 / 2)` has growth order at most `2`. -/
theorem orderLE_gaussian_two :
    TauCeti.OrderLE (fun z : ℂ ↦ Complex.exp (-z ^ 2 / 2)) 2 := by
  have heq : (fun z : ℂ ↦ Complex.exp (-z ^ 2 / 2)) =
      fun z : ℂ ↦ Complex.exp ((-1 / 2 : ℂ) * z ^ 2) := by ext z; congr 1; ring
  rw [heq]; exact TauCeti.orderLE_cexp_mul_pow (-1 / 2) 2

/-- The standard Gaussian `z ↦ Complex.exp (-z ^ 2 / 2)` has zero convergence exponent `0`. -/
theorem zeroConvergenceExponent_gaussian :
    zeroConvergenceExponent (fun z : ℂ ↦ Complex.exp (-z ^ 2 / 2)) = 0 := by
  set g : ℂ → ℂ := fun z ↦ Complex.exp (-z ^ 2 / 2)
  have hdiff : Differentiable ℂ g := by fun_prop
  have hsup : (MeromorphicOn.divisor g Set.univ).support = ∅ := by
    ext z; simp only [Function.mem_support, Set.mem_empty_iff_false, iff_false, not_not]
    exact divisor_eq_zero_of_ne_zero hdiff (Complex.exp_ne_zero _)
  have : IsEmpty (MeromorphicOn.divisor g Set.univ).support := by
    rw [hsup]; exact Set.isEmpty_coe_sort.mpr rfl
  rw [zeroConvergenceExponent_def,
    show {r : ℝ | 0 < r ∧ Summable (fun ρ : (MeromorphicOn.divisor g Set.univ).support ↦
      (MeromorphicOn.divisor g Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))} = Set.Ioi 0 by
      ext r; simp [summable_empty], csInf_Ioi]

/-- The complex cosine `Complex.cos` has growth order at most `1`. -/
theorem orderLE_cos_one : TauCeti.OrderLE Complex.cos 1 := by
  rw [show Complex.cos = fun z : ℂ ↦
      (2 : ℂ)⁻¹ * (Complex.exp (Complex.I * z) + Complex.exp (-Complex.I * z)) by
    ext z
    rw [Complex.cos, show z * Complex.I = Complex.I * z by ring,
      show -z * Complex.I = -Complex.I * z by ring]
    ring]
  exact ((TauCeti.orderLE_cexp_mul Complex.I).add
    (TauCeti.orderLE_cexp_mul (-Complex.I))).const_mul (2 : ℂ)⁻¹

/-- The complex cosine `Complex.cos` satisfies `zeroConvergenceExponent Complex.cos ≤ 1`. -/
theorem zeroConvergenceExponent_cos_le_one : zeroConvergenceExponent Complex.cos ≤ 1 :=
  (zeroConvergenceExponent_le_growthOrder Complex.differentiable_cos
    (by simp) orderLE_cos_one.isFiniteOrder).trans
    (growthOrder_le_of_orderLE zero_le_one orderLE_cos_one)

/-- `π / 2` belongs to the whole-plane divisor support of `Complex.cos`, witnessing that
`canonicalProductGenusOne Complex.cos` is genuinely nontrivial. -/
theorem cos_pi_div_two_mem_divisor_support :
    ((Real.pi / 2 : ℝ) : ℂ) ∈ (MeromorphicOn.divisor Complex.cos Set.univ).support :=
  mem_divisor_support_of_eq_zero Complex.differentiable_cos (by simp) (by simp)

/-- Sharpness witness: `z ↦ Complex.exp (z ^ 3)` fails `TauCeti.OrderLE · 2`. -/
theorem not_orderLE_cexp_cube_two :
    ¬ TauCeti.OrderLE (fun z : ℂ ↦ Complex.exp (z ^ 3)) 2 := by
  simpa using (TauCeti.orderLE_cexp_pow_iff (n := 3) (A := 2) (by norm_num)).not.mpr (by norm_num)

end Complex
