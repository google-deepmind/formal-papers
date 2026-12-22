/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LaplaceTransform.SecondOrderTransfer
public import PaperLib.Analysis.Sobolev.HalfLine
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.ScaledRelativeGraph.Classes
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Half-Line Sobolev-Laplace Bridge and Operator Monotonicity on $L^2([0, \infty))$

This module connects half-line $L^2((0, \infty))$ weak derivatives defined via the fundamental
theorem of calculus (`MemLp` on `Set.Ioi 0` with $f(t) - f(0) = \int_0^t f'(x)\,\mathrm{d}x$)
to the Sobolev space `TauCeti.W1p volume TauCeti.W1p.halfLineOpens 2` (`H¹(0, ∞)`), half-line
Hilbert integration by parts, operator strong monotonicity and resolvent cocoercivity on
$L^2([0, \infty))$, and the complex Laplace transform `LaplaceTransform.complexLaplace`.

## Main declarations

- `SobolevSpace.restrict_Ioi_zero_eq_restrict_Ici`,
  `SobolevSpace.ofHalfLineFTC`, `SobolevSpace.halfLineEval_ofHalfLineFTC`,
  `SobolevSpace.value_ofHalfLineFTC_ae`, `SobolevSpace.gradient_ofHalfLineFTC_ae`,
  `SobolevSpace.tendsto_atTop_of_halfLineFTC`: canonical bridge from $L^2((0, \infty))$ FTC
  pairs to `TauCeti.W1p volume TauCeti.W1p.halfLineOpens 2`.
- `SobolevSpace.inner_toLp_deriv_self`, `SobolevSpace.inner_toLp_add_deriv_self`,
  `SobolevSpace.inner_toLp_add_deriv_self_of_zero`, `SobolevSpace.inner_toLp_sub_deriv_self`:
  $L^2([0, \infty))$ integration by parts $\langle f', f \rangle = -\frac{1}{2} f(0)^2$.
- `SobolevSpace.halfLineIdSubDerivOp`,
  `SobolevSpace.isAtMostSingleValued_halfLineIdSubDerivOp`,
  `SobolevSpace.isSetStronglyMonotone_halfLineIdSubDerivOp`,
  `SobolevSpace.isSetCocoercive_opInv_halfLineIdSubDerivOp`,
  `SobolevSpace.halfLineIdAddDerivZeroOp`,
  `SobolevSpace.isAtMostSingleValued_halfLineIdAddDerivZeroOp`,
  `SobolevSpace.isSetStronglyMonotone_halfLineIdAddDerivZeroOp`,
  `SobolevSpace.isSetCocoercive_opInv_halfLineIdAddDerivZeroOp`,
  `SobolevSpace.finiteSRG_halfLineIdAddDerivZeroOp_subset`,
  `SobolevSpace.halfLineDerivZeroOp`,
  `SobolevSpace.isAtMostSingleValued_halfLineDerivZeroOp`,
  `SobolevSpace.inner_halfLineDerivZeroOp_eq_zero`,
  `SobolevSpace.isSetMonotone_halfLineDerivZeroOp`,
  `SobolevSpace.finiteSRG_halfLineDerivZeroOp_subset`,
  `SobolevSpace.halfLineIdAddDerivZeroOp_eq_opAdd`: single-valuedness, $1$-strong monotonicity,
  $1$-cocoercivity, and SRG geometry of $I \pm \frac{d}{dt}$ and $\frac{d}{dt}$ on $H^1_0([0,
  \infty))$.
- `SobolevSpace.exists_mem_halfLineIdAddDerivZeroOp`,
  `SobolevSpace.operatorRange_halfLineIdAddDerivZeroOp`,
  `SobolevSpace.effectiveDomain_opInv_halfLineIdAddDerivZeroOp`,
  `SobolevSpace.isMaximalMonotone_halfLineDerivZeroOp`,
  `SobolevSpace.isMaximalMonotone_halfLineIdAddDerivZeroOp`: surjectivity of $I + \frac{d}{dt}$ on
  $H^1_0([0, \infty))$ via the exponential integrating-factor kernel and Minty maximal monotonicity
  of $\frac{d}{dt}$ and $I + \frac{d}{dt}$.
- `SobolevSpace.not_isSetMonotone_halfLineIdAddDerivOp`: boundary-term sharpness.
- `LaplaceTransform.integrableOn_cexp_neg_mul_of_memLp_Ioi`,
  `LaplaceTransform.complexLaplace_gradient_eq`,
  `LaplaceTransform.complexLaplace_deriv_eq_of_ftc`,
  `LaplaceTransform.complexLaplace_add_deriv_eq_of_ftc`,
  `LaplaceTransform.complexLaplace_add_deriv_eq_of_ftc_zero`: first-derivative complex Laplace
  transform identities on $\mathrm{Re}(s) > 0$ for half-line $H^1$ signals.
- `SobolevSpace.expDecaySobolev`, `LaplaceTransform.complexLaplace_exp_neg_mul`,
  `LaplaceTransform.complexLaplace_deriv_exp_neg_mul`: exponentially damped $e^{-a t}$ ($a > 0$)
  Sobolev and Laplace witnesses.

## References

* Thomas Chaffey, Alberto Padoan, *Circuit Model Reduction with Scaled Relative Graphs*,
  arXiv:2204.01434 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

namespace SobolevSpace

/-! ### Half-line measure equivalence and FTC regularity -/

/-- Restricting Lebesgue measure to `(0, ∞)` agrees with restricting to `[0, ∞)`. -/
theorem restrict_Ioi_zero_eq_restrict_Ici :
    volume.restrict (Set.Ioi (0 : ℝ)) = volume.restrict (Set.Ici (0 : ℝ)) :=
  Measure.restrict_congr_set Ioi_ae_eq_Ici

/-- Any function in `L²((0, ∞))` is interval integrable on `[a, b]` whenever `0 ≤ a` and
`0 ≤ b`. -/
theorem intervalIntegrable_of_memLp_Ioi {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioi 0))) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable g volume a b := by
  have hle : ∀ {c d : ℝ}, 0 ≤ c → c ≤ d → IntervalIntegrable g volume c d := by
    intro c d hc hcd
    have : IsFiniteMeasure (volume.restrict (Set.Ioo c d)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd]
    exact (hg.mono_measure (Measure.restrict_mono
      (fun _ (ht : _ ∈ Set.Ioo c d) ↦ hc.trans_lt ht.1) le_rfl)).integrable Fact.out
  rcases le_total a b with hab | hba
  · exact hle ha hab
  · exact (hle hb hba).symm

/-- From `f t - f 0 = ∫ x in 0..t, f' x` for all `t ≥ 0` and `f' ∈ L²((0, ∞))`, the two-point
FTC identity `f b - f a = ∫ x in a..b, f' x` holds for all `0 ≤ a ≤ b`. -/
theorem sub_eq_integral_of_halfLineFTC {f f' : ℝ → ℝ}
    (hf' : MemLp f' 2 (volume.restrict (Set.Ioi 0)))
    (hftc : ∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    f b - f a = ∫ x in a..b, f' x := by
  have hb : 0 ≤ b := ha.trans hab
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_memLp_Ioi hf' le_rfl ha)
    (intervalIntegrable_of_memLp_Ioi hf' ha hb)
  linarith [hftc a ha, hftc b hb]

/-- Any `f : ℝ → ℝ` with `f' ∈ L²((0, ∞))` and `f t - f 0 = ∫ x in 0..t, f' x` for all `t ≥ 0`
is continuous on `[0, ∞)`. -/
theorem continuousOn_of_halfLineFTC {f f' : ℝ → ℝ}
    (hf' : MemLp f' 2 (volume.restrict (Set.Ioi 0)))
    (hftc : ∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) :
    ContinuousOn f (Set.Ici 0) := by
  intro x hx
  have hR : (0 : ℝ) < x + 1 := by linarith [mem_Ici.mp hx]
  have hint : IntervalIntegrable f' volume 0 (x + 1) :=
    intervalIntegrable_of_memLp_Ioi hf' le_rfl hR.le
  have hprim : ContinuousOn (fun t ↦ f 0 + ∫ u in (0)..t, f' u) (Set.Icc 0 (x + 1)) :=
    continuousOn_const.add
      ((Set.uIcc_of_le hR.le) ▸
        intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc)
  have heq : ∀ t ∈ Set.Icc (0 : ℝ) (x + 1), f t = f 0 + ∫ u in (0)..t, f' u := fun t ht ↦ by
    linarith [hftc t ht.1]
  have hmem : Set.Icc (0 : ℝ) (x + 1) ∈ 𝓝[Set.Ici 0] x :=
    Filter.mem_of_superset
      (inter_mem_nhdsWithin (Set.Ici (0 : ℝ)) (Iio_mem_nhds (lt_add_one x)))
      fun _ ht ↦ ⟨ht.1, ht.2.le⟩
  have hcont := (hprim x ⟨mem_Ici.mp hx, by linarith⟩).mono_of_mem_nhdsWithin hmem
  refine hcont.congr_of_eventuallyEq ?_ (heq x ⟨mem_Ici.mp hx, by linarith⟩)
  filter_upwards [hmem] with t ht using heq t ht

/-! ### Canonical bridge to `TauCeti.W1p` on `halfLineOpens` -/

section Bridge

variable {f f' : ℝ → ℝ}
  (hf : MemLp f 2 (volume.restrict (Set.Ioi 0)))
  (hf' : MemLp f' 2 (volume.restrict (Set.Ioi 0)))
  (hftc : ∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x)

include hf hf' hftc

/-- Canonical element of `TauCeti.W1p volume TauCeti.W1p.halfLineOpens 2` associated with an
`L²((0, ∞))` FTC pair `(f, f')`. -/
def ofHalfLineFTC : TauCeti.W1p volume TauCeti.W1p.halfLineOpens 2 :=
  TauCeti.W1p.ofHalfLineFTC (continuousOn_of_halfLineFTC hf' hftc) hf hf'
    (fun _ _ ha hab ↦ sub_eq_integral_of_halfLineFTC hf' hftc ha hab)

/-- Definitional unfolding of `SobolevSpace.ofHalfLineFTC`. -/
theorem ofHalfLineFTC_def :
    ofHalfLineFTC hf hf' hftc =
      TauCeti.W1p.ofHalfLineFTC (continuousOn_of_halfLineFTC hf' hftc) hf hf'
        (fun _ _ ha hab ↦ sub_eq_integral_of_halfLineFTC hf' hftc ha hab) := by
  unfold ofHalfLineFTC; rfl

/-- The Sobolev value of `SobolevSpace.ofHalfLineFTC` agrees a.e. on `(0, ∞)` with `f`. -/
theorem value_ofHalfLineFTC_ae :
    (TauCeti.W1p.value (ofHalfLineFTC hf hf' hftc) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi 0)] f :=
  TauCeti.W1p.value_ofHalfLineFTC_ae _ hf hf' _

/-- For every `t ≥ 0`, `TauCeti.W1p.halfLineEval (ofHalfLineFTC hf hf' hftc) t = f t`. -/
theorem halfLineEval_ofHalfLineFTC {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.W1p.halfLineEval (ofHalfLineFTC hf hf' hftc) t = f t :=
  TauCeti.W1p.halfLineEval_ofHalfLineFTC _ hf hf' _ ht

/-- For every `t ∈ (0, ∞)`, `TauCeti.W1p.halfLineEval (ofHalfLineFTC hf hf' hftc) t = f t`. -/
theorem halfLineEval_ofHalfLineFTC_of_mem_Ioi {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    TauCeti.W1p.halfLineEval (ofHalfLineFTC hf hf' hftc) t = f t :=
  halfLineEval_ofHalfLineFTC hf hf' hftc (mem_Ioi.mp ht).le

/-- The continuous representative `TauCeti.W1p.halfLineEval` of `ofHalfLineFTC` agrees a.e. on
`(0, ∞)` with `f`. -/
theorem halfLineEval_ofHalfLineFTC_ae :
    TauCeti.W1p.halfLineEval (ofHalfLineFTC hf hf' hftc) =ᵐ[volume.restrict (Set.Ioi 0)] f := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact halfLineEval_ofHalfLineFTC_of_mem_Ioi hf hf' hftc ht

/-- The weak gradient of `SobolevSpace.ofHalfLineFTC` agrees a.e. on `(0, ∞)` with `f'`. -/
theorem gradient_ofHalfLineFTC_ae :
    (TauCeti.W1p.gradient (ofHalfLineFTC hf hf' hftc) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi 0)]
      f' :=
  TauCeti.W1p.gradient_ofHalfLineFTC_ae _ hf hf' _

/-- Every `L²((0, ∞))` FTC signal decays to `0` at `+∞`. -/
theorem tendsto_atTop_of_halfLineFTC : Tendsto f atTop (𝓝 0) :=
  TauCeti.W1p.tendsto_atTop_of_halfLineFTC (continuousOn_of_halfLineFTC hf' hftc) hf hf'
    (fun _ _ ha hab ↦ sub_eq_integral_of_halfLineFTC hf' hftc ha hab)

end Bridge

/-! ### Half-line $L^2([0, \infty))$ integration by parts and operator coercivity -/

/-- Half-line integration by parts over `(0, ∞)`: `∫ t in Ioi 0, f' t * f t = -(f 0)^2 / 2`. -/
theorem integral_deriv_mul_self_Ioi {f f' : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioi 0)))
    (hf' : MemLp f' 2 (volume.restrict (Set.Ioi 0)))
    (hftc : ∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) :
    ∫ t in Set.Ioi (0 : ℝ), f' t * f t = -(f 0) ^ 2 / 2 := by
  let u := ofHalfLineFTC hf hf' hftc
  have hibp := TauCeti.W1p.integral_mul_gradient_of_halfLineFTC
    (continuousOn_of_halfLineFTC hf' hftc) hf hf'
    (fun _ _ ha hab ↦ sub_eq_integral_of_halfLineFTC hf' hftc ha hab) u
  have hL : ∫ x in Set.Ioi (0 : ℝ), f x * (TauCeti.W1p.gradient u : ℝ → ℝ) x =
      ∫ t in Set.Ioi (0 : ℝ), f' t * f t := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [gradient_ofHalfLineFTC_ae hf hf' hftc] with t ht
    rw [ht, mul_comm]
  have hR : ∫ x in Set.Ioi (0 : ℝ), f' x * TauCeti.W1p.halfLineEval u x =
      ∫ t in Set.Ioi (0 : ℝ), f' t * f t := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [halfLineEval_ofHalfLineFTC_ae hf hf' hftc] with t ht
    rw [ht]
  rw [hL, hR, halfLineEval_ofHalfLineFTC hf hf' hftc le_rfl] at hibp
  linarith

/-- Half-line integration by parts over `[0, ∞)`: `∫ t in Ici 0, f' t * f t = -(f 0)^2 / 2`. -/
theorem integral_deriv_mul_self_Ici {f f' : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ici 0)))
    (hf' : MemLp f' 2 (volume.restrict (Set.Ici 0)))
    (hftc : ∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) :
    ∫ t in Set.Ici (0 : ℝ), f' t * f t = -(f 0) ^ 2 / 2 := by
  rw [← restrict_Ioi_zero_eq_restrict_Ici] at hf hf' ⊢
  exact integral_deriv_mul_self_Ioi hf hf' hftc

/-- In `L²([0, ∞))`, `⟪hf'.toLp f', hf.toLp f⟫_ℝ = -(f 0)^2 / 2`. -/
theorem inner_toLp_deriv_self {f f' : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ici 0)))
    (hf' : MemLp f' 2 (volume.restrict (Set.Ici 0)))
    (hftc : ∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) :
    ⟪hf'.toLp f', hf.toLp f⟫_ℝ = -(f 0) ^ 2 / 2 := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun t ↦ ⟪(hf'.toLp f') t, (hf.toLp f) t⟫_ℝ) =ᵐ[volume.restrict (Set.Ici 0)]
      (fun t ↦ f' t * f t) := by
    filter_upwards [hf'.coeFn_toLp, hf.coeFn_toLp] with t ht₁ ht₂
    rw [ht₁, ht₂, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [MeasureTheory.integral_congr_ae hae]
  exact integral_deriv_mul_self_Ici hf hf' hftc

/-- In `L²([0, ∞))`, `⟪hf.toLp f + hf'.toLp f', hf.toLp f⟫_ℝ = ‖hf.toLp f‖^2 - (f 0)^2 / 2`. -/
theorem inner_toLp_add_deriv_self {f f' : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ici 0)))
    (hf' : MemLp f' 2 (volume.restrict (Set.Ici 0)))
    (hftc : ∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) :
    ⟪hf.toLp f + hf'.toLp f', hf.toLp f⟫_ℝ = ‖hf.toLp f‖ ^ 2 - (f 0) ^ 2 / 2 := by
  rw [inner_add_left, real_inner_self_eq_norm_sq, inner_toLp_deriv_self hf hf' hftc]
  ring

/-- When `f 0 = 0`, `⟪hf.toLp f + hf'.toLp f', hf.toLp f⟫_ℝ = ‖hf.toLp f‖^2` in `L²([0, ∞))`. -/
theorem inner_toLp_add_deriv_self_of_zero {f f' : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ici 0)))
    (hf' : MemLp f' 2 (volume.restrict (Set.Ici 0)))
    (hf0 : f 0 = 0) (hftc : ∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) :
    ⟪hf.toLp f + hf'.toLp f', hf.toLp f⟫_ℝ = ‖hf.toLp f‖ ^ 2 := by
  rw [inner_toLp_add_deriv_self hf hf' hftc, hf0]; ring

/-- In `L²([0, ∞))`, `⟪hf.toLp f - hf'.toLp f', hf.toLp f⟫_ℝ = ‖hf.toLp f‖^2 + (f 0)^2 / 2`. -/
theorem inner_toLp_sub_deriv_self {f f' : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ici 0)))
    (hf' : MemLp f' 2 (volume.restrict (Set.Ici 0)))
    (hftc : ∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) :
    ⟪hf.toLp f - hf'.toLp f', hf.toLp f⟫_ℝ = ‖hf.toLp f‖ ^ 2 + (f 0) ^ 2 / 2 := by
  rw [inner_sub_left, real_inner_self_eq_norm_sq, inner_toLp_deriv_self hf hf' hftc]
  ring

/-- In `L²((0, ∞))`, every `u ∈ H¹(0, ∞)` satisfies
`⟪TauCeti.W1p.gradient u, TauCeti.W1p.value u⟫_ℝ = -(TauCeti.W1p.halfLineEval u 0)^2 / 2`. -/
theorem inner_gradient_value_eq (u : TauCeti.W1p volume TauCeti.W1p.halfLineOpens 2) :
    ⟪TauCeti.W1p.gradient u, TauCeti.W1p.value u⟫_ℝ =
      -(TauCeti.W1p.halfLineEval u 0) ^ 2 / 2 := by
  have hf : MemLp (TauCeti.W1p.halfLineEval u) 2 (volume.restrict (Set.Ioi 0)) :=
    (Lp.memLp (TauCeti.W1p.value u)).ae_eq (TauCeti.W1p.value_ae_eq_halfLineEval u)
  have hf' : MemLp (TauCeti.W1p.gradient u : ℝ → ℝ) 2 (volume.restrict (Set.Ioi 0)) :=
    Lp.memLp (TauCeti.W1p.gradient u)
  have hftc : ∀ t ≥ 0, TauCeti.W1p.halfLineEval u t - TauCeti.W1p.halfLineEval u 0 =
      ∫ x in (0)..t, (TauCeti.W1p.gradient u : ℝ → ℝ) x :=
    fun t ht ↦ TauCeti.W1p.halfLineEval_sub_eq_integral_gradient u le_rfl ht
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun t ↦ ⟪(TauCeti.W1p.gradient u : ℝ → ℝ) t,
        (TauCeti.W1p.value u : ℝ → ℝ) t⟫_ℝ) =ᵐ[volume.restrict (Set.Ioi 0)]
      (fun t ↦ (TauCeti.W1p.gradient u : ℝ → ℝ) t * TauCeti.W1p.halfLineEval u t) := by
    filter_upwards [TauCeti.W1p.value_ae_eq_halfLineEval u] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]
  change ∫ t in Set.Ioi (0 : ℝ),
      ⟪(TauCeti.W1p.gradient u : ℝ → ℝ) t, (TauCeti.W1p.value u : ℝ → ℝ) t⟫_ℝ =
    -(TauCeti.W1p.halfLineEval u 0) ^ 2 / 2
  rw [MeasureTheory.integral_congr_ae hae]
  exact integral_deriv_mul_self_Ioi hf hf' hftc

/-! ### Strong monotonicity of $I \pm \frac{d}{dt}$ and resolvent cocoercivity -/

/-- Set-valued operator `I - d/dt` on `L²([0, ∞))` with full domain `H¹([0, ∞))`. -/
def halfLineIdSubDerivOp
    (v : Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))) :
    Set (Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))) :=
  {w | ∃ (f f' : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Set.Ici (0 : ℝ))))
    (hf' : MemLp f' 2 (volume.restrict (Set.Ici (0 : ℝ)))),
    (∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) ∧
      v = hf.toLp f ∧ w = hf.toLp f - hf'.toLp f'}

/-- Definitional unfolding of `SobolevSpace.halfLineIdSubDerivOp`. -/
theorem halfLineIdSubDerivOp_def (v : Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))) :
    halfLineIdSubDerivOp v =
      {w | ∃ (f f' : ℝ → ℝ)
        (hf : MemLp f 2 (volume.restrict (Set.Ici (0 : ℝ))))
        (hf' : MemLp f' 2 (volume.restrict (Set.Ici (0 : ℝ)))),
        (∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) ∧
          v = hf.toLp f ∧ w = hf.toLp f - hf'.toLp f'} := by
  unfold halfLineIdSubDerivOp; rfl

/-- Membership characterization for `SobolevSpace.halfLineIdSubDerivOp`. -/
@[simp, grind =] theorem mem_halfLineIdSubDerivOp_iff
    {v w : Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))} :
    w ∈ halfLineIdSubDerivOp v ↔
      ∃ (f f' : ℝ → ℝ)
        (hf : MemLp f 2 (volume.restrict (Set.Ici (0 : ℝ))))
        (hf' : MemLp f' 2 (volume.restrict (Set.Ici (0 : ℝ)))),
        (∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) ∧
          v = hf.toLp f ∧ w = hf.toLp f - hf'.toLp f' := by
  unfold halfLineIdSubDerivOp; exact Iff.rfl

/-- The effective domain of `halfLineIdSubDerivOp` coincides with the `H¹(0, ∞)` subspace of
`L²([0, ∞))`. -/
theorem effectiveDomain_halfLineIdSubDerivOp_iff
    {v : Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))} :
    v ∈ MonotoneOperator.effectiveDomain halfLineIdSubDerivOp ↔
      ∃ u : TauCeti.W1p volume TauCeti.W1p.halfLineOpens 2,
        (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ici (0 : ℝ))] v := by
  constructor
  · rintro ⟨_, f, f', hf, hf', hftc, rfl, _⟩
    have hf₀ : MemLp f 2 (volume.restrict (Set.Ioi 0)) :=
      restrict_Ioi_zero_eq_restrict_Ici ▸ hf
    have hf'₀ : MemLp f' 2 (volume.restrict (Set.Ioi 0)) :=
      restrict_Ioi_zero_eq_restrict_Ici ▸ hf'
    refine ⟨ofHalfLineFTC hf₀ hf'₀ hftc, ?_⟩
    have hval : (TauCeti.W1p.value (ofHalfLineFTC hf₀ hf'₀ hftc) : ℝ → ℝ) =ᵐ[volume.restrict
        (Set.Ici (0 : ℝ))] f :=
      restrict_Ioi_zero_eq_restrict_Ici ▸ value_ofHalfLineFTC_ae hf₀ hf'₀ hftc
    exact hval.trans hf.coeFn_toLp.symm
  · rintro ⟨u, huv⟩
    have hf₀ : MemLp (TauCeti.W1p.halfLineEval u) 2 (volume.restrict (Set.Ioi 0)) :=
      (Lp.memLp (TauCeti.W1p.value u)).ae_eq (TauCeti.W1p.value_ae_eq_halfLineEval u)
    have hf : MemLp (TauCeti.W1p.halfLineEval u) 2 (volume.restrict (Set.Ici (0 : ℝ))) :=
      restrict_Ioi_zero_eq_restrict_Ici ▸ hf₀
    have hf' : MemLp (TauCeti.W1p.gradient u : ℝ → ℝ) 2 (volume.restrict (Set.Ici (0 : ℝ))) :=
      restrict_Ioi_zero_eq_restrict_Ici ▸ Lp.memLp (TauCeti.W1p.gradient u)
    have hv : v = hf.toLp (TauCeti.W1p.halfLineEval u) := by
      refine Lp.ext (huv.symm.trans ?_)
      have hval : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ici (0 : ℝ))]
          TauCeti.W1p.halfLineEval u :=
        restrict_Ioi_zero_eq_restrict_Ici ▸ TauCeti.W1p.value_ae_eq_halfLineEval u
      exact hval.trans hf.coeFn_toLp.symm
    exact ⟨hf.toLp _ - hf'.toLp _, TauCeti.W1p.halfLineEval u,
      (TauCeti.W1p.gradient u : ℝ → ℝ), hf, hf',
      fun t ht ↦ TauCeti.W1p.halfLineEval_sub_eq_integral_gradient u le_rfl ht, hv, rfl⟩

/-- `I - d/dt` with domain `H¹([0, ∞))` is `1`-strongly monotone on `L²([0, ∞))`. -/
theorem isSetStronglyMonotone_halfLineIdSubDerivOp :
    MonotoneOperator.IsSetStronglyMonotone 1 halfLineIdSubDerivOp := by
  rintro v₁ v₂ w₁ w₂ ⟨f₁, f₁', hf₁, hf₁', hftc₁, rfl, rfl⟩
    ⟨f₂, f₂', hf₂, hf₂', hftc₂, rfl, rfl⟩
  let g := f₁ - f₂
  let g' := f₁' - f₂'
  have hg : MemLp g 2 (volume.restrict (Set.Ici (0 : ℝ))) := hf₁.sub hf₂
  have hg' : MemLp g' 2 (volume.restrict (Set.Ici (0 : ℝ))) := hf₁'.sub hf₂'
  have hftc : ∀ t ≥ 0, g t - g 0 = ∫ x in (0)..t, g' x := fun t ht ↦ by
    dsimp only [g, g', Pi.sub_apply]
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_of_memLp_Ioi (restrict_Ioi_zero_eq_restrict_Ici ▸ hf₁') le_rfl ht)
      (intervalIntegrable_of_memLp_Ioi (restrict_Ioi_zero_eq_restrict_Ici ▸ hf₂') le_rfl ht)]
    linarith [hftc₁ t ht, hftc₂ t ht]
  have hw_sub : (hf₁.toLp f₁ - hf₁'.toLp f₁') - (hf₂.toLp f₂ - hf₂'.toLp f₂') =
      hg.toLp g - hg'.toLp g' := by
    rw [show (hf₁.toLp f₁ - hf₁'.toLp f₁') - (hf₂.toLp f₂ - hf₂'.toLp f₂') =
        (hf₁.toLp f₁ - hf₂.toLp f₂) - (hf₁'.toLp f₁' - hf₂'.toLp f₂') by abel,
      ← hf₁.toLp_sub hf₂, ← hf₁'.toLp_sub hf₂']
  rw [← hf₁.toLp_sub hf₂, hw_sub, real_inner_comm, inner_toLp_sub_deriv_self hg hg' hftc, one_mul]
  linarith [sq_nonneg (g 0)]

/-- `(I - d/dt)⁻¹` is `1`-cocoercive on `L²([0, ∞))`. -/
theorem isSetCocoercive_opInv_halfLineIdSubDerivOp :
    MonotoneOperator.IsSetCocoercive 1 (MonotoneOperator.opInv halfLineIdSubDerivOp) :=
  MonotoneOperator.isSetCocoercive_iff_isSetStronglyMonotone_opInv.mpr
    isSetStronglyMonotone_halfLineIdSubDerivOp

/-- Set-valued operator `I + d/dt` on `L²([0, ∞))` with homogeneous boundary domain
`H¹₀([0, ∞)) = {f ∈ H¹([0, ∞)) | f(0) = 0}`. -/
def halfLineIdAddDerivZeroOp
    (v : Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))) :
    Set (Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))) :=
  {w | ∃ (f f' : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Set.Ici (0 : ℝ))))
    (hf' : MemLp f' 2 (volume.restrict (Set.Ici (0 : ℝ)))),
    f 0 = 0 ∧ (∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) ∧
      v = hf.toLp f ∧ w = hf.toLp f + hf'.toLp f'}

/-- Definitional unfolding of `SobolevSpace.halfLineIdAddDerivZeroOp`. -/
theorem halfLineIdAddDerivZeroOp_def (v : Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))) :
    halfLineIdAddDerivZeroOp v =
      {w | ∃ (f f' : ℝ → ℝ)
        (hf : MemLp f 2 (volume.restrict (Set.Ici (0 : ℝ))))
        (hf' : MemLp f' 2 (volume.restrict (Set.Ici (0 : ℝ)))),
        f 0 = 0 ∧ (∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) ∧
          v = hf.toLp f ∧ w = hf.toLp f + hf'.toLp f'} := by
  unfold halfLineIdAddDerivZeroOp; rfl

/-- Membership characterization for `SobolevSpace.halfLineIdAddDerivZeroOp`. -/
@[simp, grind =] theorem mem_halfLineIdAddDerivZeroOp_iff
    {v w : Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))} :
    w ∈ halfLineIdAddDerivZeroOp v ↔
      ∃ (f f' : ℝ → ℝ)
        (hf : MemLp f 2 (volume.restrict (Set.Ici (0 : ℝ))))
        (hf' : MemLp f' 2 (volume.restrict (Set.Ici (0 : ℝ)))),
        f 0 = 0 ∧ (∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) ∧
          v = hf.toLp f ∧ w = hf.toLp f + hf'.toLp f' := by
  unfold halfLineIdAddDerivZeroOp; exact Iff.rfl

/-- `I + d/dt` with domain `H¹₀([0, ∞))` is `1`-strongly monotone on `L²([0, ∞))`. -/
theorem isSetStronglyMonotone_halfLineIdAddDerivZeroOp :
    MonotoneOperator.IsSetStronglyMonotone 1 halfLineIdAddDerivZeroOp := by
  rintro v₁ v₂ w₁ w₂ ⟨f₁, f₁', hf₁, hf₁', hf₁0, hftc₁, rfl, rfl⟩
    ⟨f₂, f₂', hf₂, hf₂', hf₂0, hftc₂, rfl, rfl⟩
  let g := f₁ - f₂
  let g' := f₁' - f₂'
  have hg : MemLp g 2 (volume.restrict (Set.Ici (0 : ℝ))) := hf₁.sub hf₂
  have hg' : MemLp g' 2 (volume.restrict (Set.Ici (0 : ℝ))) := hf₁'.sub hf₂'
  have hg0 : g 0 = 0 := by simp [g, hf₁0, hf₂0]
  have hftc : ∀ t ≥ 0, g t - g 0 = ∫ x in (0)..t, g' x := fun t ht ↦ by
    dsimp only [g, g', Pi.sub_apply]
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_of_memLp_Ioi (restrict_Ioi_zero_eq_restrict_Ici ▸ hf₁') le_rfl ht)
      (intervalIntegrable_of_memLp_Ioi (restrict_Ioi_zero_eq_restrict_Ici ▸ hf₂') le_rfl ht)]
    linarith [hftc₁ t ht, hftc₂ t ht]
  have hw_sub : (hf₁.toLp f₁ + hf₁'.toLp f₁') - (hf₂.toLp f₂ + hf₂'.toLp f₂') =
      hg.toLp g + hg'.toLp g' := by
    rw [show (hf₁.toLp f₁ + hf₁'.toLp f₁') - (hf₂.toLp f₂ + hf₂'.toLp f₂') =
        (hf₁.toLp f₁ - hf₂.toLp f₂) + (hf₁'.toLp f₁' - hf₂'.toLp f₂') by abel,
      ← hf₁.toLp_sub hf₂, ← hf₁'.toLp_sub hf₂']
  rw [← hf₁.toLp_sub hf₂, hw_sub, real_inner_comm,
    inner_toLp_add_deriv_self_of_zero hg hg' hg0 hftc, one_mul]

/-- `(I + d/dt)⁻¹` on `H¹₀([0, ∞))` is `1`-cocoercive on `L²([0, ∞))`. -/
theorem isSetCocoercive_opInv_halfLineIdAddDerivZeroOp :
    MonotoneOperator.IsSetCocoercive 1 (MonotoneOperator.opInv halfLineIdAddDerivZeroOp) :=
  MonotoneOperator.isSetCocoercive_iff_isSetStronglyMonotone_opInv.mpr
    isSetStronglyMonotone_halfLineIdAddDerivZeroOp

/-! ### Exponentially damped $e^{-a t}$ Sobolev witnesses ($a > 0$) -/

private lemma exp_neg_mul_sq (a t : ℝ) :
    (Real.exp (-a * t)) ^ 2 = Real.exp ((-2 * a) * t) := by
  rw [sq, ← Real.exp_add]; congr 1; ring

/-- For `a > 0`, `t ↦ Real.exp (-a * t)` belongs to `L²((0, ∞))`. -/
theorem memLp_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    MemLp (fun t : ℝ ↦ Real.exp (-a * t)) 2 (volume.restrict (Set.Ioi 0)) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  change IntegrableOn (fun t : ℝ ↦ (Real.exp (-a * t)) ^ 2) (Set.Ioi 0)
  simpa only [exp_neg_mul_sq] using integrableOn_exp_mul_Ioi (by linarith : -2 * a < 0) 0

/-- For `a > 0`, `t ↦ Real.exp (-a * t)` belongs to `L²([0, ∞))`. -/
theorem memLp_exp_neg_mul_Ici {a : ℝ} (ha : 0 < a) :
    MemLp (fun t : ℝ ↦ Real.exp (-a * t)) 2 (volume.restrict (Set.Ici 0)) :=
  restrict_Ioi_zero_eq_restrict_Ici ▸ memLp_exp_neg_mul_Ioi ha

/-- For `a > 0`, `t ↦ -a * Real.exp (-a * t)` belongs to `L²((0, ∞))`. -/
theorem memLp_neg_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    MemLp (fun t : ℝ ↦ -a * Real.exp (-a * t)) 2 (volume.restrict (Set.Ioi 0)) :=
  (memLp_exp_neg_mul_Ioi ha).const_mul (-a)

/-- Pointwise derivative of `t ↦ Real.exp (-a * t)` on `ℝ`. -/
theorem hasDerivAt_exp_neg_mul (a t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x)) (-a * Real.exp (-a * t)) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -a * x) (-a) t := by
    simpa using (hasDerivAt_id t).const_mul (-a)
  exact hlin.exp.congr_deriv (by ring)

/-- Fundamental theorem of calculus relation for `t ↦ Real.exp (-a * t)`. -/
theorem exp_neg_mul_sub_eq_integral (a t : ℝ) :
    Real.exp (-a * t) - Real.exp (-a * 0) = ∫ x in (0 : ℝ)..t, -a * Real.exp (-a * x) :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_exp_neg_mul a x)
    (Continuous.intervalIntegrable (by fun_prop) 0 t)).symm

/-- Canonical Sobolev element in `TauCeti.W1p volume TauCeti.W1p.halfLineOpens 2` representing
`t ↦ Real.exp (-a * t)` for `a > 0`. -/
def expDecaySobolev {a : ℝ} (ha : 0 < a) :
    TauCeti.W1p volume TauCeti.W1p.halfLineOpens 2 :=
  ofHalfLineFTC (memLp_exp_neg_mul_Ioi ha) (memLp_neg_mul_exp_neg_mul_Ioi ha)
    fun t _ ↦ exp_neg_mul_sub_eq_integral a t

/-- Definitional unfolding of `SobolevSpace.expDecaySobolev`. -/
theorem expDecaySobolev_def {a : ℝ} (ha : 0 < a) :
    expDecaySobolev ha =
      ofHalfLineFTC (memLp_exp_neg_mul_Ioi ha) (memLp_neg_mul_exp_neg_mul_Ioi ha)
        fun t _ ↦ exp_neg_mul_sub_eq_integral a t := by
  unfold expDecaySobolev; rfl

/-- Evaluation of `TauCeti.W1p.halfLineEval (expDecaySobolev ha)` on `[0, ∞)`. -/
theorem halfLineEval_expDecaySobolev {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.W1p.halfLineEval (expDecaySobolev ha) t = Real.exp (-a * t) :=
  halfLineEval_ofHalfLineFTC (memLp_exp_neg_mul_Ioi ha) (memLp_neg_mul_exp_neg_mul_Ioi ha)
    (fun r _ ↦ exp_neg_mul_sub_eq_integral a r) ht

@[simp, grind =] theorem halfLineEval_expDecaySobolev_zero {a : ℝ} (ha : 0 < a) :
    TauCeti.W1p.halfLineEval (expDecaySobolev ha) 0 = 1 := by
  rw [halfLineEval_expDecaySobolev ha le_rfl, mul_zero, Real.exp_zero]

/-- Sharpness of the boundary condition `f(0) = 0`: without `f(0) = 0`, `I + d/dt` on full
`H¹([0, ∞))` fails monotonicity (e.g. `f(t) = exp (-2 * t)` gives `⟪f + f', f⟫ = -1/4 < 0`). -/
theorem not_isSetMonotone_halfLineIdAddDerivOp :
    ¬ MonotoneOperator.IsSetMonotone
      (fun v : Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ))) ↦
        {w | ∃ (f f' : ℝ → ℝ)
          (hf : MemLp f 2 (volume.restrict (Set.Ici (0 : ℝ))))
          (hf' : MemLp f' 2 (volume.restrict (Set.Ici (0 : ℝ)))),
          (∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) ∧
            v = hf.toLp f ∧ w = hf.toLp f + hf'.toLp f'}) := by
  intro hmono
  let f : ℝ → ℝ := fun t ↦ Real.exp (-2 * t)
  let f' : ℝ → ℝ := fun t ↦ -2 * Real.exp (-2 * t)
  have hf : MemLp f 2 (volume.restrict (Set.Ici (0 : ℝ))) :=
    memLp_exp_neg_mul_Ici (by norm_num)
  have hf' : MemLp f' 2 (volume.restrict (Set.Ici (0 : ℝ))) :=
    restrict_Ioi_zero_eq_restrict_Ici ▸ memLp_neg_mul_exp_neg_mul_Ioi (by norm_num)
  have hftc : ∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x :=
    fun t _ ↦ exp_neg_mul_sub_eq_integral 2 t
  have h0 : (0 : Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))) ∈
      {w | ∃ (g g' : ℝ → ℝ)
        (hg : MemLp g 2 (volume.restrict (Set.Ici (0 : ℝ))))
        (hg' : MemLp g' 2 (volume.restrict (Set.Ici (0 : ℝ)))),
        (∀ t ≥ 0, g t - g 0 = ∫ x in (0)..t, g' x) ∧
          (0 : Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))) = hg.toLp g ∧
          w = hg.toLp g + hg'.toLp g'} :=
    ⟨0, 0, MemLp.zero, MemLp.zero, fun _ _ ↦ by simp,
      (MemLp.toLp_zero _).symm, by rw [MemLp.toLp_zero, add_zero]⟩
  have h1 : hf.toLp f + hf'.toLp f' ∈
      {w | ∃ (g g' : ℝ → ℝ)
        (hg : MemLp g 2 (volume.restrict (Set.Ici (0 : ℝ))))
        (hg' : MemLp g' 2 (volume.restrict (Set.Ici (0 : ℝ)))),
        (∀ t ≥ 0, g t - g 0 = ∫ x in (0)..t, g' x) ∧
          hf.toLp f = hg.toLp g ∧ w = hg.toLp g + hg'.toLp g'} :=
    ⟨f, f', hf, hf', hftc, rfl, rfl⟩
  have hineq := hmono h1 h0
  simp only [sub_zero] at hineq
  have hnorm : ‖hf.toLp f‖ ^ 2 = 1 / 4 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hae : (fun t ↦ ⟪(hf.toLp f) t, (hf.toLp f) t⟫_ℝ) =ᵐ[volume.restrict (Set.Ici (0 : ℝ))]
        fun t ↦ Real.exp (-4 * t) := by
      filter_upwards [hf.coeFn_toLp] with t ht
      rw [ht, RCLike.inner_apply, conj_trivial, ← sq]
      simpa only [f] using by rw [exp_neg_mul_sq]; ring_nf
    rw [MeasureTheory.integral_congr_ae hae, ← restrict_Ioi_zero_eq_restrict_Ici,
      integral_exp_mul_Ioi (by norm_num : (-4 : ℝ) < 0) 0]
    norm_num
  have hval : ⟪hf.toLp f, hf.toLp f + hf'.toLp f'⟫_ℝ = -1 / 4 := by
    rw [real_inner_comm, inner_toLp_add_deriv_self hf hf' hftc, hnorm]
    have hf0 : f 0 = 1 := by simp [f]
    rw [hf0]; norm_num
  linarith

/-! ### Single-valuedness, `halfLineDerivZeroOp`, and SRG geometry on `H¹₀([0, ∞))` -/

private lemma toLp_deriv_eq_of_toLp_eq {f₁ f₁' f₂ f₂' : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Set.Ici (0 : ℝ))))
    (hf₁' : MemLp f₁' 2 (volume.restrict (Set.Ici (0 : ℝ))))
    (hftc₁ : ∀ t ≥ 0, f₁ t - f₁ 0 = ∫ x in (0)..t, f₁' x)
    (hf₂ : MemLp f₂ 2 (volume.restrict (Set.Ici (0 : ℝ))))
    (hf₂' : MemLp f₂' 2 (volume.restrict (Set.Ici (0 : ℝ))))
    (hftc₂ : ∀ t ≥ 0, f₂ t - f₂ 0 = ∫ x in (0)..t, f₂' x)
    (heq : hf₁.toLp f₁ = hf₂.toLp f₂) :
    hf₁'.toLp f₁' = hf₂'.toLp f₂' := by
  let u₁ := ofHalfLineFTC (restrict_Ioi_zero_eq_restrict_Ici ▸ hf₁)
    (restrict_Ioi_zero_eq_restrict_Ici ▸ hf₁') hftc₁
  let u₂ := ofHalfLineFTC (restrict_Ioi_zero_eq_restrict_Ici ▸ hf₂)
    (restrict_Ioi_zero_eq_restrict_Ici ▸ hf₂') hftc₂
  have hf_ae_ici : f₁ =ᵐ[volume.restrict (Set.Ici (0 : ℝ))] f₂ := by
    have h := hf₂.coeFn_toLp
    rw [← heq] at h
    exact hf₁.coeFn_toLp.symm.trans h
  have hf_ae : f₁ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f₂ :=
    restrict_Ioi_zero_eq_restrict_Ici ▸ hf_ae_ici
  have heval_eq : TauCeti.W1p.halfLineEval u₁ = TauCeti.W1p.halfLineEval u₂ := by
    funext x
    by_cases hx : 0 ≤ x
    · exact (halfLineEval_ofHalfLineFTC _ _ hftc₁ hx).trans
        (TauCeti.W1p.halfLineEval_eq_of_continuousOn_ae_eq u₂
          (continuousOn_of_halfLineFTC (restrict_Ioi_zero_eq_restrict_Ici ▸ hf₁') hftc₁)
          ((value_ofHalfLineFTC_ae _ _ hftc₂).trans hf_ae.symm) hx).symm
    · have hx' : x < 0 := lt_of_not_ge hx
      rw [TauCeti.W1p.halfLineEval_of_neg u₁ hx', TauCeti.W1p.halfLineEval_of_neg u₂ hx']
  have hu : u₁ = u₂ := TauCeti.W1p.halfLineEval_injective heval_eq
  have hgrad_ae_ioi : f₁' =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f₂' := by
    have h₁ : (TauCeti.W1p.gradient u₁ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f₁' :=
      gradient_ofHalfLineFTC_ae _ _ hftc₁
    have h₂ : (TauCeti.W1p.gradient u₂ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f₂' :=
      gradient_ofHalfLineFTC_ae _ _ hftc₂
    rw [← hu] at h₂
    exact h₁.symm.trans h₂
  have hgrad_ae : f₁' =ᵐ[volume.restrict (Set.Ici (0 : ℝ))] f₂' := by
    rw [← restrict_Ioi_zero_eq_restrict_Ici]
    exact hgrad_ae_ioi
  exact Lp.ext (hf₁'.coeFn_toLp.trans (hgrad_ae.trans hf₂'.coeFn_toLp.symm))

private lemma sub_ftc_of_halfLineFTC {f₁ f₁' f₂ f₂' : ℝ → ℝ}
    (hf₁' : MemLp f₁' 2 (volume.restrict (Set.Ici (0 : ℝ))))
    (hftc₁ : ∀ t ≥ 0, f₁ t - f₁ 0 = ∫ x in (0)..t, f₁' x)
    (hf₂' : MemLp f₂' 2 (volume.restrict (Set.Ici (0 : ℝ))))
    (hftc₂ : ∀ t ≥ 0, f₂ t - f₂ 0 = ∫ x in (0)..t, f₂' x) :
    ∀ t ≥ 0, (f₁ - f₂) t - (f₁ - f₂) 0 = ∫ x in (0)..t, (f₁' - f₂') x := fun t ht ↦ by
  dsimp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub
    (intervalIntegrable_of_memLp_Ioi (restrict_Ioi_zero_eq_restrict_Ici ▸ hf₁') le_rfl ht)
    (intervalIntegrable_of_memLp_Ioi (restrict_Ioi_zero_eq_restrict_Ici ▸ hf₂') le_rfl ht)]
  linarith [hftc₁ t ht, hftc₂ t ht]

/-- `halfLineIdSubDerivOp` is at most single-valued on `L²([0, ∞))`. -/
theorem isAtMostSingleValued_halfLineIdSubDerivOp :
    MonotoneOperator.IsAtMostSingleValued halfLineIdSubDerivOp := by
  intro v w₁ hw₁ w₂ hw₂
  obtain ⟨f₁, f₁', hf₁, hf₁', hftc₁, hv₁, rfl⟩ := mem_halfLineIdSubDerivOp_iff.mp hw₁
  obtain ⟨f₂, f₂', hf₂, hf₂', hftc₂, hv₂, rfl⟩ := mem_halfLineIdSubDerivOp_iff.mp hw₂
  have hfeq : hf₁.toLp f₁ = hf₂.toLp f₂ := hv₁.symm.trans hv₂
  rw [hfeq, toLp_deriv_eq_of_toLp_eq hf₁ hf₁' hftc₁ hf₂ hf₂' hftc₂ hfeq]

/-- `halfLineIdAddDerivZeroOp` is at most single-valued on `L²([0, ∞))`. -/
theorem isAtMostSingleValued_halfLineIdAddDerivZeroOp :
    MonotoneOperator.IsAtMostSingleValued halfLineIdAddDerivZeroOp := by
  intro v w₁ hw₁ w₂ hw₂
  obtain ⟨f₁, f₁', hf₁, hf₁', _, hftc₁, hv₁, rfl⟩ := mem_halfLineIdAddDerivZeroOp_iff.mp hw₁
  obtain ⟨f₂, f₂', hf₂, hf₂', _, hftc₂, hv₂, rfl⟩ := mem_halfLineIdAddDerivZeroOp_iff.mp hw₂
  have hfeq : hf₁.toLp f₁ = hf₂.toLp f₂ := hv₁.symm.trans hv₂
  rw [hfeq, toLp_deriv_eq_of_toLp_eq hf₁ hf₁' hftc₁ hf₂ hf₂' hftc₂ hfeq]

/-- The finite SRG of `I + d/dt` on `H¹₀([0, ∞))` lies on the vertical line `Re(z) = 1`. -/
theorem finiteSRG_halfLineIdAddDerivZeroOp_subset :
    MonotoneOperator.finiteSRG halfLineIdAddDerivZeroOp ⊆ {z : ℂ | z.re = 1} := by
  intro z hz
  obtain ⟨v₁, v₂, w₁, w₂, sgn, hw₁, hw₂, hv₁₂, rfl⟩ := MonotoneOperator.mem_finiteSRG_iff.mp hz
  change (MonotoneOperator.srgPoint w₁ w₂ v₁ v₂ sgn).re = 1
  rw [MonotoneOperator.srgPoint_re w₁ w₂ hv₁₂ sgn]
  obtain ⟨f₁, f₁', hf₁, hf₁', hf₁0, hftc₁, hv₁, rfl⟩ := mem_halfLineIdAddDerivZeroOp_iff.mp hw₁
  obtain ⟨f₂, f₂', hf₂, hf₂', hf₂0, hftc₂, hv₂, rfl⟩ := mem_halfLineIdAddDerivZeroOp_iff.mp hw₂
  rw [hv₁, hv₂] at hv₁₂ ⊢
  let g := f₁ - f₂
  let g' := f₁' - f₂'
  have hg : MemLp g 2 (volume.restrict (Set.Ici (0 : ℝ))) := hf₁.sub hf₂
  have hg' : MemLp g' 2 (volume.restrict (Set.Ici (0 : ℝ))) := hf₁'.sub hf₂'
  have hg0 : g 0 = 0 := by simp [g, hf₁0, hf₂0]
  have hw_sub : (hf₁.toLp f₁ + hf₁'.toLp f₁') - (hf₂.toLp f₂ + hf₂'.toLp f₂') =
      hg.toLp g + hg'.toLp g' := by
    rw [show (hf₁.toLp f₁ + hf₁'.toLp f₁') - (hf₂.toLp f₂ + hf₂'.toLp f₂') =
        (hf₁.toLp f₁ - hf₂.toLp f₂) + (hf₁'.toLp f₁' - hf₂'.toLp f₂') by abel,
      ← hf₁.toLp_sub hf₂, ← hf₁'.toLp_sub hf₂']
  have hne : ‖hg.toLp g‖ ^ 2 ≠ 0 := by
    rw [hf₁.toLp_sub hf₂]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv₁₂))
  rw [hw_sub, ← hf₁.toLp_sub hf₂,
    inner_toLp_add_deriv_self_of_zero hg hg' hg0 (sub_ftc_of_halfLineFTC hf₁' hftc₁ hf₂' hftc₂),
    div_self hne]

/-- Set-valued derivative operator `d/dt` on `L²([0, ∞))` with homogeneous boundary domain
`H¹₀([0, ∞)) = {f ∈ H¹([0, ∞)) | f(0) = 0}`. -/
def halfLineDerivZeroOp
    (v : Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))) :
    Set (Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))) :=
  {w | ∃ (f f' : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Set.Ici (0 : ℝ))))
    (hf' : MemLp f' 2 (volume.restrict (Set.Ici (0 : ℝ)))),
    f 0 = 0 ∧ (∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) ∧ v = hf.toLp f ∧ w = hf'.toLp f'}

/-- Definitional unfolding of `SobolevSpace.halfLineDerivZeroOp`. -/
theorem halfLineDerivZeroOp_def (v : Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))) :
    halfLineDerivZeroOp v =
      {w | ∃ (f f' : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Set.Ici (0 : ℝ))))
        (hf' : MemLp f' 2 (volume.restrict (Set.Ici (0 : ℝ)))),
        f 0 = 0 ∧ (∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) ∧
          v = hf.toLp f ∧ w = hf'.toLp f'} := by
  unfold halfLineDerivZeroOp; rfl

/-- Membership characterization for `SobolevSpace.halfLineDerivZeroOp`. -/
@[simp, grind =] theorem mem_halfLineDerivZeroOp_iff
    {v w : Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))} :
    w ∈ halfLineDerivZeroOp v ↔
      ∃ (f f' : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Set.Ici (0 : ℝ))))
        (hf' : MemLp f' 2 (volume.restrict (Set.Ici (0 : ℝ)))),
        f 0 = 0 ∧ (∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x) ∧
          v = hf.toLp f ∧ w = hf'.toLp f' := by
  unfold halfLineDerivZeroOp; exact Iff.rfl

/-- `halfLineDerivZeroOp` is at most single-valued on `L²([0, ∞))`. -/
theorem isAtMostSingleValued_halfLineDerivZeroOp :
    MonotoneOperator.IsAtMostSingleValued halfLineDerivZeroOp := by
  intro v w₁ hw₁ w₂ hw₂
  obtain ⟨f₁, f₁', hf₁, hf₁', _, hftc₁, hv₁, rfl⟩ := mem_halfLineDerivZeroOp_iff.mp hw₁
  obtain ⟨f₂, f₂', hf₂, hf₂', _, hftc₂, hv₂, rfl⟩ := mem_halfLineDerivZeroOp_iff.mp hw₂
  exact toLp_deriv_eq_of_toLp_eq hf₁ hf₁' hftc₁ hf₂ hf₂' hftc₂ (hv₁.symm.trans hv₂)

/-- Skew-symmetry inner-product identity for `d/dt` on `H¹₀([0, ∞))`: any two pairs
`(v₁, w₁)` and `(v₂, w₂)` in the graph of `halfLineDerivZeroOp` satisfy
`⟪w₁ - w₂, v₁ - v₂⟫_ℝ = 0`. -/
theorem inner_halfLineDerivZeroOp_eq_zero
    {v₁ v₂ w₁ w₂ : Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))}
    (hw₁ : w₁ ∈ halfLineDerivZeroOp v₁) (hw₂ : w₂ ∈ halfLineDerivZeroOp v₂) :
    ⟪w₁ - w₂, v₁ - v₂⟫_ℝ = 0 := by
  obtain ⟨f₁, f₁', hf₁, hf₁', hf₁0, hftc₁, rfl, rfl⟩ := mem_halfLineDerivZeroOp_iff.mp hw₁
  obtain ⟨f₂, f₂', hf₂, hf₂', hf₂0, hftc₂, rfl, rfl⟩ := mem_halfLineDerivZeroOp_iff.mp hw₂
  have hg0 : (f₁ - f₂) 0 = 0 := by simp [hf₁0, hf₂0]
  rw [← hf₁'.toLp_sub hf₂', ← hf₁.toLp_sub hf₂,
    inner_toLp_deriv_self (hf₁.sub hf₂) (hf₁'.sub hf₂')
      (sub_ftc_of_halfLineFTC hf₁' hftc₁ hf₂' hftc₂), hg0]
  ring

/-- `d/dt` with domain `H¹₀([0, ∞))` is monotone on `L²([0, ∞))`. -/
theorem isSetMonotone_halfLineDerivZeroOp :
    MonotoneOperator.IsSetMonotone halfLineDerivZeroOp := by
  intro v₁ v₂ w₁ w₂ hw₁ hw₂
  rw [real_inner_comm, inner_halfLineDerivZeroOp_eq_zero hw₁ hw₂]

/-- The finite SRG of `d/dt` on `H¹₀([0, ∞))` lies on the imaginary axis `Re(z) = 0`. -/
theorem finiteSRG_halfLineDerivZeroOp_subset :
    MonotoneOperator.finiteSRG halfLineDerivZeroOp ⊆ {z : ℂ | z.re = 0} := by
  intro z hz
  obtain ⟨v₁, v₂, w₁, w₂, sgn, hw₁, hw₂, hv₁₂, rfl⟩ := MonotoneOperator.mem_finiteSRG_iff.mp hz
  change (MonotoneOperator.srgPoint w₁ w₂ v₁ v₂ sgn).re = 0
  rw [MonotoneOperator.srgPoint_re w₁ w₂ hv₁₂ sgn, inner_halfLineDerivZeroOp_eq_zero hw₁ hw₂,
    zero_div]

/-- `I + d/dt` on `H¹₀([0, ∞))` equals the operator sum of `I` and `d/dt` on `H¹₀([0, ∞))`. -/
theorem halfLineIdAddDerivZeroOp_eq_opAdd :
    halfLineIdAddDerivZeroOp =
      MonotoneOperator.opAdd (MonotoneOperator.ofFun id) halfLineDerivZeroOp := by
  funext v; ext w
  rw [mem_halfLineIdAddDerivZeroOp_iff, MonotoneOperator.mem_opAdd_iff]
  constructor
  · rintro ⟨f, f', hf, hf', hf0, hftc, rfl, rfl⟩
    exact ⟨hf.toLp f, MonotoneOperator.mem_ofFun_iff.mpr rfl, hf'.toLp f',
      mem_halfLineDerivZeroOp_iff.mpr ⟨f, f', hf, hf', hf0, hftc, rfl, rfl⟩, rfl⟩
  · rintro ⟨u, hu, d, hd, rfl⟩
    rw [MonotoneOperator.mem_ofFun_iff] at hu; change u = v at hu; subst hu
    obtain ⟨f, f', hf, hf', hf0, hftc, hv, rfl⟩ := mem_halfLineDerivZeroOp_iff.mp hd
    exact ⟨f, f', hf, hf', hf0, hftc, hv, by rw [hv]⟩

/-! ### Surjectivity of `I + d/dt` and maximal monotonicity on `H¹₀([0, ∞))` -/

private lemma integrableOn_exp_mul_Icc (g : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Set.Ici (0 : ℝ)))) {t : ℝ} :
    IntegrableOn (fun x ↦ Real.exp x * g x) (Set.Icc 0 t) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hg_int : IntegrableOn g (Set.Icc 0 t) :=
    (hg.mono_measure (Measure.restrict_mono (fun _ (hx : _ ∈ Set.Icc (0 : ℝ) t) ↦ hx.1)
      le_rfl)).integrable Fact.out
  refine hg_int.bdd_mul (c := Real.exp t) Real.continuous_exp.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos x).le]
  exact Real.exp_le_exp.mpr hx.2

private lemma continuousOn_halfLineSolution (g : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Set.Ici (0 : ℝ)))) :
    ContinuousOn (fun t : ℝ ↦
      if 0 ≤ t then Real.exp (-t) * ∫ x in (0)..t, Real.exp x * g x else 0) (Set.Ici 0) := by
  intro t ht
  have hR : (0 : ℝ) < t + 1 := by linarith [mem_Ici.mp ht]
  have hint : IntegrableOn (fun x ↦ Real.exp x * g x) [[(0 : ℝ), t + 1]] := by
    rw [Set.uIcc_of_le hR.le]; exact integrableOn_exp_mul_Icc g hg
  have hprim : ContinuousOn (fun s ↦ ∫ x in (0)..s, Real.exp x * g x) (Set.Icc 0 (t + 1)) :=
    (Set.uIcc_of_le hR.le) ▸ intervalIntegral.continuousOn_primitive_interval hint
  have hcont : ContinuousOn (fun s ↦ Real.exp (-s) * ∫ x in (0)..s, Real.exp x * g x)
      (Set.Icc 0 (t + 1)) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.mul hprim
  have heq : ∀ s ∈ Set.Icc (0 : ℝ) (t + 1),
      (if 0 ≤ s then Real.exp (-s) * ∫ x in (0)..s, Real.exp x * g x else 0) =
        Real.exp (-s) * ∫ x in (0)..s, Real.exp x * g x := fun s hs ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hs.1 h
  have hmem : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici 0] t :=
    Filter.mem_of_superset
      (inter_mem_nhdsWithin (Set.Ici (0 : ℝ)) (Iio_mem_nhds (lt_add_one t)))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩
  have htcont := (hcont t ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin hmem
  refine htcont.congr_of_eventuallyEq ?_ (heq t ⟨mem_Ici.mp ht, by linarith⟩)
  filter_upwards [hmem] with s hs using heq s hs

private lemma sq_halfLineSolution_le (g : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Set.Ici (0 : ℝ)))) {t : ℝ} (ht : 0 ≤ t) :
    (Real.exp (-t) * ∫ x in (0)..t, Real.exp x * g x) ^ 2 ≤
      ∫ x in Set.Ioo (0 : ℝ) t, Real.exp (-(t - x)) * g x ^ 2 := by
  let μ := volume.restrict (Set.Ioo (0 : ℝ) t)
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hg_ioo : MemLp g 2 μ :=
    hg.mono_measure (Measure.restrict_mono (fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) t) ↦ hx.1.le) le_rfl)
  have ha_lp : MemLp (fun x : ℝ ↦ Real.exp (x / 2)) 2 μ := by
    refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (Real.exp (t / 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [hx.2])
  have hb_lp : MemLp (fun x : ℝ ↦ Real.exp (x / 2) * g x) 2 μ := by
    refine (hg_ioo.const_mul (Real.exp (t / 2))).norm.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg_ioo.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hx.2])) (abs_nonneg _)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq ha_lp hb_lp
  have hsplit : (fun x : ℝ ↦ Real.exp x * g x) =
      fun x : ℝ ↦ Real.exp (x / 2) * (Real.exp (x / 2) * g x) := by
    ext x; rw [← mul_assoc, ← Real.exp_add, show x / 2 + x / 2 = x by ring]
  have hexp_int : ∫ x in Set.Ioo (0 : ℝ) t, Real.exp (x / 2) ^ 2 ≤ Real.exp t := by
    have hsq : (fun x : ℝ ↦ Real.exp (x / 2) ^ 2) = fun x : ℝ ↦ Real.exp x := by
      ext x; rw [sq, ← Real.exp_add, show x / 2 + x / 2 = x by ring]
    have hftc : ∫ x in (0 : ℝ)..t, Real.exp x = Real.exp t - Real.exp 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_exp x)
        (Real.continuous_exp.intervalIntegrable 0 t)
    rw [hsq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht, hftc,
      Real.exp_zero]
    linarith
  have hsq_eq : (fun x : ℝ ↦ (Real.exp (x / 2) * g x) ^ 2) = fun x : ℝ ↦ Real.exp x * g x ^ 2 := by
    ext x; rw [mul_pow, sq (Real.exp (x / 2)), ← Real.exp_add, show x / 2 + x / 2 = x by ring]
  have hmain : (∫ x in (0 : ℝ)..t, Real.exp x * g x) ^ 2 ≤
      Real.exp t * ∫ x in Set.Ioo (0 : ℝ) t, Real.exp x * g x ^ 2 := by
    rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo, hsplit]
    refine hcs.trans ?_
    rw [← hsq_eq]
    exact mul_le_mul_of_nonneg_right hexp_int (integral_nonneg fun _ ↦ sq_nonneg _)
  calc
    (Real.exp (-t) * ∫ x in (0)..t, Real.exp x * g x) ^ 2
        = Real.exp (-t) ^ 2 * (∫ x in (0)..t, Real.exp x * g x) ^ 2 := by rw [mul_pow]
    _ ≤ Real.exp (-t) ^ 2 * (Real.exp t * ∫ x in Set.Ioo (0 : ℝ) t, Real.exp x * g x ^ 2) :=
        mul_le_mul_of_nonneg_left hmain (sq_nonneg _)
    _ = Real.exp (-t) * ∫ x in Set.Ioo (0 : ℝ) t, Real.exp x * g x ^ 2 := by
        rw [← mul_assoc, sq, ← Real.exp_add, ← Real.exp_add, show -t + -t + t = -t by ring]
    _ = ∫ x in Set.Ioo (0 : ℝ) t, Real.exp (-t) * (Real.exp x * g x ^ 2) :=
        (MeasureTheory.integral_const_mul _ _).symm
    _ = ∫ x in Set.Ioo (0 : ℝ) t, Real.exp (-(t - x)) * g x ^ 2 := by
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrableOn_exp_neg_sub_mul_sq_Ioo (g : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Set.Ici (0 : ℝ)))) (t : ℝ) :
    IntegrableOn (fun x ↦ Real.exp (-(t - x)) * g x ^ 2) (Set.Ioo 0 t) := by
  have hsq_ioo : IntegrableOn (fun x ↦ g x ^ 2) (Set.Ioo (0 : ℝ) t) :=
    hg.integrable_sq.mono_measure
      (Measure.restrict_mono (fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) t) ↦ hx.1.le) le_rfl)
  refine hsq_ioo.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_zero ▸ Real.exp_le_exp.mpr (by linarith [hx.2])

private lemma memLp_halfLineSolution (g : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Set.Ici (0 : ℝ)))) (hg_meas : Measurable g) :
    MemLp (fun t : ℝ ↦
      if 0 ≤ t then Real.exp (-t) * ∫ x in (0)..t, Real.exp x * g x else 0)
      2 (volume.restrict (Set.Ici (0 : ℝ))) := by
  let f : ℝ → ℝ := fun t ↦
    if 0 ≤ t then Real.exp (-t) * ∫ x in (0)..t, Real.exp x * g x else 0
  have hf_cont : ContinuousOn f (Set.Ici 0) := continuousOn_halfLineSolution g hg
  rw [memLp_two_iff_integrable_sq (hf_cont.aestronglyMeasurable measurableSet_Ici)]
  refine ⟨(hf_cont.pow 2).aestronglyMeasurable measurableSet_Ici,
    (hasFiniteIntegral_def _ _).mpr ?_⟩
  rw [show (fun t : ℝ ↦ ‖f t ^ 2‖ₑ) = fun t ↦ ENNReal.ofReal (f t ^ 2) from
      funext fun _ ↦ Real.eNorm_of_nonneg (sq_nonneg _),
    ← restrict_Ioi_zero_eq_restrict_Ici]
  let K : ℝ → ℝ → ℝ≥0∞ := fun t x ↦
    if x < t then ENNReal.ofReal (Real.exp (-(t - x)) * g x ^ 2) else 0
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (f t ^ 2) ≤ ∫⁻ x in Set.Ioi (0 : ℝ), K t x := by
    intro t ht
    have hsq : f t ^ 2 ≤ ∫ x in Set.Ioo (0 : ℝ) t, Real.exp (-(t - x)) * g x ^ 2 := by
      simpa only [f, ht.le, ↓reduceIte] using sq_halfLineSolution_le g hg ht.le
    have hof := ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_sub_mul_sq_Ioo g hg t)
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    refine (ENNReal.ofReal_le_ofReal hsq).trans_eq ?_
    have hsub : Set.Iio t ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) t := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi, Set.mem_Ioo, and_comm]
    rw [hof, ← hsub, ← setLIntegral_indicator (t := Set.Ioi (0 : ℝ)) measurableSet_Iio]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    by_cases hxt : x < t
    · simp only [K, hxt, ↓reduceIte, Set.indicator_of_mem (Set.mem_Iio.mpr hxt)]
    · simp only [K, hxt, ↓reduceIte, Set.indicator_of_notMem (Set.mem_Iio.not.mpr hxt)]
  have hK_meas : Measurable (Function.uncurry K) := by
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
    exact ((Real.continuous_exp.measurable.comp (measurable_fst.sub measurable_snd).neg).mul
      ((hg_meas.comp measurable_snd).pow_const 2)).ennreal_ofReal
  have hswap : ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x in Set.Ioi (0 : ℝ), K t x =
      ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), K t x :=
    lintegral_lintegral_swap hK_meas.aemeasurable
  have hinner : ∀ x ∈ Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), K t x =
    ENNReal.ofReal (g x ^ 2) := by
    intro x hx
    have hsub : Set.Ioi x ∩ Set.Ioi (0 : ℝ) = Set.Ioi x := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx.trans h⟩⟩
    have hkind : EqOn (K · x)
        ((Set.Ioi x).indicator fun t ↦
          ENNReal.ofReal (Real.exp (-(t - x))) * ENNReal.ofReal (g x ^ 2))
        (Set.Ioi (0 : ℝ)) := by
      intro t _; by_cases hxt : x < t
      · simp only [K, hxt, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ioi.mpr hxt),
          ENNReal.ofReal_mul (Real.exp_pos _).le]
      · simp only [K, hxt, ↓reduceIte, Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hxt)]
    have hmeas : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(t - x)))) :=
      (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).measurable.ennreal_ofReal
    rw [setLIntegral_congr_fun measurableSet_Ioi hkind,
      setLIntegral_indicator (t := Set.Ioi (0 : ℝ)) measurableSet_Ioi, hsub,
      lintegral_mul_const _ hmeas]
    have hexp_int : ∫⁻ t in Set.Ioi x, ENNReal.ofReal (Real.exp (-(t - x))) = 1 := by
      have hfn : (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(t - x)))) =
          fun t : ℝ ↦ ENNReal.ofReal (Real.exp x * Real.exp (-1 * t)) := by
        ext t; congr 1; rw [← Real.exp_add]; congr 1; ring
      rw [hfn, ← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) x).const_mul (Real.exp x))
          (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
        MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) x,
        show Real.exp x * (-Real.exp (-1 * x) / -1) = 1 by
          rw [show -Real.exp (-1 * x) / -1 = Real.exp (-x) by rw [neg_mul, one_mul]; ring,
            ← Real.exp_add, add_neg_cancel, Real.exp_zero],
        ENNReal.ofReal_one]
    rw [hexp_int, one_mul]
  have hle : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (f t ^ 2) ≤
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (g x ^ 2) :=
    (setLIntegral_mono' measurableSet_Ioi hpt).trans_eq <| by
      rw [hswap, setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hfin := (hasFiniteIntegral_def _ _).mp hg.integrable_sq.hasFiniteIntegral
  rw [show (fun t : ℝ ↦ ‖g t ^ 2‖ₑ) = fun t ↦ ENNReal.ofReal (g t ^ 2) from
    funext fun _ ↦ Real.eNorm_of_nonneg (sq_nonneg _), ← restrict_Ioi_zero_eq_restrict_Ici] at hfin
  exact hle.trans_lt hfin

private lemma halfLineSolution_sub_eq_integral (g : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Set.Ici (0 : ℝ)))) (hg_meas : Measurable g) :
    let f : ℝ → ℝ := fun t ↦
      if 0 ≤ t then Real.exp (-t) * ∫ x in (0)..t, Real.exp x * g x else 0
    ∀ t ≥ 0, f t - f 0 = ∫ s in (0)..t, (g s - f s) := by
  intro f t ht
  rw [show f 0 = 0 by simp only [f, le_rfl, ↓reduceIte, intervalIntegral.integral_same, mul_zero],
    sub_zero]
  rcases eq_or_lt_of_le ht with rfl | _
  · simp [f]
  have hf_cont : ContinuousOn f (Set.Ici 0) := continuousOn_halfLineSolution g hg
  have hg_ii : IntervalIntegrable g volume 0 t :=
    intervalIntegrable_of_memLp_Ioi (restrict_Ioi_zero_eq_restrict_Ici ▸ hg) le_rfl ht
  have hf_ii : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (hf_cont.mono fun _ (hx : _ ∈ Set.Icc (0 : ℝ) t) ↦ hx.1).integrableOn_Icc
  rw [intervalIntegral.integral_sub hg_ii hf_ii]
  suffices hswap : ∫ s in (0)..t, f s = (∫ s in (0)..t, g s) - f t by linarith
  let ν := volume.restrict (Set.Ioo (0 : ℝ) t)
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hg_ioo : Integrable g ν :=
    (hg.mono_measure (Measure.restrict_mono (fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) t) ↦ hx.1.le)
      le_rfl)).integrable Fact.out
  let F : ℝ → ℝ → ℝ := fun s x ↦ if x < s then Real.exp (-(s - x)) * g x else 0
  have hF_meas : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      ((Real.continuous_exp.measurable.comp (measurable_fst.sub measurable_snd).neg).mul
        (hg_meas.comp measurable_snd)) measurable_const
  have hF_int : Integrable (Function.uncurry F) (ν.prod ν) := by
    refine (hg_ioo.norm.comp_snd ν).mono' hF_meas.stronglyMeasurable.aestronglyMeasurable ?_
    filter_upwards with p; dsimp only [Function.uncurry, F]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_zero ▸ Real.exp_le_exp.mpr (by linarith))
    · rw [norm_zero]; exact norm_nonneg _
  have hrow : ∀ s ∈ Set.Ioo (0 : ℝ) t, f s = ∫ x in Set.Ioo (0 : ℝ) t, F s x := by
    intro s hs
    have hsub : Set.Ioo (0 : ℝ) t ∩ Set.Iio s = Set.Ioo (0 : ℝ) s := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hs.2⟩, h2⟩⟩
    have hind : EqOn (F s)
        ((Set.Iio s).indicator fun x ↦ Real.exp (-(s - x)) * g x) (Set.Ioo (0 : ℝ) t) := by
      intro x _; by_cases hxs : x < s
      · simp only [F, hxs, ↓reduceIte, Set.indicator_of_mem (Set.mem_Iio.mpr hxs)]
      · simp only [F, hxs, ↓reduceIte, Set.indicator_of_notMem (Set.mem_Iio.not.mpr hxs)]
    rw [setIntegral_congr_fun measurableSet_Ioo hind,
      setIntegral_indicator measurableSet_Iio, hsub]
    dsimp only [f]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.1.le h,
      intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hcol : ∀ x ∈ Set.Ioo (0 : ℝ) t,
      ∫ s in Set.Ioo (0 : ℝ) t, F s x = g x - Real.exp (-t) * (Real.exp x * g x) := by
    intro x hx
    have hsub : Set.Ioo (0 : ℝ) t ∩ Set.Ioi x = Set.Ioo x t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hx.1.trans h1, h2⟩, h1⟩⟩
    have hind : EqOn (F · x)
        ((Set.Ioi x).indicator fun s ↦ Real.exp (x - s) * g x) (Set.Ioo (0 : ℝ) t) := by
      intro s _; by_cases hxs : x < s
      · simp only [F, hxs, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ioi.mpr hxs)]
        rw [show -(s - x) = x - s by ring]
      · simp only [F, hxs, ↓reduceIte, Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hxs)]
    have hker : ∫ s in Set.Ioo x t, Real.exp (x - s) = 1 - Real.exp (x - t) := by
      have hderiv : ∀ s ∈ Set.uIcc x t,
          HasDerivAt (fun r : ℝ ↦ -Real.exp (x - r)) (Real.exp (x - s)) s := fun s _ ↦
        ((hasDerivAt_id' s).const_sub x).exp.neg.congr_deriv (by ring)
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.2.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) x t), sub_self, Real.exp_zero]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hind,
      setIntegral_indicator measurableSet_Ioi, hsub,
      MeasureTheory.integral_mul_const, hker, sub_mul, one_mul,
      show Real.exp (x - t) * g x = Real.exp (-t) * (Real.exp x * g x) by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring]
  have hexp_ioo :
      IntegrableOn (fun x ↦ Real.exp (-t) * (Real.exp x * g x)) (Set.Ioo (0 : ℝ) t) :=
    ((integrableOn_exp_mul_Icc g hg).mono_set
      (fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) t) ↦ ⟨hx.1.le, hx.2.le⟩)).const_mul (Real.exp (-t))
  have hswap_int :
      ∫ s in Set.Ioo (0 : ℝ) t, ∫ x in Set.Ioo (0 : ℝ) t, F s x =
        ∫ x in Set.Ioo (0 : ℝ) t, ∫ s in Set.Ioo (0 : ℝ) t, F s x :=
    MeasureTheory.integral_integral_swap hF_int
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hrow, hswap_int,
    setIntegral_congr_fun measurableSet_Ioo hcol, MeasureTheory.integral_sub hg_ioo hexp_ioo,
    MeasureTheory.integral_const_mul]
  congr 1
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht]
  · dsimp only [f]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h,
      intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]

/-- Surjectivity of `I + d/dt` on `H¹₀([0, ∞))`: for every `i ∈ L²([0, ∞))`, the boundary-value
problem `v + v' = i, v(0) = 0` has an `H¹₀([0, ∞))` solution given by
`f(t) = e^{-t} ∫_0^t e^x i(x) dx`. -/
theorem exists_mem_halfLineIdAddDerivZeroOp
    (i : Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))) :
    ∃ v, i ∈ halfLineIdAddDerivZeroOp v := by
  let g : ℝ → ℝ := (i : ℝ → ℝ)
  have hg : MemLp g 2 (volume.restrict (Set.Ici (0 : ℝ))) := Lp.memLp i
  have hg_meas : Measurable g := (Lp.stronglyMeasurable i).measurable
  let f : ℝ → ℝ := fun t ↦ if 0 ≤ t then Real.exp (-t) * ∫ x in (0)..t, Real.exp x * g x else 0
  let f' : ℝ → ℝ := g - f
  have hf : MemLp f 2 (volume.restrict (Set.Ici (0 : ℝ))) := memLp_halfLineSolution g hg hg_meas
  have hf' : MemLp f' 2 (volume.restrict (Set.Ici (0 : ℝ))) := hg.sub hf
  have hf0 : f 0 = 0 := by
    simp only [f, le_rfl, ↓reduceIte, intervalIntegral.integral_same, mul_zero]
  have hi_eq : i = hf.toLp f + hf'.toLp f' := by
    refine Lp.ext ?_
    filter_upwards [hf.coeFn_toLp, hf'.coeFn_toLp, Lp.coeFn_add (hf.toLp f) (hf'.toLp f')] with
      t ht₁ ht₂ hadd
    rw [hadd, Pi.add_apply, ht₁, ht₂]; dsimp only [f', g, Pi.sub_apply]; ring
  exact ⟨hf.toLp f, mem_halfLineIdAddDerivZeroOp_iff.mpr
    ⟨f, f', hf, hf', hf0, halfLineSolution_sub_eq_integral g hg hg_meas, rfl, hi_eq⟩⟩

/-- The range of `I + d/dt` on `H¹₀([0, ∞))` is all of `L²([0, ∞))`. -/
theorem operatorRange_halfLineIdAddDerivZeroOp :
    MonotoneOperator.operatorRange halfLineIdAddDerivZeroOp = Set.univ := by
  ext i; simp only [MonotoneOperator.mem_operatorRange_iff, Set.mem_univ, iff_true]
  exact exists_mem_halfLineIdAddDerivZeroOp i

/-- The effective domain of `(I + d/dt)⁻¹` on `H¹₀([0, ∞))` is all of `L²([0, ∞))`. -/
theorem effectiveDomain_opInv_halfLineIdAddDerivZeroOp :
    MonotoneOperator.effectiveDomain (MonotoneOperator.opInv halfLineIdAddDerivZeroOp) =
      Set.univ := by
  rw [MonotoneOperator.effectiveDomain_opInv_eq_operatorRange,
    operatorRange_halfLineIdAddDerivZeroOp]

/-- `d/dt` with domain `H¹₀([0, ∞))` is maximally monotone on `L²([0, ∞))`. -/
theorem isMaximalMonotone_halfLineDerivZeroOp :
    MonotoneOperator.IsMaximalMonotone halfLineDerivZeroOp := by
  refine isSetMonotone_halfLineDerivZeroOp.isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
  obtain ⟨v, hv⟩ := exists_mem_halfLineIdAddDerivZeroOp y
  rw [halfLineIdAddDerivZeroOp_eq_opAdd, MonotoneOperator.mem_opAdd_iff] at hv
  obtain ⟨u, hu, w, hw, huw⟩ := hv
  rw [MonotoneOperator.mem_ofFun_iff] at hu
  refine ⟨v, ?_⟩
  rw [← huw, show u = v from hu, add_sub_cancel_left]
  exact hw

/-- `I + d/dt` with domain `H¹₀([0, ∞))` is maximally monotone on `L²([0, ∞))`. -/
theorem isMaximalMonotone_halfLineIdAddDerivZeroOp :
    MonotoneOperator.IsMaximalMonotone halfLineIdAddDerivZeroOp := by
  rw [halfLineIdAddDerivZeroOp_eq_opAdd, MonotoneOperator.opAdd_comm]
  have hmax := isMaximalMonotone_halfLineDerivZeroOp.add_continuousLinearMap
    (S := ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume.restrict (Set.Ici (0 : ℝ)))))
    fun x ↦ (real_inner_self_nonneg : 0 ≤ ⟪x, x⟫_ℝ)
  rwa [ContinuousLinearMap.coe_id'] at hmax

end SobolevSpace

namespace LaplaceTransform

/-! ### Complex Laplace integrability and first-derivative identity for $H^1(0, \infty)$ signals -/

/-- For `0 < s.re`, the complex exponential weight `t ↦ Complex.exp (-s * t)` lies in
`L²((0, ∞))`. -/
theorem memLp_cexp_neg_mul_Ioi {s : ℂ} (hs : 0 < s.re) :
    MemLp (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ))) 2 (volume.restrict (Set.Ioi 0)) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  have heq : (fun t : ℝ ↦ ‖Complex.exp (-s * (t : ℂ))‖ ^ 2) =
      fun t : ℝ ↦ Real.exp ((-2 * s.re) * t) := by
    ext t
    rw [Complex.norm_exp]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact integrableOn_exp_mul_Ioi (by linarith : -2 * s.re < 0) 0

/-- Any real function `g ∈ L²((0, ∞))` is Laplace-integrable against `Complex.exp (-s * t)` on
`(0, ∞)` whenever `0 < s.re`. -/
theorem integrableOn_cexp_neg_mul_of_memLp_Ioi {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioi 0))) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (g t : ℂ)) (Set.Ioi 0) :=
  (memLp_cexp_neg_mul_Ioi hs).integrable_mul (Complex.ofRealCLM.comp_memLp' hg)

private lemma hasDerivAt_cexp_neg_mul (s : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (-s * (r : ℂ)))
      (-s * Complex.exp (-s * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun r : ℝ ↦ -s * (r : ℂ)) (-s) t := by
    simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
  exact hlin.cexp.congr_deriv (by ring)

private lemma intervalIntegral_cexp_neg_mul_gradient_eq
    (u : TauCeti.W1p volume TauCeti.W1p.halfLineOpens 2) (s : ℂ) {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T,
        Complex.exp (-s * (t : ℂ)) * ((TauCeti.W1p.gradient u : ℝ → ℝ) t : ℂ) =
      Complex.exp (-s * (T : ℂ)) * (TauCeti.W1p.halfLineEval u T : ℂ) -
        (TauCeti.W1p.halfLineEval u 0 : ℂ) +
        s * ∫ t in (0 : ℝ)..T,
          Complex.exp (-s * (t : ℂ)) * (TauCeti.W1p.halfLineEval u t : ℂ) := by
  let hle : (⟨Set.Ioo 0 T, isOpen_Ioo⟩ : Opens ℝ) ≤ TauCeti.W1p.halfLineOpens :=
    fun _ hx ↦ hx.1
  let uT := TauCeti.W1p.restrictL hle u
  let w : ℝ → ℝ := fun t ↦ TauCeti.W1p.intervalRepresentativeL hT uT (projIcc 0 T hT.le t)
  let wC : ℝ → ℂ := fun t ↦ (w t : ℂ)
  let eC : ℝ → ℂ := fun t ↦ Complex.exp (-s * (t : ℂ))
  have hw_ac : AbsolutelyContinuousOnInterval w 0 T :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hT uT
  have hwC_ac : AbsolutelyContinuousOnInterval wC 0 T :=
    Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hw_ac
  have heC_ac : AbsolutelyContinuousOnInterval eC 0 T :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (by fun_prop) countable_empty (fun t _ ↦ hasDerivAt_cexp_neg_mul s t)
      (Continuous.intervalIntegrable (by fun_prop) 0 T)
  have hgrad_ae : ∀ᵐ t, t ∈ Set.uIoc 0 T →
      HasDerivAt wC (((TauCeti.W1p.gradient u : ℝ → ℝ) t : ℂ)) t := by
    have hgrad_rest := (ae_restrict_iff' measurableSet_Ioo).mp
      (TauCeti.W1p.gradient_restrictL_ae hle u)
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hT uT, hgrad_rest,
      volume.ae_ne T] with t hderiv hrest hneT ht
    have hderiv_t := hderiv ht
    rw [Set.uIoc_of_le hT.le] at ht
    have htIoo : t ∈ Set.Ioo 0 T := ⟨ht.1, lt_of_le_of_ne ht.2 hneT⟩
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hderiv_t
    dsimp only [uT] at h1
    rwa [hrest htIoo] at h1
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    heC_ac hwC_ac (Filter.Eventually.of_forall fun t _ ↦ hasDerivAt_cexp_neg_mul s t) hgrad_ae
  have hw_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, w t = TauCeti.W1p.halfLineEval u t := by
    have hae : w =ᵐ[volume.restrict (Set.Ioo 0 T)] TauCeti.W1p.halfLineEval u := by
      have hv1 := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hT uT
      have hv2 := TauCeti.W1p.value_restrictL_ae hle u
      have hv3 : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
          TauCeti.W1p.halfLineEval u :=
        ae_restrict_of_ae_restrict_of_subset (fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) T) ↦ hx.1)
          (TauCeti.W1p.value_ae_eq_halfLineEval u)
      exact (hv1.symm.trans (hv2.trans hv3))
    rw [restrict_Ioo_eq_restrict_Icc] at hae
    exact Measure.eqOn_Icc_of_ae_eq volume hT.ne hae
      ((TauCeti.W1p.intervalRepresentativeL hT uT).continuous.comp continuous_projIcc).continuousOn
      ((TauCeti.W1p.continuousOn_halfLineEval u).mono fun _ hx ↦ hx.1)
  have hw0 : wC 0 = (TauCeti.W1p.halfLineEval u 0 : ℂ) := by
    simp only [wC, hw_eq 0 ⟨le_rfl, hT.le⟩]
  have hwT : wC T = (TauCeti.W1p.halfLineEval u T : ℂ) := by
    simp only [wC, hw_eq T ⟨hT.le, le_rfl⟩]
  have he0 : eC 0 = 1 := by simp [eC]
  have hrhs : ∫ t in (0 : ℝ)..T, (-s * eC t) * wC t =
      -s * ∫ t in (0 : ℝ)..T, eC t * (TauCeti.W1p.halfLineEval u t : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    simp only [wC, hw_eq t ht]
    ring
  rw [hw0, hwT, he0, one_mul, hrhs] at hibp
  dsimp only [eC] at hibp
  linear_combination hibp

/-- First-derivative complex Laplace transform identity for any `u ∈ H¹(0, ∞)`:
`complexLaplace (gradient u) s = s * complexLaplace (halfLineEval u) s - halfLineEval u 0` for
all `0 < s.re`. -/
theorem complexLaplace_gradient_eq
    (u : TauCeti.W1p volume TauCeti.W1p.halfLineOpens 2) {s : ℂ} (hs : 0 < s.re) :
    complexLaplace (fun t ↦ ((TauCeti.W1p.gradient u : ℝ → ℝ) t : ℂ)) s =
      s * complexLaplace (fun t ↦ (TauCeti.W1p.halfLineEval u t : ℂ)) s -
        (TauCeti.W1p.halfLineEval u 0 : ℂ) := by
  have hu_lp : MemLp (TauCeti.W1p.halfLineEval u) 2 (volume.restrict (Set.Ioi 0)) :=
    (Lp.memLp (TauCeti.W1p.value u)).ae_eq (TauCeti.W1p.value_ae_eq_halfLineEval u)
  have hu_int : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ)) * (TauCeti.W1p.halfLineEval u t : ℂ)) (Set.Ioi 0) :=
    integrableOn_cexp_neg_mul_of_memLp_Ioi hu_lp hs
  have hg_int : IntegrableOn (fun t : ℝ ↦
      Complex.exp (-s * (t : ℂ)) * ((TauCeti.W1p.gradient u : ℝ → ℝ) t : ℂ)) (Set.Ioi 0) :=
    integrableOn_cexp_neg_mul_of_memLp_Ioi (Lp.memLp (TauCeti.W1p.gradient u)) hs
  have htend_lhs : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T,
      Complex.exp (-s * (t : ℂ)) * ((TauCeti.W1p.gradient u : ℝ → ℝ) t : ℂ)) atTop
      (𝓝 (complexLaplace (fun t ↦ ((TauCeti.W1p.gradient u : ℝ → ℝ) t : ℂ)) s)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hg_int tendsto_id
  have htend_int : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T,
      Complex.exp (-s * (t : ℂ)) * (TauCeti.W1p.halfLineEval u t : ℂ)) atTop
      (𝓝 (complexLaplace (fun t ↦ (TauCeti.W1p.halfLineEval u t : ℂ)) s)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hu_int tendsto_id
  have htend_exp : Tendsto (fun T : ℝ ↦ Complex.exp (-s * (T : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : Tendsto (fun T : ℝ ↦ Real.exp (-s.re * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    refine hre.congr fun T ↦ ?_
    rw [Complex.norm_exp]
    simp
  have htend_eval : Tendsto (fun T : ℝ ↦ (TauCeti.W1p.halfLineEval u T : ℂ)) atTop (𝓝 0) := by
    rw [← Complex.ofReal_zero]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (TauCeti.W1p.tendsto_halfLineEval_atTop u)
  have htend_bdry : Tendsto (fun T : ℝ ↦
      Complex.exp (-s * (T : ℂ)) * (TauCeti.W1p.halfLineEval u T : ℂ)) atTop (𝓝 0) := by
    rw [← zero_mul (0 : ℂ)]
    exact htend_exp.mul htend_eval
  have htend_rhs : Tendsto (fun T : ℝ ↦
      Complex.exp (-s * (T : ℂ)) * (TauCeti.W1p.halfLineEval u T : ℂ) -
        (TauCeti.W1p.halfLineEval u 0 : ℂ) +
        s * ∫ t in (0 : ℝ)..T,
          Complex.exp (-s * (t : ℂ)) * (TauCeti.W1p.halfLineEval u t : ℂ)) atTop
      (𝓝 (s * complexLaplace (fun t ↦ (TauCeti.W1p.halfLineEval u t : ℂ)) s -
        (TauCeti.W1p.halfLineEval u 0 : ℂ))) := by
    rw [show s * complexLaplace (fun t ↦ (TauCeti.W1p.halfLineEval u t : ℂ)) s -
          (TauCeti.W1p.halfLineEval u 0 : ℂ) =
        (0 : ℂ) - (TauCeti.W1p.halfLineEval u 0 : ℂ) +
          s * complexLaplace (fun t ↦ (TauCeti.W1p.halfLineEval u t : ℂ)) s by ring]
    exact (htend_bdry.sub_const (TauCeti.W1p.halfLineEval u 0 : ℂ)).add (htend_int.const_mul s)
  refine tendsto_nhds_unique_of_eventuallyEq htend_lhs htend_rhs ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact intervalIntegral_cexp_neg_mul_gradient_eq u s hT

/-- First-derivative complex Laplace transform identity for `L²((0, ∞))` FTC signals:
`complexLaplace f' s = s * complexLaplace f s - f 0` for all `0 < s.re`. -/
theorem complexLaplace_deriv_eq_of_ftc {f f' : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioi 0)))
    (hf' : MemLp f' 2 (volume.restrict (Set.Ioi 0)))
    (hftc : ∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x)
    {s : ℂ} (hs : 0 < s.re) :
    complexLaplace (fun t ↦ (f' t : ℂ)) s =
      s * complexLaplace (fun t ↦ (f t : ℂ)) s - (f 0 : ℂ) := by
  let u := SobolevSpace.ofHalfLineFTC hf hf' hftc
  have hL : complexLaplace (fun t ↦ ((TauCeti.W1p.gradient u : ℝ → ℝ) t : ℂ)) s =
      complexLaplace (fun t ↦ (f' t : ℂ)) s := by
    simp only [complexLaplace_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [SobolevSpace.gradient_ofHalfLineFTC_ae hf hf' hftc] with t ht
    rw [ht]
  have hR : complexLaplace (fun t ↦ (TauCeti.W1p.halfLineEval u t : ℂ)) s =
      complexLaplace (fun t ↦ (f t : ℂ)) s :=
    complexLaplace_congr_Ioi fun t ht ↦ by
      rw [SobolevSpace.halfLineEval_ofHalfLineFTC_of_mem_Ioi hf hf' hftc ht]
  have h0 : TauCeti.W1p.halfLineEval u 0 = f 0 :=
    SobolevSpace.halfLineEval_ofHalfLineFTC hf hf' hftc le_rfl
  simpa only [hL, hR, h0] using complexLaplace_gradient_eq u hs

/-- First-order RC admittance Laplace identity for `L²((0, ∞))` FTC signals:
`complexLaplace (f + f') s = (s + 1) * complexLaplace f s - f 0` for all `0 < s.re`. -/
theorem complexLaplace_add_deriv_eq_of_ftc {f f' : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioi 0)))
    (hf' : MemLp f' 2 (volume.restrict (Set.Ioi 0)))
    (hftc : ∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x)
    {s : ℂ} (hs : 0 < s.re) :
    complexLaplace (fun t ↦ ((f t + f' t : ℝ) : ℂ)) s =
      (s + 1) * complexLaplace (fun t ↦ (f t : ℂ)) s - (f 0 : ℂ) := by
  have hadd : (fun t ↦ ((f t + f' t : ℝ) : ℂ)) =
      (fun t ↦ (f t : ℂ)) + (fun t ↦ (f' t : ℂ)) := by
    ext t; simp
  rw [hadd, complexLaplace_add (integrableOn_cexp_neg_mul_of_memLp_Ioi hf hs)
      (integrableOn_cexp_neg_mul_of_memLp_Ioi hf' hs),
    complexLaplace_deriv_eq_of_ftc hf hf' hftc hs]
  ring

/-- Zero-initial-condition specialization of `complexLaplace_add_deriv_eq_of_ftc`:
when `f 0 = 0`, `complexLaplace (f + f') s = (s + 1) * complexLaplace f s` on `0 < s.re`. -/
theorem complexLaplace_add_deriv_eq_of_ftc_zero {f f' : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioi 0)))
    (hf' : MemLp f' 2 (volume.restrict (Set.Ioi 0)))
    (hf0 : f 0 = 0) (hftc : ∀ t ≥ 0, f t - f 0 = ∫ x in (0)..t, f' x)
    {s : ℂ} (hs : 0 < s.re) :
    complexLaplace (fun t ↦ ((f t + f' t : ℝ) : ℂ)) s =
      (s + 1) * complexLaplace (fun t ↦ (f t : ℂ)) s := by
  rw [complexLaplace_add_deriv_eq_of_ftc hf hf' hftc hs, hf0, Complex.ofReal_zero, sub_zero]

/-! ### Exponentially damped Laplace transform witness -/

/-- Explicit complex Laplace transform of `t ↦ Real.exp (-a * t)` (`a > 0`) on `0 < s.re`:
`complexLaplace (fun t ↦ (Real.exp (-a * t) : ℂ)) s = 1 / (s + a)`. -/
theorem complexLaplace_exp_neg_mul {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    complexLaplace (fun t : ℝ ↦ (Real.exp (-a * t) : ℂ)) s = 1 / (s + (a : ℂ)) := by
  have heq : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (Real.exp (-a * t) : ℂ)) =
      fun t : ℝ ↦ Complex.exp (-(s + (a : ℂ)) * (t : ℂ)) := by
    ext t; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [complexLaplace_def, heq,
    integral_exp_mul_complex_Ioi (a := -(s + (a : ℂ))) (by simp; linarith) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hne : s + (a : ℂ) ≠ 0 := by
    intro h0; have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre; linarith
  field_simp [hne]

/-- Explicit complex Laplace transform of the derivative `t ↦ -a * Real.exp (-a * t)` (`a > 0`)
on `0 < s.re`, obtained via `complexLaplace_deriv_eq_of_ftc`. -/
theorem complexLaplace_deriv_exp_neg_mul {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    complexLaplace (fun t : ℝ ↦ ((-a * Real.exp (-a * t) : ℝ) : ℂ)) s =
      s / (s + (a : ℂ)) - 1 := by
  rw [complexLaplace_deriv_eq_of_ftc (SobolevSpace.memLp_exp_neg_mul_Ioi ha)
      (SobolevSpace.memLp_neg_mul_exp_neg_mul_Ioi ha)
      (fun t _ ↦ SobolevSpace.exp_neg_mul_sub_eq_integral a t) hs,
    complexLaplace_exp_neg_mul ha hs, show (-a * 0 : ℝ) = 0 by ring, Real.exp_zero,
    Complex.ofReal_one]
  ring

/-- Combined intended-domain witness for `t ↦ Real.exp (-a * t)` (`a > 0`): half-line `L²`
membership, FTC relation, and explicit complex Laplace transform `1 / (s + a)` on `0 < s.re`. -/
theorem complexLaplace_exp_neg_mul_witness {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    MemLp (fun t : ℝ ↦ Real.exp (-a * t)) 2 (volume.restrict (Set.Ioi 0)) ∧
      (∀ t ≥ 0, Real.exp (-a * t) - Real.exp (-a * 0) =
        ∫ x in (0 : ℝ)..t, -a * Real.exp (-a * x)) ∧
      complexLaplace (fun t : ℝ ↦ (Real.exp (-a * t) : ℂ)) s = 1 / (s + (a : ℂ)) :=
  ⟨SobolevSpace.memLp_exp_neg_mul_Ioi ha,
    fun t _ ↦ SobolevSpace.exp_neg_mul_sub_eq_integral a t,
    complexLaplace_exp_neg_mul ha hs⟩

end LaplaceTransform
