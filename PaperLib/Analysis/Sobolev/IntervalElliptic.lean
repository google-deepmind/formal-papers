module

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.MeasureTheory.Function.L2Space.MeanZero

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# One-Dimensional Hilbert Sobolev Theory and Weak Elliptic Regularity on Bounded Intervals

This module builds reusable one-dimensional `L²` / `H¹` / `H²` Sobolev and weak elliptic
regularity infrastructure on a bounded open interval `(a, b)` (`a < b`), directly on top of
`Lp ℝ 2 (volume.restrict (Ioo a b))`, `MeasureTheory.Measure.meanZeroL2`, `TauCeti.W1p`,
`TauCeti.w1p0Submodule`, and `TauCeti.Wkp`:

1. **Zero-mean Hilbert subspace `H_*^1(a, b)`**: the closed kernel `zeroMeanH1Submodule` of
   `TauCeti.W1p.integralL` and the continuous mean-subtraction operator `subMeanH1L` preserving
   weak gradients and `L²` pairings against `MeasureTheory.Measure.meanZeroL2`.
2. **One-dimensional `L²` integration by parts, primitive operator, and explicit zero-mean Poincaré
   inequality**: direct `L²` inner-product integration by parts `inner_value_gradient_eq_sub`
   with zero-boundary corollaries, the bounded linear primitive operator `primitiveL` inverting
   weak differentiation with explicit `L²` bound `‖W1p.value (primitiveL hab f)‖ ≤ (b - a) * ‖f‖`,
   and the explicit zero-mean Poincaré inequality `‖u‖_{L²} ≤ (b - a) ‖u'‖_{L²}` on `H_*¹(a, b)`.
3. **One-dimensional weak Dirichlet and Neumann elliptic regularity**: any weak Dirichlet solution
   `u ∈ H¹(a, b)` of `-u'' = g` (`g ∈ L²(a, b)`) lifts to `U ∈ H²(a, b)` with `U'' = -g` a.e.
   (`exists_of_weak_dirichlet_Ioo`); any weak Neumann solution `φ ∈ H¹(a, b)` against
   `H_*¹(a, b)` for `g ∈ L_*²(a, b)` lifts to `Φ ∈ H²(a, b)` with `Φ'' = -g` a.e. and vanishing
   endpoint derivative trace `T(Φ') = (0, 0)` (`exists_of_weak_neumann_Ioo`); accompanied by
   second-order `L²` integration by parts `inner_secondDeriv_value_eq_sub`.
4. **Concrete nontrivial positive and negative witnesses**: `sin` on `(0, π)` as a nontrivial
   `H² ∩ H₀¹` Dirichlet solution of `-u'' = sin`, `cos` on `(0, π)` as a nontrivial `H² ∩ H_*¹`
   Neumann solution of `-φ'' = cos` with vanishing endpoint derivative trace, and the sharp
   compatibility obstruction showing that `g = 1 ∉ L_*²(0, 1)` admits no weak Neumann solution on
   `(0, 1)`.

All declarations in this module use only standard Lean axioms.

## Main declarations

* `IntervalSobolev.zeroMeanH1Submodule`, `IntervalSobolev.mem_zeroMeanH1Submodule_iff`,
  `IntervalSobolev.subMeanH1L`, `IntervalSobolev.subMeanH1L_apply`,
  `IntervalSobolev.subMeanH1L_mem_zeroMeanH1Submodule`, `IntervalSobolev.gradient_subMeanH1L`,
  `IntervalSobolev.inner_value_subMeanH1L_of_mem_zeroMeanL2`: zero-mean `H¹` subspace and mean
  subtraction.
* `IntervalSobolev.integral_value_mul_gradient_eq_sub`,
  `IntervalSobolev.inner_value_gradient_eq_sub`,
  `IntervalSobolev.inner_value_gradient_eq_neg_of_mem_w1p0_left`,
  `IntervalSobolev.inner_value_gradient_eq_neg_of_mem_w1p0_right`: 1D `L²` integration by parts.
* `IntervalSobolev.primitiveL`, `IntervalSobolev.value_primitiveL_ae`,
  `IntervalSobolev.gradient_primitiveL`, `IntervalSobolev.intervalRepresentativeL_primitiveL`,
  `IntervalSobolev.intervalTraceL_primitiveL`,
  `IntervalSobolev.primitiveL_mem_w1p0Submodule_iff`,
  `IntervalSobolev.norm_value_primitiveL_le`: bounded primitive operator on `L²(a, b)`.
* `IntervalSobolev.norm_value_le_of_mem_zeroMeanH1Submodule`: explicit 1D zero-mean Poincaré
  inequality.
* `IntervalSobolev.exists_of_weak_dirichlet_Ioo`, `IntervalSobolev.exists_of_weak_neumann_Ioo`,
  `IntervalSobolev.inner_secondDeriv_value_eq_sub`,
  `IntervalSobolev.inner_secondDeriv_value_eq_neg_of_mem_w1p0`,
  `IntervalSobolev.inner_secondDeriv_value_eq_neg_of_trace_deriv_eq_zero`: 1D weak Dirichlet and
  Neumann elliptic regularity and second-order integration by parts.
* `IntervalSobolev.exists_dirichlet_sin_Ioo_pi`, `IntervalSobolev.exists_neumann_cos_Ioo_pi`,
  `IntervalSobolev.not_exists_weak_neumann_const_one_Ioo`: positive and negative witnesses.

## References

* Afaf Ahmima, Abdelfeteh Fareh, *On the time behavior of a porous thermoelastic system with
  only thermal dissipation given by Gurtin–Pipkin law*, arXiv:2307.04697 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti
open scoped ENNReal InnerProductSpace Real

namespace IntervalSobolev

/-! ### Section 1: Zero-Mean Subspace `H_*^1(a, b)` -/

section ZeroMean

variable {a b : ℝ}

/-- Finite-measure instance for Lebesgue measure restricted to `(a, b)` viewed as `Opens ℝ`. -/
local instance instIsFiniteMeasureRestrictOpensIooZeroMean (a b : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo a b

/-- The closed subspace `H_*¹(a, b)` of zero-mean `H¹(a, b)` functions. -/
def zeroMeanH1Submodule (a b : ℝ) :
    ClosedSubmodule ℝ (W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :=
  (⊥ : ClosedSubmodule ℝ ℝ).comap W1p.integralL

/-- Membership in `zeroMeanH1Submodule a b` is equivalent to having zero value integral on
`(a, b)`. -/
@[simp, grind =]
theorem mem_zeroMeanH1Submodule_iff (a b : ℝ) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    u ∈ zeroMeanH1Submodule a b ↔ ∫ x in Ioo a b, W1p.value u x = 0 := by
  change W1p.integralL u ∈ (⊥ : ClosedSubmodule ℝ ℝ) ↔ _
  rw [ClosedSubmodule.mem_bot, W1p.integralL_apply]
  rfl

/-- The continuous linear mean-subtraction projection on `H¹(a, b)` sending `u` to
`u - ((b - a)⁻¹ * ∫ x in Ioo a b, W1p.value u x) • W1p.const 1`. -/
def subMeanH1L (_hab : a < b) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  ContinuousLinearMap.id ℝ _ -
    (((b - a)⁻¹ • W1p.integralL).smulRight
      (W1p.const (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) 1))

/-- Explicit evaluation formula for `subMeanH1L`. -/
@[grind =]
theorem subMeanH1L_apply (hab : a < b) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    subMeanH1L hab u =
      u - ((b - a)⁻¹ * ∫ x in Ioo a b, W1p.value u x) •
        (W1p.const (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩) (p := 2) 1) := by
  simp only [subMeanH1L, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  rw [W1p.integralL_apply]
  rfl

/-- Subtracting the mean maps every `u ∈ H¹(a, b)` into the zero-mean subspace `H_*¹(a, b)`. -/
theorem subMeanH1L_mem_zeroMeanH1Submodule (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    subMeanH1L hab u ∈ zeroMeanH1Submodule a b := by
  rw [mem_zeroMeanH1Submodule_iff]
  have h : W1p.integralL (subMeanH1L hab u) = 0 := by
    rw [subMeanH1L_apply, map_sub, map_smul, W1p.integralL_apply, W1p.integralL_const,
      smul_eq_mul, mul_one, measureReal_def]
    change (∫ x in Ioo a b, W1p.value u x) -
      ((b - a)⁻¹ * ∫ x in Ioo a b, W1p.value u x) * (volume (Ioo a b)).toReal = 0
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hab.le)]
    have hne : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
    field_simp [hne]
    ring
  rw [W1p.integralL_apply] at h
  exact h

/-- Mean subtraction leaves the weak gradient unchanged. -/
@[grind =]
theorem gradient_subMeanH1L (hab : a < b) (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    W1p.gradient (subMeanH1L hab u) = W1p.gradient u := by
  rw [subMeanH1L_apply, map_sub, map_smul, W1p.gradient_const, smul_zero, sub_zero]

/-- Pairing a zero-mean `g ∈ Measure.meanZeroL2 (volume.restrict (Ioo a b)) ℝ` against
`W1p.value (subMeanH1L hab u)` recovers `⟪g, W1p.value u⟫_ℝ`. -/
theorem inner_value_subMeanH1L_of_mem_zeroMeanL2 (hab : a < b)
    {g : Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hg : g ∈ Measure.meanZeroL2 (volume.restrict (Ioo a b)) ℝ)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ⟪g, W1p.value (subMeanH1L hab u)⟫_ℝ = ⟪g, W1p.value u⟫_ℝ := by
  rw [subMeanH1L_apply, map_sub, map_smul, W1p.value_const, inner_sub_right, inner_smul_right]
  simp only [Opens.coe_mk]
  rw [L2.inner_const_right, Measure.mem_meanZeroL2_iff.mp hg, inner_zero_left,
    mul_zero, sub_zero]

end ZeroMean

/-! ### Section 2: 1D `L²` Integration by Parts, Primitive Operator, and Poincaré Inequalities -/

section IntervalIBP

variable {a b : ℝ}

/-- **One-dimensional `L²` integration by parts as set integrals over `(a, b)`.**
For `a < b` and `u, v ∈ H¹(a, b)`,
`∫ x in Ioo a b, u x * v' x = u(b) v(b) - u(a) v(a) - ∫ x in Ioo a b, u' x * v x`. -/
theorem integral_value_mul_gradient_eq_sub (hab : a < b)
    (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ∫ x in Ioo a b, W1p.value u x * W1p.gradient v x =
      (W1p.intervalTraceL hab u).2 * (W1p.intervalTraceL hab v).2 -
        (W1p.intervalTraceL hab u).1 * (W1p.intervalTraceL hab v).1 -
      ∫ x in Ioo a b, W1p.gradient u x * W1p.value v x := by
  have hibp := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab u v
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
  have hl : ∫ x in Ioo a b, W1p.value u x * W1p.gradient v x =
      ∫ x in Ioo a b,
        W1p.intervalRepresentativeL hab u (projIcc a b hab.le x) * W1p.gradient v x := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab u] with x hx
    rw [hx]
  have hr : ∫ x in Ioo a b, W1p.gradient u x * W1p.value v x =
      ∫ x in Ioo a b,
        W1p.gradient u x * W1p.intervalRepresentativeL hab v (projIcc a b hab.le x) := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab v] with x hx
    rw [hx]
  rw [hl, hr]
  exact hibp

/-- **One-dimensional `L²` inner-product integration by parts on `(a, b)`.**
For `a < b` and `u, v ∈ H¹(a, b)`,
`⟪u, v'⟫_{L²} = u(b) v(b) - u(a) v(a) - ⟪u', v⟫_{L²}`. -/
theorem inner_value_gradient_eq_sub (hab : a < b)
    (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ⟪W1p.value u, W1p.gradient v⟫_ℝ =
      (W1p.intervalTraceL hab u).2 * (W1p.intervalTraceL hab v).2 -
        (W1p.intervalTraceL hab u).1 * (W1p.intervalTraceL hab v).1 -
      ⟪W1p.gradient u, W1p.value v⟫_ℝ := by
  have hL : ⟪W1p.value u, W1p.gradient v⟫_ℝ =
      ∫ x in Ioo a b, W1p.value u x * W1p.gradient v x := by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, mul_comm])
  have hR : ⟪W1p.gradient u, W1p.value v⟫_ℝ =
      ∫ x in Ioo a b, W1p.gradient u x * W1p.value v x := by
    rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, mul_comm])
  rw [hL, hR]
  exact integral_value_mul_gradient_eq_sub hab u v

/-- When `u ∈ H₀¹(a, b)`, boundary terms vanish in 1D `L²` integration by parts:
`⟪u, v'⟫_{L²} = -⟪u', v⟫_{L²}`. -/
theorem inner_value_gradient_eq_neg_of_mem_w1p0_left (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ⟪W1p.value u, W1p.gradient v⟫_ℝ = -⟪W1p.gradient u, W1p.value v⟫_ℝ := by
  rw [inner_value_gradient_eq_sub hab u v,
    W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab hu]
  simp

/-- When `v ∈ H₀¹(a, b)`, boundary terms vanish in 1D `L²` integration by parts:
`⟪u, v'⟫_{L²} = -⟪u', v⟫_{L²}`. -/
theorem inner_value_gradient_eq_neg_of_mem_w1p0_right (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hv : v ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ⟪W1p.value u, W1p.gradient v⟫_ℝ = -⟪W1p.gradient u, W1p.value v⟫_ℝ := by
  rw [inner_value_gradient_eq_sub hab u v,
    W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab hv]
  simp

end IntervalIBP

section Primitive

variable {a b : ℝ}

/-- Finite-measure instance for Lebesgue measure restricted to `(a, b)`. -/
local instance instIsFiniteMeasureRestrictIooPrimitive (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  Real.isFiniteMeasure_restrict_Ioo a b

/-- Helper: Cauchy--Schwarz bound `∫_{Ioo a b} |f| ≤ √(b - a) * ‖f‖_{L²}`. -/
private lemma integral_abs_le_sqrt_mul_norm (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ∫ x in Ioo a b, |f x| ≤ Real.sqrt (b - a) * ‖f‖ := by
  have h := Lp.integral_norm_le_mul_norm f
  simp only [Measure.restrict_apply_univ, Real.volume_Ioo, Real.norm_eq_abs] at h
  have hpow : (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
      Real.sqrt (b - a) := by
    have h2 : (1 : ℝ) - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
    rw [h2, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.2 hab.le),
      Real.sqrt_eq_rpow]
  rwa [hpow] at h

/-- Helper: for `f ∈ L²(a, b)`, the primitive `x ↦ ∫ s in a..x, f s` satisfies the pointwise bound
`|∫ s in a..x, f s| ≤ √(b - a) * ‖f‖` on `[a, b]`. -/
private lemma abs_primitive_le_sqrt_mul_norm (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) {x : ℝ} (hx : x ∈ Icc a b) :
    |∫ s in a..x, f s| ≤ Real.sqrt (b - a) * ‖f‖ := by
  have hf_int : IntegrableOn (f : ℝ → ℝ) (Ioo a b) volume :=
    (Lp.memLp f).integrable (by norm_num)
  have hf_Icc : IntegrableOn (f : ℝ → ℝ) (Icc a b) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioo).2 hf_int
  have h1 : |∫ s in a..x, f s| ≤ ∫ s in uIoc a x, |f s| := by
    simpa only [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := (f : ℝ → ℝ)) (a := a) (b := x))
  have h2 : ∫ s in uIoc a x, |f s| ≤ ∫ s in Icc a b, |f s| :=
    setIntegral_mono_set hf_Icc.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun s hs ↦ uIcc_subset_Icc (left_mem_Icc.2 hab.le) hx
        (uIoc_subset_uIcc hs))
  rw [integral_Icc_eq_integral_Ioo] at h2
  exact (h1.trans h2).trans (integral_abs_le_sqrt_mul_norm hab f)

/-- Helper: the primitive `x ↦ ∫ s in a..x, f s` of `f ∈ L²(a, b)` defines an element of
`H¹(a, b)` with weak gradient `f`. -/
private def primitiveFun (hab : a < b) (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  have hf_int : IntegrableOn (f : ℝ → ℝ) (Ioo a b) volume :=
    (Lp.memLp f).integrable (by norm_num)
  have hcont : ContinuousOn (fun x ↦ ∫ s in a..x, f s) (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hf_int
      (left_mem_Icc.2 hab.le)
  have hmem : MemLp (fun x ↦ ∫ s in a..x, f s) 2 (volume.restrict (Ioo a b)) :=
    hcont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hweak : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (hmem.toLp _)
      (fun x ↦ innerSL ℝ (f x)) := by
    have hline : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun x ↦ ∫ s in a..x, f s) (f : ℝ → ℝ) 1 :=
      hasWeakLineDerivOn_intervalIntegral_left hf_int
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hv := hline.smul_direction v
    simp only [smul_eq_mul, mul_one] at hv
    refine (hv.congr_ae hmem.coeFn_toLp.symm).congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    simp [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply]
  W1p.mk (hmem.toLp _) f hweak

private lemma value_primitiveFun_ae (hab : a < b) (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    W1p.value (primitiveFun hab f) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ ∫ s in a..x, f s := by
  unfold primitiveFun
  rw [W1p.value_mk]
  exact MemLp.coeFn_toLp _

private lemma gradient_primitiveFun (hab : a < b) (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    W1p.gradient (primitiveFun hab f) = f := by
  unfold primitiveFun
  exact W1p.gradient_mk _ _ _

private lemma norm_value_primitiveFun_le (hab : a < b) (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ‖W1p.value (primitiveFun hab f)‖ ≤ (b - a) * ‖f‖ := by
  have hL : 0 < b - a := sub_pos.2 hab
  have hsq : ‖W1p.value (primitiveFun hab f)‖ ^ 2 ≤ ((b - a) * ‖f‖) ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    simp only [Opens.coe_mk]
    have hcongr : ∫ x in Ioo a b, W1p.value (primitiveFun hab f) x ^ 2 =
        ∫ x in Ioo a b, (∫ s in a..x, f s) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [value_primitiveFun_ae hab f] with x hx
      rw [hx]
    rw [hcongr]
    have hf_int : IntegrableOn (f : ℝ → ℝ) (Ioo a b) volume :=
      (Lp.memLp f).integrable (by norm_num)
    have hcont : ContinuousOn (fun x ↦ ∫ s in a..x, f s) (Icc a b) :=
      TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hf_int
        (left_mem_Icc.2 hab.le)
    have hint_sq : IntegrableOn (fun x ↦ (∫ s in a..x, f s) ^ 2) (Ioo a b) volume :=
      (hcont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hfin : volume (Ioo a b) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hbound : ∫ x in Ioo a b, (∫ s in a..x, f s) ^ 2 ≤
        ∫ _ in Ioo a b, (Real.sqrt (b - a) * ‖f‖) ^ 2 := by
      refine setIntegral_mono_on hint_sq (integrableOn_const hfin) measurableSet_Ioo fun x hx ↦ ?_
      have habs := abs_primitive_le_sqrt_mul_norm hab f (Ioo_subset_Icc_self hx)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    refine hbound.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal hL.le, mul_pow, Real.sq_sqrt hL.le]
    ring
  nlinarith [norm_nonneg (W1p.value (primitiveFun hab f)), mul_nonneg hL.le (norm_nonneg f)]

/-- **Bounded linear primitive operator on `L²(a, b)`**, sending `f ∈ L²(a, b)` to the Sobolev
function `x ↦ ∫ s in a..x, f s` in `H¹(a, b)` with weak derivative `f`. -/
def primitiveL (hab : a < b) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  LinearMap.mkContinuous
    { toFun := primitiveFun hab
      map_add' := fun f g ↦ by
        apply W1p.ext_value; apply Lp.ext
        have hf_int : IntervalIntegrable (f : ℝ → ℝ) volume a b :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
            ((Lp.memLp f).integrable (by norm_num))
        have hg_int : IntervalIntegrable (g : ℝ → ℝ) volume a b :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
            ((Lp.memLp g).integrable (by norm_num))
        have hadd' : ∀ᵐ s ∂volume, s ∈ Ioo a b → (⇑(f + g) : ℝ → ℝ) s = f s + g s :=
          (ae_restrict_iff' measurableSet_Ioo).1 (Lp.coeFn_add f g)
        have hval_add : W1p.value (primitiveFun hab f + primitiveFun hab g) =ᵐ[
            volume.restrict (Ioo a b)]
            fun x ↦ W1p.value (primitiveFun hab f) x + W1p.value (primitiveFun hab g) x := by
          rw [map_add]
          exact Lp.coeFn_add _ _
        filter_upwards [value_primitiveFun_ae hab (f + g), hval_add,
          value_primitiveFun_ae hab f, value_primitiveFun_ae hab g,
          ae_restrict_mem measurableSet_Ioo] with x hx haddv hxf hxg hxI
        rw [hx, haddv, hxf, hxg]
        have hsub : uIcc a x ⊆ uIcc a b :=
          uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self hxI))
        have hcongr : ∫ s in a..x, (⇑(f + g) : ℝ → ℝ) s = ∫ s in a..x, (f s + g s) :=
          intervalIntegral.integral_congr_ae (hadd'.mono fun s hs hsI ↦ by
            rw [uIoc_of_le hxI.1.le] at hsI; exact hs ⟨hsI.1, hsI.2.trans_lt hxI.2⟩)
        rw [hcongr, intervalIntegral.integral_add (hf_int.mono_set hsub) (hg_int.mono_set hsub)]
      map_smul' := fun c f ↦ by
        apply W1p.ext_value; apply Lp.ext
        have hsmul' : ∀ᵐ s ∂volume, s ∈ Ioo a b → (⇑(c • f) : ℝ → ℝ) s = c * f s :=
          (ae_restrict_iff' measurableSet_Ioo).1 (Lp.coeFn_smul c f)
        have hval_smul : W1p.value (c • primitiveFun hab f) =ᵐ[volume.restrict (Ioo a b)]
            fun x ↦ c * W1p.value (primitiveFun hab f) x := by
          rw [map_smul]; exact Lp.coeFn_smul c _
        filter_upwards [value_primitiveFun_ae hab (c • f), hval_smul,
          value_primitiveFun_ae hab f, ae_restrict_mem measurableSet_Ioo] with x hx hsmulv hxf hxI
        have hcongr : ∫ s in a..x, (⇑(c • f) : ℝ → ℝ) s = ∫ s in a..x, c * f s :=
          intervalIntegral.integral_congr_ae (hsmul'.mono fun s hs hsI ↦ by
            rw [uIoc_of_le hxI.1.le] at hsI; exact hs ⟨hsI.1, hsI.2.trans_lt hxI.2⟩)
        rw [RingHom.id_apply, hx, hsmulv, hxf, hcongr, intervalIntegral.integral_const_mul] }
    ((b - a) + 1) fun f ↦ by
      change ‖primitiveFun hab f‖ ≤ ((b - a) + 1) * ‖f‖
      have hsum := W1p.norm_le_norm_value_add_norm_gradient (primitiveFun hab f)
      have hv := norm_value_primitiveFun_le hab f
      have hg : ‖W1p.gradient (primitiveFun hab f)‖ = ‖f‖ := by rw [gradient_primitiveFun]
      linarith

/-- Almost everywhere on `(a, b)`, the value of `primitiveL hab f` is `x ↦ ∫ s in a..x, f s`. -/
theorem value_primitiveL_ae (hab : a < b) (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    W1p.value (primitiveL hab f) =ᵐ[volume.restrict (Ioo a b)] fun x ↦ ∫ s in a..x, f s :=
  value_primitiveFun_ae hab f

/-- The weak gradient of `primitiveL hab f` is `f`. -/
@[grind =]
theorem gradient_primitiveL (hab : a < b) (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    W1p.gradient (primitiveL hab f) = f :=
  gradient_primitiveFun hab f

/-- The continuous representative of `primitiveL hab f` at every `t ∈ [a, b]` is
`∫ s in a..t, f s`. -/
@[grind =]
theorem intervalRepresentativeL_primitiveL (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) (t : Icc a b) :
    W1p.intervalRepresentativeL hab (primitiveL hab f) t = ∫ s in a..t.val, f s := by
  have hf_int : IntegrableOn (f : ℝ → ℝ) (Ioo a b) volume :=
    (Lp.memLp f).integrable (by norm_num)
  let w : C(Icc a b, ℝ) :=
    ⟨fun x ↦ ∫ s in a..x.val, f s,
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hf_int
        (left_mem_Icc.2 hab.le)).domRestrict⟩
  have hw : W1p.intervalRepresentativeL hab (primitiveL hab f) = w := by
    apply (W1p.intervalRepresentativeL_eq_iff hab _ _).2
    filter_upwards [value_primitiveL_ae hab f, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, projIcc_of_mem hab.le (Ioo_subset_Icc_self hxI)]
    rfl
  exact congrArg (fun g : C(Icc a b, ℝ) ↦ g t) hw

/-- The endpoint trace of `primitiveL hab f` is `(0, ∫ s in Ioo a b, f s)`. -/
@[grind =]
theorem intervalTraceL_primitiveL (hab : a < b) (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    W1p.intervalTraceL hab (primitiveL hab f) = (0, ∫ s in Ioo a b, f s) := by
  rw [W1p.intervalTraceL_apply]
  apply Prod.ext
  · dsimp only
    rw [intervalRepresentativeL_primitiveL hab f, intervalIntegral.integral_same]
  · dsimp only
    rw [intervalRepresentativeL_primitiveL hab f, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo]

/-- The primitive `primitiveL hab f` lies in `H₀¹(a, b)` if and only if `f` has zero mean on
`(a, b)`. -/
@[grind =]
theorem primitiveL_mem_w1p0Submodule_iff (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    primitiveL hab f ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 ↔
      f ∈ Measure.meanZeroL2 (volume.restrict (Ioo a b)) ℝ := by
  rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hab,
    intervalTraceL_primitiveL hab f, Measure.mem_meanZeroL2_iff]
  simp [Prod.ext_iff]

/-- Explicit `L²` bound for the primitive operator:
`‖W1p.value (primitiveL hab f)‖ ≤ (b - a) * ‖f‖`. -/
theorem norm_value_primitiveL_le (hab : a < b) (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ‖W1p.value (primitiveL hab f)‖ ≤ (b - a) * ‖f‖ :=
  norm_value_primitiveFun_le hab f

end Primitive

section Poincare

variable {a b : ℝ}

/-- Finite-measure instance for Lebesgue measure restricted to `(a, b)` viewed as `Opens ℝ`. -/
local instance instIsFiniteMeasureRestrictOpensIooPoincare (a b : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo a b

/-- **Explicit 1D Neumann (zero-mean) Poincaré inequality on `(a, b)`**: for every `u ∈ H_*¹(a, b)`,
`‖W1p.value u‖ ≤ (b - a) * ‖W1p.gradient u‖`. -/
theorem norm_value_le_of_mem_zeroMeanH1Submodule (hab : a < b)
    {u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2} (hu : u ∈ zeroMeanH1Submodule a b) :
    ‖W1p.value u‖ ≤ (b - a) * ‖W1p.gradient u‖ := by
  have hL : 0 < b - a := sub_pos.2 hab
  let utilde : ℝ → ℝ := fun x ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le x)
  have hcont : Continuous utilde :=
    (W1p.intervalRepresentativeL hab u).continuous.comp continuous_projIcc
  have hzero : ∫ y in Ioo a b, utilde y = 0 := by
    have hcongr : ∫ y in Ioo a b, utilde y = ∫ y in Ioo a b, W1p.value u y :=
      integral_congr_ae (W1p.value_ae_eq_intervalRepresentativeL hab u).symm
    rw [hcongr]
    exact (mem_zeroMeanH1Submodule_iff a b u).mp hu
  have hg_int : IntegrableOn (W1p.gradient u : ℝ → ℝ) (Ioo a b) volume :=
    (Lp.memLp (W1p.gradient u)).integrable (by norm_num)
  have hg_Icc : IntegrableOn (W1p.gradient u : ℝ → ℝ) (Icc a b) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioo).2 hg_int
  have hpt : ∀ x ∈ Ioo a b, |utilde x| ≤ Real.sqrt (b - a) * ‖W1p.gradient u‖ := by
    intro x hx
    have hdiff : ∀ y ∈ Ioo a b,
        |utilde x - utilde y| ≤ Real.sqrt (b - a) * ‖W1p.gradient u‖ := by
      intro y hy
      have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab u
        ⟨y, Ioo_subset_Icc_self hy⟩ ⟨x, Ioo_subset_Icc_self hx⟩
      have hux : utilde x = W1p.intervalRepresentativeL hab u ⟨x, Ioo_subset_Icc_self hx⟩ := by
        simp only [utilde, projIcc_of_mem hab.le (Ioo_subset_Icc_self hx)]
      have huy : utilde y = W1p.intervalRepresentativeL hab u ⟨y, Ioo_subset_Icc_self hy⟩ := by
        simp only [utilde, projIcc_of_mem hab.le (Ioo_subset_Icc_self hy)]
      rw [hux, huy, ← hftc]
      have h1 : |∫ r in y..x, W1p.gradient u r| ≤ ∫ r in uIoc y x, |W1p.gradient u r| := by
        simpa only [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm_uIoc
            (f := (W1p.gradient u : ℝ → ℝ)) (a := y) (b := x))
      have h2 : ∫ r in uIoc y x, |W1p.gradient u r| ≤ ∫ r in Icc a b, |W1p.gradient u r| :=
        setIntegral_mono_set hg_Icc.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall fun r hr ↦ uIcc_subset_Icc (Ioo_subset_Icc_self hy)
            (Ioo_subset_Icc_self hx) (uIoc_subset_uIcc hr))
      rw [integral_Icc_eq_integral_Ioo] at h2
      exact (h1.trans h2).trans (integral_abs_le_sqrt_mul_norm hab (W1p.gradient u))
    have hfin : volume (Ioo a b) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hint_u : IntegrableOn utilde (Ioo a b) volume :=
      hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_sub : IntegrableOn (fun y ↦ utilde x - utilde y) (Ioo a b) volume :=
      (integrableOn_const hfin).sub hint_u
    have havg : (b - a) * utilde x = ∫ y in Ioo a b, (utilde x - utilde y) := by
      rw [integral_sub (integrableOn_const hfin) hint_u, setIntegral_const, smul_eq_mul,
        measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le, hzero, sub_zero]
    have hmul : (b - a) * |utilde x| ≤ (b - a) * (Real.sqrt (b - a) * ‖W1p.gradient u‖) := by
      have hle : |∫ y in Ioo a b, (utilde x - utilde y)| ≤
          ∫ _ in Ioo a b, (Real.sqrt (b - a) * ‖W1p.gradient u‖) := by
        calc
          |∫ y in Ioo a b, (utilde x - utilde y)|
              ≤ ∫ y in Ioo a b, |utilde x - utilde y| := by
                simpa only [Real.norm_eq_abs] using
                  MeasureTheory.norm_integral_le_integral_norm (fun y ↦ utilde x - utilde y)
          _ ≤ ∫ _ in Ioo a b, (Real.sqrt (b - a) * ‖W1p.gradient u‖) :=
                setIntegral_mono_on hint_sub.abs (integrableOn_const hfin) measurableSet_Ioo hdiff
      rw [← havg, abs_mul, abs_of_pos hL, setIntegral_const, smul_eq_mul, measureReal_def,
        Real.volume_Ioo, ENNReal.toReal_ofReal hL.le] at hle
      exact hle
    exact le_of_mul_le_mul_left hmul hL
  have hsq : ‖W1p.value u‖ ^ 2 ≤ ((b - a) * ‖W1p.gradient u‖) ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    simp only [Opens.coe_mk]
    have hcongr : ∫ x in Ioo a b, W1p.value u x ^ 2 = ∫ x in Ioo a b, utilde x ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab u] with x hx
      rw [hx]
    rw [hcongr]
    have hint_sq : IntegrableOn (fun x ↦ utilde x ^ 2) (Ioo a b) volume :=
      (hcont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hfin : volume (Ioo a b) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hbound : ∫ x in Ioo a b, utilde x ^ 2 ≤
        ∫ _ in Ioo a b, (Real.sqrt (b - a) * ‖W1p.gradient u‖) ^ 2 := by
      refine setIntegral_mono_on hint_sq (integrableOn_const hfin) measurableSet_Ioo fun x hx ↦ ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpt x hx) 2
    refine hbound.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal hL.le, mul_pow, Real.sq_sqrt hL.le]
    ring
  nlinarith [norm_nonneg (W1p.value u), mul_nonneg hL.le (norm_nonneg (W1p.gradient u))]

end Poincare

/-! ### Section 3: 1D Weak Elliptic Regularity (Dirichlet and Neumann) and Second-Order IBP -/

section EllipticRegularity

variable {a b : ℝ}

/-- Finite-measure instance for Lebesgue measure restricted to `(a, b)`. -/
local instance instIsFiniteMeasureRestrictIooElliptic (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  Real.isFiniteMeasure_restrict_Ioo a b

/-- **One-dimensional weak Dirichlet elliptic regularity on `(a, b)`.**
If `u ∈ H¹(a, b)` and `g ∈ L²(a, b)` satisfy `⟪u', v'⟫_{L²} = ⟪g, v⟫_{L²}` for every
`v ∈ H₀¹(a, b)`, then `u` lifts to `U ∈ H²(a, b)` with `Wkp.lowerOrder 1 U = u` and weak second
derivative `-g` almost everywhere on `(a, b)`. -/
theorem exists_of_weak_dirichlet_Ioo (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (g : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hweak : ∀ v ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ = ⟪g, W1p.value v⟫_ℝ) :
    ∃ U : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      Wkp.lowerOrder 1 U = u ∧
      (fun x ↦ Wkp.iteratedGradient 1 U x 1) =ᵐ[volume.restrict (Ioo a b)] (-g : ℝ → ℝ) := by
  have hL : 0 < b - a := sub_pos.2 hab
  let G : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := primitiveL hab g
  let w : Lp ℝ 2 (volume.restrict (Ioo a b)) := W1p.gradient u + W1p.value G
  let c : ℝ := (b - a)⁻¹ * ∫ x in Ioo a b, w x
  let w₀ : Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    w - Lp.const 2 (volume.restrict (Ioo a b)) c
  have hw₀_mem : w₀ ∈ Measure.meanZeroL2 (volume.restrict (Ioo a b)) ℝ := by
    have hc_avg : c = ⨍ x, w x ∂(volume.restrict (Ioo a b)) := by
      rw [average_eq, measureReal_restrict_apply_univ, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal hL.le, smul_eq_mul]
    simpa only [w₀, hc_avg] using Measure.sub_const_average_mem_meanZeroL2 (𝕜 := ℝ) w
  let v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := primitiveL hab w₀
  have hv_mem : v ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
    (primitiveL_mem_w1p0Submodule_iff hab w₀).2 hw₀_mem
  have hinner_u : ⟪W1p.gradient u, w₀⟫_ℝ = ⟪g, W1p.value v⟫_ℝ := by
    simpa only [v, gradient_primitiveL] using hweak v hv_mem
  have hinner_G : ⟪g, W1p.value v⟫_ℝ = -⟪W1p.value G, w₀⟫_ℝ := by
    have hibp := inner_value_gradient_eq_neg_of_mem_w1p0_right hab G hv_mem
    have hgradG : W1p.gradient G = g := gradient_primitiveL hab g
    have hgradv : W1p.gradient v = w₀ := gradient_primitiveL hab w₀
    rw [hgradG, hgradv] at hibp
    linarith
  have hinner_w : ⟪w, w₀⟫_ℝ = 0 := by
    simp only [w, inner_add_left, hinner_u, hinner_G, neg_add_cancel]
  have hnorm_w₀ : ‖w₀‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    calc
      ⟪w₀, w₀⟫_ℝ = ⟪w, w₀⟫_ℝ - ⟪Lp.const 2 (volume.restrict (Ioo a b)) c, w₀⟫_ℝ :=
        inner_sub_left _ _ _
      _ = 0 - ⟪c, ∫ x in Ioo a b, w₀ x⟫_ℝ := by rw [hinner_w, L2.inner_const_left]
      _ = 0 := by rw [Measure.mem_meanZeroL2_iff.mp hw₀_mem, inner_zero_right, sub_zero]
  have hw₀_zero : w₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_w₀)
  have hgrad_eq : W1p.gradient u = Lp.const 2 (volume.restrict (Ioo a b)) c - W1p.value G := by
    have hw_eq : w = Lp.const 2 (volume.restrict (Ioo a b)) c := sub_eq_zero.mp hw₀_zero
    exact eq_sub_of_add_eq hw_eq
  have hd₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (W1p.value u) (W1p.gradient u) 1 := by
    simpa using (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)
  have hdG : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (W1p.value G) (g : ℝ → ℝ) 1 := by
    have h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (W1p.value G) (W1p.gradient G) 1 := by
      simpa using (W1p.hasWeakFDerivOn G).hasWeakLineDerivOn (1 : ℝ)
    simpa only [G, gradient_primitiveL] using h
  have hd₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (W1p.gradient u) (-g : ℝ → ℝ) 1 := by
    have hconst : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun _ : ℝ ↦ c) 0 1 :=
      hasWeakLineDerivOn_const c
    have hsub : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun x ↦ c - W1p.value G x) (fun x ↦ -g x) 1 := by
      refine (hconst.sub hdG).congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      simp
    have hgrad_ae : (W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ c - W1p.value G x := by
      rw [hgrad_eq]
      filter_upwards [Lp.coeFn_sub (Lp.const 2 (volume.restrict (Ioo a b)) c) (W1p.value G),
        Lp.coeFn_const 2 (volume.restrict (Ioo a b)) c] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2, Function.const_apply]
    exact hsub.congr_ae hgrad_ae.symm
  obtain ⟨U, hUval, _, hUdd⟩ := Wkp.exists_two_of_hasWeakLineDerivOn
    (Lp.memLp (W1p.value u)) (Lp.memLp (W1p.gradient u)) (Lp.memLp g).neg hd₁ hd₂
  refine ⟨U, ?_, hUdd⟩
  apply W1p.ext_value
  rw [Wkp.value_lowerOrder_one]
  exact Lp.ext hUval

/-- **Second-order `L²` integration by parts on `(a, b)`.**
For `U ∈ H²(a, b)` with `dU := Wkp.derivW1pL a b 2 U` and `v ∈ H¹(a, b)`,
`⟪(dU)', v⟫_{L²} = (dU)(b) v(b) - (dU)(a) v(a) - ⟪U', v'⟫_{L²}`. -/
theorem inner_secondDeriv_value_eq_sub (hab : a < b)
    (U : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ⟪W1p.gradient (Wkp.derivW1pL a b 2 U), W1p.value v⟫_ℝ =
      (W1p.intervalTraceL hab (Wkp.derivW1pL a b 2 U)).2 * (W1p.intervalTraceL hab v).2 -
        (W1p.intervalTraceL hab (Wkp.derivW1pL a b 2 U)).1 * (W1p.intervalTraceL hab v).1 -
      ⟪W1p.gradient (Wkp.lowerOrder 1 U), W1p.gradient v⟫_ℝ := by
  have hibp := inner_value_gradient_eq_sub hab (Wkp.derivW1pL a b 2 U) v
  rw [Wkp.value_derivW1pL U] at hibp
  linarith

/-- Second-order `L²` integration by parts when the test function `v ∈ H₀¹(a, b)` vanishes at both
endpoints. -/
theorem inner_secondDeriv_value_eq_neg_of_mem_w1p0 (hab : a < b)
    (U : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    {v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hv : v ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ⟪W1p.gradient (Wkp.derivW1pL a b 2 U), W1p.value v⟫_ℝ =
      -⟪W1p.gradient (Wkp.lowerOrder 1 U), W1p.gradient v⟫_ℝ := by
  rw [inner_secondDeriv_value_eq_sub hab U v,
    W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab hv]
  simp

/-- Second-order `L²` integration by parts when `U ∈ H²(a, b)` satisfies homogeneous Neumann
boundary conditions `W1p.intervalTraceL hab (Wkp.derivW1pL a b 2 U) = 0`. -/
theorem inner_secondDeriv_value_eq_neg_of_trace_deriv_eq_zero (hab : a < b)
    {U : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hN : W1p.intervalTraceL hab (Wkp.derivW1pL a b 2 U) = 0)
    (v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ⟪W1p.gradient (Wkp.derivW1pL a b 2 U), W1p.value v⟫_ℝ =
      -⟪W1p.gradient (Wkp.lowerOrder 1 U), W1p.gradient v⟫_ℝ := by
  rw [inner_secondDeriv_value_eq_sub hab U v, hN]
  simp

/-- **One-dimensional weak Neumann elliptic regularity on `(a, b)`.**
If `φ ∈ H¹(a, b)` and `g ∈ L_*²(a, b)` satisfy `⟪φ', ψ'⟫_{L²} = ⟪g, ψ⟫_{L²}` for every
`ψ ∈ H_*¹(a, b)`, then `φ` lifts to `Φ ∈ H²(a, b)` with `Wkp.lowerOrder 1 Φ = φ`, weak second
derivative `-g` almost everywhere on `(a, b)`, and vanishing endpoint derivative trace
`W1p.intervalTraceL hab (Wkp.derivW1pL a b 2 Φ) = (0, 0)`. -/
theorem exists_of_weak_neumann_Ioo (hab : a < b)
    (φ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {g : Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hg : g ∈ Measure.meanZeroL2 (volume.restrict (Ioo a b)) ℝ)
    (hweak : ∀ ψ ∈ zeroMeanH1Submodule a b,
      ⟪W1p.gradient φ, W1p.gradient ψ⟫_ℝ = ⟪g, W1p.value ψ⟫_ℝ) :
    ∃ Φ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      Wkp.lowerOrder 1 Φ = φ ∧
      (fun x ↦ Wkp.iteratedGradient 1 Φ x 1) =ᵐ[volume.restrict (Ioo a b)] (-g : ℝ → ℝ) ∧
      W1p.intervalTraceL hab (Wkp.derivW1pL a b 2 Φ) = 0 := by
  have hall : ∀ w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      ⟪W1p.gradient φ, W1p.gradient w⟫_ℝ = ⟪g, W1p.value w⟫_ℝ := by
    intro w
    have h := hweak (subMeanH1L hab w) (subMeanH1L_mem_zeroMeanH1Submodule hab w)
    rwa [gradient_subMeanH1L hab w, inner_value_subMeanH1L_of_mem_zeroMeanL2 hab hg w] at h
  obtain ⟨Φ, hΦ_low, hΦ_dd⟩ :=
    exists_of_weak_dirichlet_Ioo hab φ g (fun v _ ↦ hall v)
  refine ⟨Φ, hΦ_low, hΦ_dd, ?_⟩
  have hgrad_deriv : W1p.gradient (Wkp.derivW1pL a b 2 Φ) = -g := by
    apply Lp.ext
    exact (Wkp.gradient_derivW1pL_ae Φ).trans
      (hΦ_dd.trans (Lp.coeFn_neg g).symm)
  have hbdry : ∀ w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      (W1p.intervalTraceL hab (Wkp.derivW1pL a b 2 Φ)).2 * (W1p.intervalTraceL hab w).2 -
        (W1p.intervalTraceL hab (Wkp.derivW1pL a b 2 Φ)).1 * (W1p.intervalTraceL hab w).1 = 0 := by
    intro w
    have hibp := inner_secondDeriv_value_eq_sub hab Φ w
    rw [hgrad_deriv, hΦ_low, inner_neg_left, hall w] at hibp
    linarith
  have h1 : (W1p.intervalTraceL hab (Wkp.derivW1pL a b 2 Φ)).1 = 0 := by
    have h := hbdry (W1p.intervalLiftL (p := 2) a b (1, 0))
    rw [W1p.intervalTraceL_intervalLiftL hab (1, 0)] at h
    linarith
  have h2 : (W1p.intervalTraceL hab (Wkp.derivW1pL a b 2 Φ)).2 = 0 := by
    have h := hbdry (W1p.intervalLiftL (p := 2) a b (0, 1))
    rw [W1p.intervalTraceL_intervalLiftL hab (0, 1)] at h
    linarith
  exact Prod.ext h1 h2

end EllipticRegularity

/-! ### Section 4: Concrete Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- **Positive Dirichlet witness on `(0, π)`**: `sin` defines a nontrivial element
`U ∈ H²(0, π)` whose first-order part `u` lies in `H₀¹(0, π)` and solves `-u'' = sin` weakly
(and strongly). -/
theorem exists_dirichlet_sin_Ioo_pi :
    ∃ (U : Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
      (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π))),
      U ≠ 0 ∧
      Wkp.value 2 U =ᵐ[volume.restrict (Ioo (0 : ℝ) π)] Real.sin ∧
      (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) π)] Real.sin ∧
      Wkp.lowerOrder 1 U ∈ w1p0Submodule volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 ∧
      (fun x ↦ Wkp.iteratedGradient 1 U x 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) π)] (-g : ℝ → ℝ) ∧
      ∀ v ∈ w1p0Submodule volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2,
        ⟪W1p.gradient (Wkp.lowerOrder 1 U), W1p.gradient v⟫_ℝ = ⟪g, W1p.value v⟫_ℝ := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hsin_cd : ContDiffOn ℝ 2 Real.sin (Ioo 0 π) := Real.contDiff_sin.contDiffOn
  have hd1 : deriv Real.sin = Real.cos := funext fun x ↦ (Real.hasDerivAt_sin x).deriv
  have hd2 : iteratedDeriv 2 Real.sin = fun x ↦ -Real.sin x := funext fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; exact (Real.hasDerivAt_cos x).deriv
  have hmem0 : MemLp Real.sin 2 (volume.restrict (Ioo (0 : ℝ) π)) :=
    Real.continuous_sin.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hmem1 : MemLp (deriv Real.sin) 2 (volume.restrict (Ioo (0 : ℝ) π)) := hd1 ▸
    Real.continuous_cos.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hmem2 : MemLp (iteratedDeriv 2 Real.sin) 2 (volume.restrict (Ioo (0 : ℝ) π)) := hd2 ▸
    Real.continuous_sin.neg.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  obtain ⟨U, hU0, _, hU2⟩ := Wkp.exists_two_of_contDiffOn hsin_cd hmem0 hmem1 hmem2
  rw [hd2] at hU2
  let g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)) := hmem0.toLp Real.sin
  have hg_ae : (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) π)] Real.sin := hmem0.coeFn_toLp
  let u : W1p volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 := Wkp.lowerOrder 1 U
  have hU_rep : W1p.intervalRepresentativeL hpi u =
      ⟨fun t : Icc (0 : ℝ) π ↦ Real.sin t.val,
        Real.continuous_sin.comp continuous_subtypeVal⟩ := by
    apply (W1p.intervalRepresentativeL_eq_iff hpi u _).2
    have hval : (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) π)] Real.sin := by
      simpa only [u, Wkp.value_lowerOrder_one] using hU0
    filter_upwards [hval, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, projIcc_of_mem hpi.le (Ioo_subset_Icc_self hxI)]; rfl
  have hU_w1p0 : u ∈ w1p0Submodule volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 := by
    rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hpi,
      W1p.intervalTraceL_apply, hU_rep]
    exact Prod.ext Real.sin_zero Real.sin_pi
  have hU_dd : (fun x ↦ Wkp.iteratedGradient 1 U x 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) π)]
      (-g : ℝ → ℝ) := by
    filter_upwards [hU2, hg_ae] with x hx1 hx2; rw [hx1, Pi.neg_apply, hx2]
  have hgrad_deriv : W1p.gradient (Wkp.derivW1pL 0 π 2 U) = -g :=
    Lp.ext ((Wkp.gradient_derivW1pL_ae U).trans (hU_dd.trans (Lp.coeFn_neg g).symm))
  have hU_ne : U ≠ 0 := by
    intro hzero
    have h0ae : Wkp.value 2 U =ᵐ[volume.restrict (Ioo (0 : ℝ) π)] (0 : ℝ → ℝ) := by
      rw [hzero, ← Wkp.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _
    have hne : (ae (volume.restrict (Ioo (0 : ℝ) π))).NeBot :=
      ae_restrict_neBot.2 (by simp [hpi])
    obtain ⟨x, hx0, hxI⟩ := ((hU0.symm.trans h0ae).and (ae_restrict_mem measurableSet_Ioo)).exists
    have hpos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hxI.1 hxI.2
    have hx0' : Real.sin x = 0 := hx0
    linarith
  refine ⟨U, g, hU_ne, hU0, hg_ae, hU_w1p0, hU_dd, fun v hv ↦ ?_⟩
  have hibp := inner_secondDeriv_value_eq_neg_of_mem_w1p0 hpi U hv
  rw [hgrad_deriv, inner_neg_left] at hibp; linarith

/-- **Positive Neumann witness on `(0, π)`**: `cos` defines a nontrivial element
`Φ ∈ H²(0, π)` whose first-order part `φ` lies in `H_*¹(0, π)`, has vanishing endpoint derivative
trace `W1p.intervalTraceL _ (Wkp.derivW1pL 0 π 2 Φ) = (0, 0)`, and solves `-φ'' = cos` weakly
(and strongly). -/
theorem exists_neumann_cos_Ioo_pi :
    ∃ (Φ : Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2)
      (g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π))),
      Φ ≠ 0 ∧
      Wkp.value 2 Φ =ᵐ[volume.restrict (Ioo (0 : ℝ) π)] Real.cos ∧
      (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) π)] Real.cos ∧
      g ∈ Measure.meanZeroL2 (volume.restrict (Ioo (0 : ℝ) π)) ℝ ∧
      Wkp.lowerOrder 1 Φ ∈ zeroMeanH1Submodule 0 π ∧
      W1p.intervalTraceL Real.pi_pos (Wkp.derivW1pL 0 π 2 Φ) = 0 ∧
      (fun x ↦ Wkp.iteratedGradient 1 Φ x 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) π)] (-g : ℝ → ℝ) ∧
      ∀ ψ ∈ zeroMeanH1Submodule 0 π,
        ⟪W1p.gradient (Wkp.lowerOrder 1 Φ), W1p.gradient ψ⟫_ℝ = ⟪g, W1p.value ψ⟫_ℝ := by
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hcos_cd : ContDiffOn ℝ 2 Real.cos (Ioo 0 π) := Real.contDiff_cos.contDiffOn
  have hd1 : deriv Real.cos = fun x ↦ -Real.sin x := funext fun x ↦ (Real.hasDerivAt_cos x).deriv
  have hd2 : iteratedDeriv 2 Real.cos = fun x ↦ -Real.cos x := funext fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; exact (Real.hasDerivAt_sin x).neg.deriv
  have hmem0 : MemLp Real.cos 2 (volume.restrict (Ioo (0 : ℝ) π)) :=
    Real.continuous_cos.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hmem1 : MemLp (deriv Real.cos) 2 (volume.restrict (Ioo (0 : ℝ) π)) := hd1 ▸
    Real.continuous_sin.neg.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  have hmem2 : MemLp (iteratedDeriv 2 Real.cos) 2 (volume.restrict (Ioo (0 : ℝ) π)) := hd2 ▸
    Real.continuous_cos.neg.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self 2
  obtain ⟨Φ, hΦ0, hΦ1, hΦ2⟩ := Wkp.exists_two_of_contDiffOn hcos_cd hmem0 hmem1 hmem2
  rw [hd1] at hΦ1; rw [hd2] at hΦ2
  let g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) π)) := hmem0.toLp Real.cos
  have hg_ae : (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) π)] Real.cos := hmem0.coeFn_toLp
  have hint_cos : ∫ x in Ioo (0 : ℝ) π, Real.cos x = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi.le, integral_cos,
      Real.sin_pi, Real.sin_zero, sub_self]
  have hg_mem : g ∈ Measure.meanZeroL2 (volume.restrict (Ioo (0 : ℝ) π)) ℝ := by
    rw [Measure.mem_meanZeroL2_iff, integral_congr_ae hg_ae]; exact hint_cos
  have hΦ_mem : Wkp.lowerOrder 1 Φ ∈ zeroMeanH1Submodule 0 π := by
    refine (mem_zeroMeanH1Submodule_iff 0 π (Wkp.lowerOrder 1 Φ)).2 ?_
    rw [Wkp.value_lowerOrder_one, integral_congr_ae hΦ0]; exact hint_cos
  have hdΦ_rep : W1p.intervalRepresentativeL hpi (Wkp.derivW1pL 0 π 2 Φ) =
      ⟨fun t : Icc (0 : ℝ) π ↦ -Real.sin t.val,
        Real.continuous_sin.neg.comp continuous_subtypeVal⟩ := by
    apply (W1p.intervalRepresentativeL_eq_iff hpi _ _).2
    rw [Wkp.value_derivW1pL]
    filter_upwards [hΦ1, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, projIcc_of_mem hpi.le (Ioo_subset_Icc_self hxI)]; rfl
  have hΦ_trace : W1p.intervalTraceL hpi (Wkp.derivW1pL 0 π 2 Φ) = 0 := by
    rw [W1p.intervalTraceL_apply, hdΦ_rep]; exact Prod.ext (by simp) (by simp)
  have hΦ_dd : (fun x ↦ Wkp.iteratedGradient 1 Φ x 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) π)]
      (-g : ℝ → ℝ) := by
    filter_upwards [hΦ2, hg_ae] with x hx1 hx2; rw [hx1, Pi.neg_apply, hx2]
  have hgrad_deriv : W1p.gradient (Wkp.derivW1pL 0 π 2 Φ) = -g :=
    Lp.ext ((Wkp.gradient_derivW1pL_ae Φ).trans (hΦ_dd.trans (Lp.coeFn_neg g).symm))
  have hΦ_ne : Φ ≠ 0 := by
    intro hzero
    have h0ae : Wkp.value 2 Φ =ᵐ[volume.restrict (Ioo (0 : ℝ) π)] (0 : ℝ → ℝ) := by
      rw [hzero, ← Wkp.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _
    have hcos_half : Real.cos =ᵐ[volume.restrict (Ioo (0 : ℝ) (π / 2))] (0 : ℝ → ℝ) :=
      ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Ioo_right (by linarith)) (hΦ0.symm.trans h0ae)
    have hne : (ae (volume.restrict (Ioo (0 : ℝ) (π / 2)))).NeBot :=
      ae_restrict_neBot.2 (by simp [half_pos hpi])
    obtain ⟨x, hx0, hxI⟩ := (hcos_half.and (ae_restrict_mem measurableSet_Ioo)).exists
    have hpos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hxI.1], hxI.2⟩
    have hx0' : Real.cos x = 0 := hx0
    linarith
  refine ⟨Φ, g, hΦ_ne, hΦ0, hg_ae, hg_mem, hΦ_mem, hΦ_trace, hΦ_dd, fun ψ _ ↦ ?_⟩
  have hibp := inner_secondDeriv_value_eq_neg_of_trace_deriv_eq_zero hpi hΦ_trace ψ
  rw [hgrad_deriv, inner_neg_left] at hibp; linarith

/-- Finite-measure instance for Lebesgue measure restricted to `(0, 1)`. -/
local instance instIsFiniteMeasureRestrictIooZeroOne :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-- Finite-measure instance for Lebesgue measure restricted to `(0, 1)` viewed as `Opens ℝ`. -/
local instance instIsFiniteMeasureRestrictOpensIooZeroOne :
    IsFiniteMeasure (volume.restrict ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-- **Negative sharpness witness for the Neumann compatibility condition**: on `(0, 1)`, the
constant function `1` does not belong to `Measure.meanZeroL2 (volume.restrict (Ioo 0 1)) ℝ`, and
there is no `φ ∈ H¹(0, 1)` satisfying `⟪φ', w'⟫_{L²} = ⟪1, w⟫_{L²}` for all `w ∈ H¹(0, 1)`. -/
theorem not_exists_weak_neumann_const_one_Ioo :
    let g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)
    g ∉ Measure.meanZeroL2 (volume.restrict (Ioo (0 : ℝ) 1)) ℝ ∧
      ¬ ∃ φ : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        ∀ w : W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
          ⟪W1p.gradient φ, W1p.gradient w⟫_ℝ = ⟪g, W1p.value w⟫_ℝ := by
  dsimp only
  let g : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)
  have hint : ∫ x in Ioo (0 : ℝ) 1, g x = 1 := by
    have hcongr : ∫ x in Ioo (0 : ℝ) 1, g x = ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) :=
      integral_congr_ae (Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ))
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [Measure.mem_meanZeroL2_iff, hint]
    norm_num
  · rintro ⟨φ, hφ⟩
    have h1 := hφ (W1p.const (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2) 1)
    rw [W1p.gradient_const, inner_zero_right, W1p.value_const] at h1
    change (0 : ℝ) = ⟪g, Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)⟫_ℝ at h1
    rw [L2.inner_const_right, hint] at h1
    simp at h1

end Witnesses

end IntervalSobolev

end
