module

public import PaperLib.Analysis.Sobolev.DegenerateTrace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Pinned and Clamped Degenerate Fourth-Order Sobolev Spaces on `(0, 1)`

This module develops the left-pinned and left-clamped Hilbert subspaces of the weighted
degenerate second-order Sobolev space $H^2_\sigma(0, 1)$ (`MeasureTheory.DegenerateH2`),
Poincaré inequalities, and smooth/`C^2`/test-function embedding constructors on $(0, 1)$,
proved under standard Lean axioms (F. Alabau-Boussouira, P. Cannarsa, and G. Leugering,
*SIAM J. Control Optim.* 55 (2017), 2052--2087; P. Cannarsa, P. Martinez, and
J. Vancostenoble, *Mem. Amer. Math. Soc.* 239 (2016), no. 1133).

## Main declarations

* `MeasureTheory.DegenerateH2.repL_eq_integral_derivRep_of_evalZero_eq_zero`,
  `MeasureTheory.DegenerateH2.repL_sq_le_mul_norm_derivL_sq_of_evalZero_eq_zero`,
  `MeasureTheory.DegenerateH2.evalOneL_sq_le_norm_derivL_sq_of_evalZero_eq_zero`,
  `MeasureTheory.DegenerateH2.norm_valueL_sq_le_half_norm_derivL_sq_of_evalZero_eq_zero`,
  `MeasureTheory.DegenerateH2.norm_valueL_sq_le_norm_derivL_sq_of_evalZero_eq_zero`,
  `MeasureTheory.DegenerateH2.norm_sq_le_three_halves_derivL_add_weightedSecondDerivL`
  (suffixed `_of_evalZero_eq_zero`).
* `MeasureTheory.degenerateH2PinnedSubmodule`, `MeasureTheory.DegenerateH2Pinned`,
  `MeasureTheory.degenerateH2ClampedSubmodule`, `MeasureTheory.DegenerateH2Clamped`
* `MeasureTheory.DegenerateH2.ofContDiff`, `MeasureTheory.DegenerateH2Clamped.ofContDiff`,
  `MeasureTheory.DegenerateH2Clamped.ofTestFunction`

## References

* Ben Bakary Junior Siriki, Adama Coulibaly, *Boundary Stabilization of a Degenerate
  Euler-Bernoulli Beam under Axial Force and Time Delay*, arXiv:2512.18179 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval NNReal Topology

namespace MeasureTheory

/-- Local `1 ≤ 2` exponent fact for `Lp` and `W1p` operations. -/
local instance instFactOneLeTwoDegClamped : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Local finite-measure instance for Lebesgue measure restricted to `(0, 1)`. -/
local instance instIsFiniteMeasureIoo01DegClamped :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩

private lemma abs_setIntegral_Ioo_le_sqrt_mul_norm
    (g : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |∫ s in Set.Ioo (0 : ℝ) t, g s| ≤ Real.sqrt t * ‖g‖ := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp
  have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl ht1
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) t)) := ⟨by simp⟩
  let fLp := ((Lp.memLp g).mono_measure (Measure.restrict_mono hsub le_rfl)).toLp g
  let gLp : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) t)) :=
    Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) t)) (1 : ℝ)
  have hinner : ⟪fLp, gLp⟫_ℝ = ∫ s in Set.Ioo (0 : ℝ) t, g s := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [((Lp.memLp g).mono_measure
      (Measure.restrict_mono hsub le_rfl)).coeFn_toLp,
      Lp.coeFn_const 2 (volume.restrict (Set.Ioo (0 : ℝ) t)) (1 : ℝ)] with s hs1 hs2
    simp only [fLp, gLp, RCLike.inner_apply, conj_trivial, hs1, hs2,
      Function.const_apply, one_mul]
  have hcs := abs_real_inner_le_norm fLp gLp
  rw [hinner] at hcs
  have hf_le : ‖fLp‖ ≤ ‖g‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))
  have hg_eq : ‖gLp‖ = Real.sqrt t := by
    have hsq := (Lp.integral_norm_sq_eq_norm_sq gLp).symm
    have hc : ∫ s in Set.Ioo (0 : ℝ) t, ‖gLp s‖ ^ 2 = ∫ _ in Set.Ioo (0 : ℝ) t, (1 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Set.Ioo (0 : ℝ) t)) (1 : ℝ)] with s hs
      rw [show gLp s = _ from hs]; simp
    rw [hc, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal ht_pos.le] at hsq
    rw [← Real.sqrt_sq (norm_nonneg gLp), hsq]
  rw [hg_eq, mul_comm] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hf_le (Real.sqrt_nonneg _))

namespace DegenerateH2

section PinnedPoincare

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}

/-- If `evalZeroL u = 0`, then `repL u t` is the integral of `derivRep u` over `0..t`. -/
theorem repL_eq_integral_derivRep_of_evalZero_eq_zero (u : DegenerateH2 hσ)
    (hu0 : evalZeroL u = 0) (t : Set.Icc (0 : ℝ) 1) :
    repL u t = ∫ s in (0 : ℝ)..t.val, derivRep u s := by
  have hsub := integral_derivRep_eq_repL_sub u (left_mem_Icc.2 zero_le_one) t.property
  rw [evalZeroL_apply] at hu0
  linarith

/-- Pointwise Cauchy--Schwarz bound `(repL u t)^2 ≤ t * ‖derivL u‖^2` when `evalZeroL u = 0`. -/
theorem repL_sq_le_mul_norm_derivL_sq_of_evalZero_eq_zero (u : DegenerateH2 hσ)
    (hu0 : evalZeroL u = 0) (t : Set.Icc (0 : ℝ) 1) :
    (repL u t) ^ 2 ≤ t.val * ‖derivL u‖ ^ 2 := by
  have hsub : Set.Ioo (0 : ℝ) t.val ⊆ Set.Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl t.property.2
  have hrep : repL u t = ∫ s in Set.Ioo (0 : ℝ) t.val, derivL u s := by
    rw [repL_eq_integral_derivRep_of_evalZero_eq_zero u hu0 t,
      intervalIntegral.integral_of_le t.property.1, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub
      (derivL_ae_eq_derivRep u).symm)
  have habs := abs_setIntegral_Ioo_le_sqrt_mul_norm (derivL u) t.property.1 t.property.2
  rw [← hrep] at habs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt t.property.1] at hsq

/-- Right-endpoint trace bound `(evalOneL u)^2 ≤ ‖derivL u‖^2` when `evalZeroL u = 0`. -/
theorem evalOneL_sq_le_norm_derivL_sq_of_evalZero_eq_zero (u : DegenerateH2 hσ)
    (hu0 : evalZeroL u = 0) : (evalOneL u) ^ 2 ≤ ‖derivL u‖ ^ 2 := by
  simpa [evalOneL_apply] using
    repL_sq_le_mul_norm_derivL_sq_of_evalZero_eq_zero u hu0 ⟨1, right_mem_Icc.2 zero_le_one⟩

/-- Sharp left-pinned Poincaré inequality `‖valueL u‖^2 ≤ (1 / 2) * ‖derivL u‖^2` on `(0, 1)`. -/
theorem norm_valueL_sq_le_half_norm_derivL_sq_of_evalZero_eq_zero (u : DegenerateH2 hσ)
    (hu0 : evalZeroL u = 0) : ‖valueL u‖ ^ 2 ≤ (1 / 2) * ‖derivL u‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (valueL u)]
  have hcongr : ∫ x in Set.Ioo (0 : ℝ) 1, ‖valueL u x‖ ^ 2 =
      ∫ x in Set.Ioo (0 : ℝ) 1, (repL u (projIcc (0 : ℝ) 1 zero_le_one x)) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [valueL_ae_eq_repL u] with x hx
    rw [Real.norm_eq_abs, sq_abs, hx]
  rw [hcongr]
  have hint_lhs : IntegrableOn (fun x ↦ (repL u (projIcc (0 : ℝ) 1 zero_le_one x)) ^ 2)
      (Set.Ioo (0 : ℝ) 1) volume :=
    ((((repL u).continuous.comp continuous_projIcc).pow 2).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hint_rhs : IntegrableOn (fun x : ℝ ↦ x * ‖derivL u‖ ^ 2) (Set.Ioo (0 : ℝ) 1) volume :=
    ((continuous_id.mul continuous_const).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hmono : ∫ x in Set.Ioo (0 : ℝ) 1, (repL u (projIcc (0 : ℝ) 1 zero_le_one x)) ^ 2 ≤
      ∫ x in Set.Ioo (0 : ℝ) 1, x * ‖derivL u‖ ^ 2 :=
    setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun x hx ↦ by
      simpa [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)] using
        repL_sq_le_mul_norm_derivL_sq_of_evalZero_eq_zero u hu0 ⟨x, Ioo_subset_Icc_self hx⟩
  have hint_id : ∫ x in Set.Ioo (0 : ℝ) 1, x = (1 / 2 : ℝ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := fun x _ ↦ by
      simpa using (hasDerivAt_pow 2 x).div_const (2 : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
    norm_num
  exact hmono.trans_eq (by rw [MeasureTheory.integral_mul_const, hint_id])

/-- Weakened unit-constant Poincaré bound `‖valueL u‖^2 ≤ ‖derivL u‖^2` when `evalZeroL u = 0`. -/
theorem norm_valueL_sq_le_norm_derivL_sq_of_evalZero_eq_zero (u : DegenerateH2 hσ)
    (hu0 : evalZeroL u = 0) : ‖valueL u‖ ^ 2 ≤ ‖derivL u‖ ^ 2 := by
  linarith [norm_valueL_sq_le_half_norm_derivL_sq_of_evalZero_eq_zero u hu0,
    sq_nonneg ‖derivL u‖]

/-- Full norm bound `‖u‖^2 ≤ (3 / 2) * ‖derivL u‖^2 + ‖weightedSecondDerivL u‖^2` when
`evalZeroL u = 0`. -/
theorem norm_sq_le_three_halves_derivL_add_weightedSecondDerivL_of_evalZero_eq_zero
    (u : DegenerateH2 hσ) (hu0 : evalZeroL u = 0) :
    ‖u‖ ^ 2 ≤ (3 / 2) * ‖derivL u‖ ^ 2 + ‖weightedSecondDerivL u‖ ^ 2 := by
  linarith [norm_sq_eq u, norm_valueL_sq_le_half_norm_derivL_sq_of_evalZero_eq_zero u hu0]

end PinnedPoincare

section SmoothConstructor

variable {σ : ℝ → ℝ}

private lemma memLp_of_continuousOn_Icc (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) :
    MemLp f 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

private lemma memLp_sqrt_mul_deriv2 (hσ : IsDegenerateWeight σ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) :
    MemLp (fun x ↦ Real.sqrt (σ x) * deriv (deriv f) x) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  memLp_of_continuousOn_Icc _
    ((Real.continuous_sqrt.comp_continuousOn hσ.continuousOn_Icc).mul
      (((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2).continuous_deriv
        le_rfl).continuousOn)

private lemma absolutelyContinuous_of_contDiff_one (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) :
    AbsolutelyContinuousOnInterval g 0 1 :=
  ((LipschitzWith.id).lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
    fun _ _ ↦ hg.contDiffAt

private def w1pOfContDiff (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  let hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  let fLp := (memLp_of_continuousOn_Icc f hf.continuous.continuousOn).toLp f
  let dfLp := (memLp_of_continuousOn_Icc (deriv f) (hf1.continuous_deriv le_rfl).continuousOn).toLp
    (deriv f)
  TauCeti.W1p.mk fLp dfLp <| by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
        f (fun x ↦ innerSL ℝ (deriv f x) v) v := by
      simpa [Pi.smul_def, smul_eq_mul, real_inner_comm, mul_comm] using
        ((absolutelyContinuous_of_contDiff_one f hf1).hasWeakLineDerivOn).smul_direction v
    have hae2 : (fun x ↦ innerSL ℝ (deriv f x) v) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun x ↦ innerSL ℝ (dfLp x) v := by
      filter_upwards [(memLp_of_continuousOn_Icc (deriv f)
        (hf1.continuous_deriv le_rfl).continuousOn).coeFn_toLp] with x hx
      rw [show dfLp x = _ from hx]
    exact (hw.congr_ae (memLp_of_continuousOn_Icc f
      hf.continuous.continuousOn).coeFn_toLp.symm).congr_ae_deriv hae2

/-- Canonical embedding of a globally `C^2` function `f : ℝ → ℝ` into `DegenerateH2 hσ`. -/
def ofContDiff (hσ : IsDegenerateWeight σ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    DegenerateH2 hσ :=
  ofPair (w1pOfContDiff f hf) ((memLp_sqrt_mul_deriv2 hσ f hf).toLp _) fun φ ↦ by
    have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
    have hdf1 : ContDiff ℝ 1 (deriv f) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
    have hibp := (absolutelyContinuous_of_contDiff_one (deriv f)
      hdf1).hasWeakLineDerivOn.integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hL : ∫ x in Set.Ioo (0 : ℝ) 1,
        TauCeti.W1p.gradient (w1pOfContDiff f hf) x * deriv (φ : ℝ → ℝ) x =
        ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • deriv f x := by
      rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
      have hgrad : TauCeti.W1p.gradient (w1pOfContDiff f hf) =
          (memLp_of_continuousOn_Icc (deriv f) (hf1.continuous_deriv le_rfl).continuousOn).toLp
            (deriv f) := TauCeti.W1p.gradient_mk _ _ _
      refine integral_congr_ae ?_
      filter_upwards [(memLp_of_continuousOn_Icc (deriv f)
        (hf1.continuous_deriv le_rfl).continuousOn).coeFn_toLp] with x hx
      rw [hgrad, hx]; simp [smul_eq_mul, mul_comm]
    have hR : ∫ x in Set.Ioo (0 : ℝ) 1,
        (((memLp_sqrt_mul_deriv2 hσ f hf).toLp _ x) / Real.sqrt (σ x)) * (φ : ℝ → ℝ) x =
        ∫ x, (φ : ℝ → ℝ) x • deriv (deriv f) x := by
      rw [← TauCeti.setIntegral_smul_eq_integral_smul]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_sqrt_mul_deriv2 hσ f hf).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
      have hpos : Real.sqrt (σ x) ≠ 0 :=
        (Real.sqrt_pos.mpr (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hxIoo))).ne'
      rw [hx, mul_div_cancel_left₀ _ hpos]; simp [smul_eq_mul, mul_comm]
    rw [hL, hR, hibp]

/-- Almost everywhere on `(0, 1)`, `valueL (ofContDiff hσ f hf)` agrees with `f`. -/
theorem valueL_ofContDiff_ae (hσ : IsDegenerateWeight σ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    (valueL (ofContDiff hσ f hf) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] f := by
  rw [valueL_apply_eq_w1p_value, ofContDiff, toW1pL_ofPair]
  exact (TauCeti.W1p.value_mk _ _ _ : TauCeti.W1p.value (w1pOfContDiff f hf) = _) ▸
    (memLp_of_continuousOn_Icc f hf.continuous.continuousOn).coeFn_toLp

/-- Almost everywhere on `(0, 1)`, `derivL (ofContDiff hσ f hf)` agrees with `deriv f`. -/
theorem derivL_ofContDiff_ae (hσ : IsDegenerateWeight σ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    (derivL (ofContDiff hσ f hf) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] deriv f := by
  rw [derivL_apply_eq_w1p_gradient, ofContDiff, toW1pL_ofPair]
  exact (TauCeti.W1p.gradient_mk _ _ _ : TauCeti.W1p.gradient (w1pOfContDiff f hf) = _) ▸
    (memLp_of_continuousOn_Icc (deriv f)
      ((hf.of_le one_le_two).continuous_deriv le_rfl).continuousOn).coeFn_toLp

/-- Almost everywhere on `(0, 1)`, `weightedSecondDerivL (ofContDiff hσ f hf)` equals
`x ↦ √(σ x) * deriv (deriv f) x`. -/
theorem weightedSecondDerivL_ofContDiff_ae (hσ : IsDegenerateWeight σ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) :
    (weightedSecondDerivL (ofContDiff hσ f hf) : ℝ → ℝ)
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ Real.sqrt (σ x) * deriv (deriv f) x := by
  rw [ofContDiff, weightedSecondDerivL_ofPair]
  exact (memLp_sqrt_mul_deriv2 hσ f hf).coeFn_toLp

/-- Almost everywhere on `(0, 1)`, `weightedCurvatureL (ofContDiff hσ f hf)` equals
`x ↦ σ x * deriv (deriv f) x`. -/
theorem weightedCurvatureL_ofContDiff_ae (hσ : IsDegenerateWeight σ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) :
    (weightedCurvatureL (ofContDiff hσ f hf) : ℝ → ℝ)
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ σ x * deriv (deriv f) x := by
  filter_upwards [weightedCurvatureL_ae_eq (ofContDiff hσ f hf),
    weightedSecondDerivL_ofContDiff_ae hσ f hf,
    ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxIoo
  rw [hx1, hx2, ← mul_assoc,
    Real.mul_self_sqrt (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hxIoo)).le]

/-- The continuous representative of `ofContDiff hσ f hf` evaluates to `f` at every `t ∈ [0, 1]`. -/
@[simp, grind =]
theorem repL_ofContDiff (hσ : IsDegenerateWeight σ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (t : Set.Icc (0 : ℝ) 1) :
    repL (ofContDiff hσ f hf) t = f t.val := by
  let w : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun s ↦ f s.val, hf.continuous.comp continuous_subtypeVal⟩
  have heq : repL (ofContDiff hσ f hf) = w := by
    rw [repL_def, TauCeti.W1p.intervalRepresentativeL_eq_iff, ← valueL_apply_eq_w1p_value]
    filter_upwards [valueL_ofContDiff_ae hσ f hf, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    rw [hx]; simp [w, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxIoo)]
  exact congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g t) heq

/-- Left-endpoint value trace of `ofContDiff hσ f hf`. -/
@[grind =]
theorem evalZeroL_ofContDiff (hσ : IsDegenerateWeight σ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    evalZeroL (ofContDiff hσ f hf) = f 0 := by simp [evalZeroL_apply]

/-- Right-endpoint value trace of `ofContDiff hσ f hf`. -/
@[grind =]
theorem evalOneL_ofContDiff (hσ : IsDegenerateWeight σ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    evalOneL (ofContDiff hσ f hf) = f 1 := by simp [evalOneL_apply]

/-- Right-endpoint derivative trace of `ofContDiff hσ f hf`. -/
@[simp, grind =]
theorem derivOneL_ofContDiff (hσ : IsDegenerateWeight σ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    derivOneL (ofContDiff hσ f hf) = deriv f 1 := by
  have hdf_cont : Continuous (deriv f) := (hf.of_le one_le_two).continuous_deriv le_rfl
  have hae : derivRep (ofContDiff hσ f hf) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] deriv f :=
    (derivL_ae_eq_derivRep (ofContDiff hσ f hf)).symm.trans (derivL_ofContDiff_ae hσ f hf)
  have heq_Ioc : EqOn (derivRep (ofContDiff hσ f hf)) (deriv f) (Set.Ioc (0 : ℝ) 1) :=
    (Measure.eqOn_open_of_ae_eq hae isOpen_Ioo
      ((continuousOn_derivRep_Ioc (ofContDiff hσ f hf)).mono Ioo_subset_Ioc_self)
      hdf_cont.continuousOn).of_subset_closure (continuousOn_derivRep_Ioc (ofContDiff hσ f hf))
      hdf_cont.continuousOn Ioo_subset_Ioc_self
      (by rw [closure_Ioo zero_ne_one]; exact Ioc_subset_Icc_self)
  rw [← derivRep_one]
  exact heq_Ioc ⟨zero_lt_one, le_rfl⟩

/-- On `[0, 1]`, `derivRep (ofContDiff hσ f hf)` agrees pointwise with `deriv f`. -/
theorem derivRep_ofContDiff (hσ : IsDegenerateWeight σ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    derivRep (ofContDiff hσ f hf) x = deriv f x := by
  have hdf1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  rw [derivRep_apply, derivOneL_ofContDiff]
  have hint_eq : ∫ t in x..1, weightedSecondDerivL (ofContDiff hσ f hf) t / Real.sqrt (σ t) =
      ∫ t in x..1, deriv (deriv f) t := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).mp (weightedSecondDerivL_ofContDiff_ae hσ f hf)
    rw [uIoc_of_le hx.2]
    rcases eq_or_lt_of_le hx.2 with rfl | _
    · simp
    · filter_upwards [hae, volume.ae_ne (1 : ℝ)] with t ht hne1 htIoc
      have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt htIoc.1, lt_of_le_of_ne htIoc.2 hne1⟩
      have hpos : Real.sqrt (σ t) ≠ 0 :=
        (Real.sqrt_pos.mpr (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self htIoo))).ne'
      rw [ht htIoo, mul_div_cancel_left₀ _ hpos]
  rw [hint_eq]
  have hftc := intervalIntegral.integral_deriv_eq_sub
    (fun y _ ↦ (hdf1.differentiable one_ne_zero) y)
    ((hdf1.continuous_deriv le_rfl).intervalIntegrable x 1)
  linarith

/-- Left-endpoint derivative trace of `ofContDiff` under weak degeneracy. -/
@[grind =]
theorem derivZeroWL_ofContDiff {hσ : IsDegenerateWeight σ} (hwd : IsWeaklyDegenerate σ)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    derivZeroWL hwd (ofContDiff hσ f hf) = deriv f 0 := by
  rw [derivZeroWL_apply]
  exact derivRep_ofContDiff hσ f hf (left_mem_Icc.2 zero_le_one)

end SmoothConstructor

end DegenerateH2

/-! ### Left-pinned subspace `DegenerateH2Pinned` -/

/-- Closed submodule of `DegenerateH2 hσ` consisting of states with `u(0) = 0`. -/
def degenerateH2PinnedSubmodule {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) :
    ClosedSubmodule ℝ (DegenerateH2 hσ) :=
  (⊥ : ClosedSubmodule ℝ ℝ).comap DegenerateH2.evalZeroL

/-- Membership in `degenerateH2PinnedSubmodule hσ` holds iff `evalZeroL u = 0`. -/
@[simp, grind =]
theorem mem_degenerateH2PinnedSubmodule_iff {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ)
    (u : DegenerateH2 hσ) :
    u ∈ degenerateH2PinnedSubmodule hσ ↔ DegenerateH2.evalZeroL u = 0 := by
  simp [degenerateH2PinnedSubmodule]

/-- Left-pinned degenerate second-order Hilbert Sobolev space `{u ∈ H^2_σ(0, 1) : u(0) = 0}`. -/
def DegenerateH2Pinned {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) : Type :=
  ↥(degenerateH2PinnedSubmodule hσ).toSubmodule

namespace DegenerateH2Pinned

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}

/-- Normed additive commutative group structure on `DegenerateH2Pinned hσ`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DegenerateH2Pinned hσ) :=
  inferInstanceAs (NormedAddCommGroup ↥(degenerateH2PinnedSubmodule hσ).toSubmodule)

/-- Additive commutative group structure on `DegenerateH2Pinned hσ`. -/
instance instAddCommGroup : AddCommGroup (DegenerateH2Pinned hσ) :=
  inferInstanceAs (AddCommGroup ↥(degenerateH2PinnedSubmodule hσ).toSubmodule)

/-- Real Hilbert inner product space structure on `DegenerateH2Pinned hσ`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (DegenerateH2Pinned hσ) :=
  inferInstanceAs (InnerProductSpace ℝ ↥(degenerateH2PinnedSubmodule hσ).toSubmodule)

/-- Real module structure on `DegenerateH2Pinned hσ`. -/
instance instModuleReal : Module ℝ (DegenerateH2Pinned hσ) :=
  inferInstanceAs (Module ℝ ↥(degenerateH2PinnedSubmodule hσ).toSubmodule)

/-- Completeness of `DegenerateH2Pinned hσ` as a closed subspace of `DegenerateH2 hσ`. -/
instance instCompleteSpace : CompleteSpace (DegenerateH2Pinned hσ) :=
  (degenerateH2PinnedSubmodule hσ).isClosed.completeSpace_coe

/-- Isometric continuous linear inclusion `DegenerateH2Pinned hσ →L[ℝ] DegenerateH2 hσ`. -/
def toDegenerateH2L : DegenerateH2Pinned hσ →L[ℝ] DegenerateH2 hσ :=
  (degenerateH2PinnedSubmodule hσ).toSubmodule.subtypeL

/-- `toDegenerateH2L` preserves the norm. -/
@[simp, grind =]
theorem norm_toDegenerateH2L (u : DegenerateH2Pinned hσ) : ‖toDegenerateH2L u‖ = ‖u‖ := (rfl)

/-- Every element of `DegenerateH2Pinned hσ` vanishes at `x = 0`. -/
@[grind =]
theorem evalZero_eq_zero (u : DegenerateH2Pinned hσ) :
    DegenerateH2.evalZeroL (toDegenerateH2L u) = 0 :=
  (mem_degenerateH2PinnedSubmodule_iff hσ u.val).mp u.property

/-- Extensionality for `DegenerateH2Pinned hσ` via `toDegenerateH2L`. -/
@[ext]
theorem ext {u v : DegenerateH2Pinned hσ} (h : toDegenerateH2L u = toDegenerateH2L v) :
    u = v := Subtype.ext h

end DegenerateH2Pinned

/-! ### Unified left-clamped Hilbert space `DegenerateH2Clamped` -/

/-- Closed submodule of `DegenerateH2 hσ` imposing the left-clamped boundary conditions:
`u(0) = 0` and `u'(0) = 0` when `σ` is weakly degenerate, and `u(0) = 0` when `σ` is
strongly degenerate. -/
def degenerateH2ClampedSubmodule {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) :
    ClosedSubmodule ℝ (DegenerateH2 hσ) :=
  @dite _ (IsWeaklyDegenerate σ) (Classical.propDecidable _)
    (fun hwd ↦ ((⊥ : ClosedSubmodule ℝ ℝ).comap DegenerateH2.evalZeroL) ⊓
      ((⊥ : ClosedSubmodule ℝ ℝ).comap (DegenerateH2.derivZeroWL hwd)))
    (fun _ ↦ (⊥ : ClosedSubmodule ℝ ℝ).comap DegenerateH2.evalZeroL)

/-- Regime-independent membership characterization for `degenerateH2ClampedSubmodule hσ`. -/
theorem mem_degenerateH2ClampedSubmodule_iff {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ)
    (u : DegenerateH2 hσ) :
    u ∈ degenerateH2ClampedSubmodule hσ ↔
      DegenerateH2.evalZeroL u = 0 ∧
        ∀ hwd : IsWeaklyDegenerate σ, DegenerateH2.derivZeroWL hwd u = 0 := by
  classical
  dsimp only [degenerateH2ClampedSubmodule]
  split_ifs with hwd
  · simp only [ClosedSubmodule.mem_inf, ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 hwd⟩⟩
  · simp only [ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot]
    exact ⟨fun h1 ↦ ⟨h1, fun h ↦ (hwd h).elim⟩, fun ⟨h1, _⟩ ↦ h1⟩

/-- Under weak degeneracy, membership in `degenerateH2ClampedSubmodule hσ` holds iff
`u(0) = 0` and `u'(0) = 0`. -/
@[grind =]
theorem mem_degenerateH2ClampedSubmodule_iff_of_isWeaklyDegenerate {σ : ℝ → ℝ}
    {hσ : IsDegenerateWeight σ} (hwd : IsWeaklyDegenerate σ) (u : DegenerateH2 hσ) :
    u ∈ degenerateH2ClampedSubmodule hσ ↔
      DegenerateH2.evalZeroL u = 0 ∧ DegenerateH2.derivZeroWL hwd u = 0 := by
  rw [mem_degenerateH2ClampedSubmodule_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 hwd⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩

/-- Under strong degeneracy, membership in `degenerateH2ClampedSubmodule hσ` holds iff
`u(0) = 0`. -/
@[grind =]
theorem mem_degenerateH2ClampedSubmodule_iff_of_isStronglyDegenerate {σ : ℝ → ℝ}
    {hσ : IsDegenerateWeight σ} (hsd : IsStronglyDegenerate σ) (u : DegenerateH2 hσ) :
    u ∈ degenerateH2ClampedSubmodule hσ ↔ DegenerateH2.evalZeroL u = 0 := by
  rw [mem_degenerateH2ClampedSubmodule_iff]
  exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, fun h ↦ (hsd.not_isWeaklyDegenerate h).elim⟩⟩

/-- Unified left-clamped degenerate second-order Hilbert Sobolev space `H^2_{σ, 0}(0, 1)`. -/
def DegenerateH2Clamped {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) : Type :=
  ↥(degenerateH2ClampedSubmodule hσ).toSubmodule

namespace DegenerateH2Clamped

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}

/-- Normed additive commutative group structure on `DegenerateH2Clamped hσ`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DegenerateH2Clamped hσ) :=
  inferInstanceAs (NormedAddCommGroup ↥(degenerateH2ClampedSubmodule hσ).toSubmodule)

/-- Additive commutative group structure on `DegenerateH2Clamped hσ`. -/
instance instAddCommGroup : AddCommGroup (DegenerateH2Clamped hσ) :=
  inferInstanceAs (AddCommGroup ↥(degenerateH2ClampedSubmodule hσ).toSubmodule)

/-- Real Hilbert inner product space structure on `DegenerateH2Clamped hσ`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (DegenerateH2Clamped hσ) :=
  inferInstanceAs (InnerProductSpace ℝ ↥(degenerateH2ClampedSubmodule hσ).toSubmodule)

/-- Real module structure on `DegenerateH2Clamped hσ`. -/
instance instModuleReal : Module ℝ (DegenerateH2Clamped hσ) :=
  inferInstanceAs (Module ℝ ↥(degenerateH2ClampedSubmodule hσ).toSubmodule)

/-- Completeness of `DegenerateH2Clamped hσ` as a closed subspace of `DegenerateH2 hσ`. -/
instance instCompleteSpace : CompleteSpace (DegenerateH2Clamped hσ) :=
  (degenerateH2ClampedSubmodule hσ).isClosed.completeSpace_coe

/-- Isometric continuous linear inclusion `DegenerateH2Clamped hσ →L[ℝ] DegenerateH2 hσ`. -/
def toDegenerateH2L : DegenerateH2Clamped hσ →L[ℝ] DegenerateH2 hσ :=
  (degenerateH2ClampedSubmodule hσ).toSubmodule.subtypeL

/-- `toDegenerateH2L` preserves the norm. -/
@[simp, grind =]
theorem norm_toDegenerateH2L (u : DegenerateH2Clamped hσ) : ‖toDegenerateH2L u‖ = ‖u‖ := (rfl)

/-- Every clamped state vanishes at `x = 0`. -/
@[grind =]
theorem evalZero_eq_zero (u : DegenerateH2Clamped hσ) :
    DegenerateH2.evalZeroL (toDegenerateH2L u) = 0 :=
  ((mem_degenerateH2ClampedSubmodule_iff hσ u.val).mp u.property).1

/-- Under weak degeneracy, every clamped state has vanishing left-endpoint derivative trace. -/
@[grind =]
theorem derivZero_eq_zero_of_isWeaklyDegenerate (hwd : IsWeaklyDegenerate σ)
    (u : DegenerateH2Clamped hσ) :
    DegenerateH2.derivZeroWL hwd (toDegenerateH2L u) = 0 :=
  ((mem_degenerateH2ClampedSubmodule_iff hσ u.val).mp u.property).2 hwd

/-- Isometric continuous linear inclusion `DegenerateH2Clamped hσ →L[ℝ] DegenerateH2Pinned hσ`. -/
def toPinnedL : DegenerateH2Clamped hσ →L[ℝ] DegenerateH2Pinned hσ :=
  LinearMap.mkContinuous
    { toFun u := ⟨toDegenerateH2L u, (mem_degenerateH2PinnedSubmodule_iff hσ _).mpr
        (evalZero_eq_zero u)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun u ↦ by rw [one_mul]; exact le_rfl

/-- Composing `toPinnedL` with `DegenerateH2Pinned.toDegenerateH2L` recovers `toDegenerateH2L`. -/
@[simp, grind =]
theorem toDegenerateH2L_toPinnedL (u : DegenerateH2Clamped hσ) :
    DegenerateH2Pinned.toDegenerateH2L (toPinnedL u) = toDegenerateH2L u := (rfl)

/-- Continuous linear forgetful projection `DegenerateH2Clamped hσ →L[ℝ] H^1(0, 1)`. -/
def toW1pL : DegenerateH2Clamped hσ →L[ℝ] TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  DegenerateH2.toW1pL.comp toDegenerateH2L

/-- Bridge equation for `toW1pL`. -/
@[grind =]
theorem toW1pL_eq (u : DegenerateH2Clamped hσ) :
    toW1pL u = DegenerateH2.toW1pL (toDegenerateH2L u) := (rfl)

/-- Continuous linear `L^2(0, 1)` value projection on `DegenerateH2Clamped hσ`. -/
def valueL : DegenerateH2Clamped hσ →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  DegenerateH2.valueL.comp toDegenerateH2L

/-- Bridge equation for `valueL`. -/
@[grind =]
theorem valueL_eq (u : DegenerateH2Clamped hσ) :
    valueL u = DegenerateH2.valueL (toDegenerateH2L u) := (rfl)

/-- Continuous linear `L^2(0, 1)` first-derivative projection on `DegenerateH2Clamped hσ`. -/
def derivL : DegenerateH2Clamped hσ →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  DegenerateH2.derivL.comp toDegenerateH2L

/-- Bridge equation for `derivL`. -/
@[grind =]
theorem derivL_eq (u : DegenerateH2Clamped hσ) :
    derivL u = DegenerateH2.derivL (toDegenerateH2L u) := (rfl)

/-- Continuous linear `L^2(0, 1)` weighted second-derivative projection `u ↦ √σ u''` on
`DegenerateH2Clamped hσ`. -/
def weightedSecondDerivL :
    DegenerateH2Clamped hσ →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  DegenerateH2.weightedSecondDerivL.comp toDegenerateH2L

/-- Bridge equation for `weightedSecondDerivL`. -/
@[grind =]
theorem weightedSecondDerivL_eq (u : DegenerateH2Clamped hσ) :
    weightedSecondDerivL u = DegenerateH2.weightedSecondDerivL (toDegenerateH2L u) := (rfl)

/-- Continuous linear `L^2(0, 1)` weighted curvature projection `u ↦ σ u''` on
`DegenerateH2Clamped hσ`. -/
def weightedCurvatureL :
    DegenerateH2Clamped hσ →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  DegenerateH2.weightedCurvatureL.comp toDegenerateH2L

/-- Bridge equation for `weightedCurvatureL`. -/
@[grind =]
theorem weightedCurvatureL_eq (u : DegenerateH2Clamped hσ) :
    weightedCurvatureL u = DegenerateH2.weightedCurvatureL (toDegenerateH2L u) := (rfl)

/-- Continuous representative operator `DegenerateH2Clamped hσ →L[ℝ] C([0, 1], ℝ)`. -/
def repL : DegenerateH2Clamped hσ →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  DegenerateH2.repL.comp toDegenerateH2L

/-- Bridge equation for `repL`. -/
@[grind =]
theorem repL_eq (u : DegenerateH2Clamped hσ) :
    repL u = DegenerateH2.repL (toDegenerateH2L u) := (rfl)

/-- Continuous right-endpoint value trace `u ↦ u(1)` on `DegenerateH2Clamped hσ`. -/
def evalOneL : DegenerateH2Clamped hσ →L[ℝ] ℝ :=
  DegenerateH2.evalOneL.comp toDegenerateH2L

/-- Bridge equation for `evalOneL`. -/
@[grind =]
theorem evalOneL_eq (u : DegenerateH2Clamped hσ) :
    evalOneL u = DegenerateH2.evalOneL (toDegenerateH2L u) := (rfl)

/-- Continuous right-endpoint derivative trace `u ↦ u'(1)` on `DegenerateH2Clamped hσ`. -/
def derivOneL : DegenerateH2Clamped hσ →L[ℝ] ℝ :=
  DegenerateH2.derivOneL.comp toDegenerateH2L

/-- Bridge equation for `derivOneL`. -/
@[grind =]
theorem derivOneL_eq (u : DegenerateH2Clamped hσ) :
    derivOneL u = DegenerateH2.derivOneL (toDegenerateH2L u) := (rfl)

/-- Canonical locally absolutely continuous representative of `u'` on `(0, 1]` for a clamped
state `u : DegenerateH2Clamped hσ`. -/
def derivRep (u : DegenerateH2Clamped hσ) (x : ℝ) : ℝ :=
  DegenerateH2.derivRep (toDegenerateH2L u) x

/-- Unapplied definitional equation for `derivRep`. -/
theorem derivRep_def (u : DegenerateH2Clamped hσ) :
    derivRep u = DegenerateH2.derivRep (toDegenerateH2L u) := (rfl)

/-- Pointwise evaluation of `derivRep` via `DegenerateH2.derivRep`. -/
@[simp, grind =]
theorem derivRep_apply (u : DegenerateH2Clamped hσ) (x : ℝ) :
    derivRep u x = DegenerateH2.derivRep (toDegenerateH2L u) x := (rfl)

/-- Extensionality for `DegenerateH2Clamped hσ` via `toDegenerateH2L`. -/
@[ext]
theorem ext {u v : DegenerateH2Clamped hσ} (h : toDegenerateH2L u = toDegenerateH2L v) :
    u = v := Subtype.ext h

/-- Exact Hilbert inner product decomposition on `DegenerateH2Clamped hσ`. -/
theorem inner_eq (u v : DegenerateH2Clamped hσ) :
    ⟪u, v⟫_ℝ =
      (∫ x in Set.Ioo (0 : ℝ) 1, weightedSecondDerivL u x * weightedSecondDerivL v x) +
      (∫ x in Set.Ioo (0 : ℝ) 1, derivL u x * derivL v x) +
      ∫ x in Set.Ioo (0 : ℝ) 1, valueL u x * valueL v x :=
  DegenerateH2.inner_eq (toDegenerateH2L u) (toDegenerateH2L v)

/-- Exact squared Hilbert norm decomposition on `DegenerateH2Clamped hσ`. -/
theorem norm_sq_eq (u : DegenerateH2Clamped hσ) :
    ‖u‖ ^ 2 = ‖weightedSecondDerivL u‖ ^ 2 + ‖derivL u‖ ^ 2 + ‖valueL u‖ ^ 2 :=
  DegenerateH2.norm_sq_eq (toDegenerateH2L u)

/-- Pointwise bound `(repL u t)^2 ≤ t * ‖derivL u‖^2` on `DegenerateH2Clamped hσ`. -/
theorem repL_sq_le_mul_norm_derivL_sq (u : DegenerateH2Clamped hσ) (t : Set.Icc (0 : ℝ) 1) :
    (repL u t) ^ 2 ≤ t.val * ‖derivL u‖ ^ 2 :=
  DegenerateH2.repL_sq_le_mul_norm_derivL_sq_of_evalZero_eq_zero (toDegenerateH2L u)
    (evalZero_eq_zero u) t

/-- Right-endpoint value trace bound `(evalOneL u)^2 ≤ ‖derivL u‖^2` on `DegenerateH2Clamped hσ`. -/
theorem evalOneL_sq_le_norm_derivL_sq (u : DegenerateH2Clamped hσ) :
    (evalOneL u) ^ 2 ≤ ‖derivL u‖ ^ 2 :=
  DegenerateH2.evalOneL_sq_le_norm_derivL_sq_of_evalZero_eq_zero (toDegenerateH2L u)
    (evalZero_eq_zero u)

/-- Sharp Poincaré bound `‖valueL u‖^2 ≤ (1 / 2) * ‖derivL u‖^2` on `DegenerateH2Clamped hσ`. -/
theorem norm_valueL_sq_le_half_norm_derivL_sq (u : DegenerateH2Clamped hσ) :
    ‖valueL u‖ ^ 2 ≤ (1 / 2) * ‖derivL u‖ ^ 2 :=
  DegenerateH2.norm_valueL_sq_le_half_norm_derivL_sq_of_evalZero_eq_zero (toDegenerateH2L u)
    (evalZero_eq_zero u)

/-- Unit-constant Poincaré inequality `‖valueL u‖^2 ≤ ‖derivL u‖^2` on `DegenerateH2Clamped hσ`. -/
theorem norm_valueL_sq_le_norm_derivL_sq (u : DegenerateH2Clamped hσ) :
    ‖valueL u‖ ^ 2 ≤ ‖derivL u‖ ^ 2 :=
  DegenerateH2.norm_valueL_sq_le_norm_derivL_sq_of_evalZero_eq_zero (toDegenerateH2L u)
    (evalZero_eq_zero u)

/-- Full norm bound `‖u‖^2 ≤ (3 / 2) * ‖derivL u‖^2 + ‖weightedSecondDerivL u‖^2` on
`DegenerateH2Clamped hσ`. -/
theorem norm_sq_le_three_halves_derivL_add_weightedSecondDerivL (u : DegenerateH2Clamped hσ) :
    ‖u‖ ^ 2 ≤ (3 / 2) * ‖derivL u‖ ^ 2 + ‖weightedSecondDerivL u‖ ^ 2 :=
  DegenerateH2.norm_sq_le_three_halves_derivL_add_weightedSecondDerivL_of_evalZero_eq_zero
    (toDegenerateH2L u) (evalZero_eq_zero u)

/-- Quantitative right-endpoint derivative trace bound on `DegenerateH2Clamped hσ`. -/
theorem derivOneL_sq_le (u : DegenerateH2Clamped hσ) :
    (derivOneL u) ^ 2 ≤
      2 * (‖derivL u‖ ^ 2 +
        ‖weightedSecondDerivL u‖ ^ 2 / (σ 1 * (2 - degeneracyConst σ))) :=
  DegenerateH2.derivOneL_sq_le (toDegenerateH2L u)

/-- Constructor embedding a `C^2` function `f : ℝ → ℝ` with `f 0 = 0` and `deriv f 0 = 0` into
`DegenerateH2Clamped hσ`. -/
def ofContDiff (hσ : IsDegenerateWeight σ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0) : DegenerateH2Clamped hσ :=
  ⟨DegenerateH2.ofContDiff hσ f hf, (mem_degenerateH2ClampedSubmodule_iff hσ _).mpr
    ⟨by rw [DegenerateH2.evalZeroL_ofContDiff, hf0],
      fun hwd ↦ by rw [DegenerateH2.derivZeroWL_ofContDiff, hdf0]⟩⟩

/-- `toDegenerateH2L` of `ofContDiff` recovers `DegenerateH2.ofContDiff`. -/
@[simp, grind =]
theorem toDegenerateH2L_ofContDiff (hσ : IsDegenerateWeight σ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 2 f) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0) :
    toDegenerateH2L (ofContDiff hσ f hf hf0 hdf0) = DegenerateH2.ofContDiff hσ f hf := (rfl)

/-- Canonical embedding of a compactly supported test function `φ ∈ 𝓓(0, 1)` into
`DegenerateH2Clamped hσ`. -/
def ofTestFunction (hσ : IsDegenerateWeight σ)
    (φ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) : DegenerateH2Clamped hσ :=
  ofContDiff hσ (φ : ℝ → ℝ) (φ.contDiff.of_le (by simp))
    (image_eq_zero_of_notMem_tsupport fun h ↦ by simpa using φ.tsupport_subset h)
    (Function.notMem_support.mp fun h ↦ by simpa using φ.tsupport_subset (support_deriv_subset h))

/-- `toDegenerateH2L` of `ofTestFunction` equals `DegenerateH2.ofContDiff` on `(φ : ℝ → ℝ)`. -/
@[grind =]
theorem toDegenerateH2L_ofTestFunction (hσ : IsDegenerateWeight σ)
    (φ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    toDegenerateH2L (ofTestFunction hσ φ) =
      DegenerateH2.ofContDiff hσ (φ : ℝ → ℝ) (φ.contDiff.of_le (by simp)) := (rfl)

/-- Right-endpoint value trace of `ofTestFunction` vanishes. -/
@[grind =]
theorem evalOneL_ofTestFunction (hσ : IsDegenerateWeight σ)
    (φ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    evalOneL (ofTestFunction hσ φ) = 0 := by
  rw [evalOneL_eq, toDegenerateH2L_ofTestFunction, DegenerateH2.evalOneL_ofContDiff]
  exact image_eq_zero_of_notMem_tsupport fun h ↦ by simpa using φ.tsupport_subset h

/-- Right-endpoint derivative trace of `ofTestFunction` vanishes. -/
@[grind =]
theorem derivOneL_ofTestFunction (hσ : IsDegenerateWeight σ)
    (φ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    derivOneL (ofTestFunction hσ φ) = 0 := by
  rw [derivOneL_eq, toDegenerateH2L_ofTestFunction, DegenerateH2.derivOneL_ofContDiff]
  exact Function.notMem_support.mp fun h ↦
    by simpa using φ.tsupport_subset (support_deriv_subset h)

/-- Almost everywhere on `(0, 1)`, `valueL (ofTestFunction hσ φ)` agrees with `φ`. -/
theorem valueL_ofTestFunction_ae (hσ : IsDegenerateWeight σ)
    (φ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    (valueL (ofTestFunction hσ φ) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      (φ : ℝ → ℝ) := by
  rw [valueL_eq, toDegenerateH2L_ofTestFunction]
  exact DegenerateH2.valueL_ofContDiff_ae hσ (φ : ℝ → ℝ) _

/-- Almost everywhere on `(0, 1)`, `derivL (ofTestFunction hσ φ)` agrees with `deriv φ`. -/
theorem derivL_ofTestFunction_ae (hσ : IsDegenerateWeight σ)
    (φ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    (derivL (ofTestFunction hσ φ) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      deriv (φ : ℝ → ℝ) := by
  rw [derivL_eq, toDegenerateH2L_ofTestFunction]
  exact DegenerateH2.derivL_ofContDiff_ae hσ (φ : ℝ → ℝ) _

/-- Almost everywhere on `(0, 1)`, `weightedSecondDerivL (ofTestFunction hσ φ)` equals
`x ↦ √(σ x) * deriv (deriv φ) x`. -/
theorem weightedSecondDerivL_ofTestFunction_ae (hσ : IsDegenerateWeight σ)
    (φ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    (weightedSecondDerivL (ofTestFunction hσ φ) : ℝ → ℝ)
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ Real.sqrt (σ x) * deriv (deriv (φ : ℝ → ℝ)) x := by
  rw [weightedSecondDerivL_eq, toDegenerateH2L_ofTestFunction]
  exact DegenerateH2.weightedSecondDerivL_ofContDiff_ae hσ (φ : ℝ → ℝ) _

end DegenerateH2Clamped

end MeasureTheory
