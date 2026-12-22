module

public import PaperLib.Analysis.Sobolev.CantileverExt

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# One-Dimensional Sobolev Multiplication, Cantilever Inequalities, and Fourth-Order IBP

This module develops one-dimensional Banach-algebra multiplication on `W^{1,p}(a, b)` and
`W^{2,p}(a, b)` (`1 ≤ p ≤ ∞`, `a < b`), variable-rigidity fourth-order Sobolev integration by
parts, and `TauCeti.Wkp`-namespace results for classical `C⁴([a, b])` trace lifting, the
clamped-left Sobolev subspace, Taylor integral representations, sharp `L²` cantilever bounds,
and twice-iterated Sobolev integration by parts built on `TauCeti`'s canonical operators
(`Wkp.toOrderL`, `Wkp.lineDerivL`, `Wkp.iteratedLineDerivL`, `Wkp.iteratedLineDerivZeroL`) and
`PaperLib.Analysis.Sobolev.IntervalWeakDeriv` / `PaperLib.Analysis.Sobolev.CantileverExt`.

## Main declarations

* `TauCeti.W1p.intervalMulBL`, `TauCeti.W1p.intervalMulBL_comm`,
  `TauCeti.W1p.value_intervalMulBL_ae`, `TauCeti.W1p.intervalRepresentativeL_intervalMulBL`,
  `TauCeti.W1p.gradient_intervalMulBL_ae`,
  `TauCeti.W1p.gradient_intervalMulBL_intervalRepresentativeL_ae`: bounded bilinear pointwise
  multiplication on `W^{1,p}(a, b)` and first-order weak Leibniz rules.
* `TauCeti.Wkp.intervalMulTwoBL`, `TauCeti.Wkp.intervalMulTwoBL_comm`,
  `TauCeti.Wkp.lowerOrder_one_intervalMulTwoBL`, `TauCeti.Wkp.value_intervalMulTwoBL_ae`,
  `TauCeti.Wkp.derivW1pL_intervalMulTwoBL`,
  `TauCeti.Wkp.derivIntervalRepresentativeL_intervalMulTwoBL`,
  `TauCeti.Wkp.gradient_derivW1pL_intervalMulTwoBL_ae`: bounded bilinear pointwise multiplication
  on `W^{2,p}(a, b)` and first- and second-order weak Leibniz rules.
* `TauCeti.Wkp.exists_four_of_contDiffOn_Icc`: classical `C⁴([a, b])` constructor with `[a, b]`
  continuous-representative trace identifications.
* `TauCeti.Wkp.clampedSubmodule`, `TauCeti.Wkp.mem_clampedSubmodule_iff`,
  `TauCeti.Wkp.isClosed_clampedSubmodule`,
  `TauCeti.Wkp.derivIntervalRepresentativeL_eq_integral_of_mem_clampedSubmodule`,
  `TauCeti.Wkp.intervalRepresentativeL_eq_taylor_integral_of_mem_clampedSubmodule`,
  `TauCeti.Wkp.sq_derivIntervalRepresentativeL_le_of_mem_clampedSubmodule`,
  `TauCeti.Wkp.sq_derivIntervalRepresentativeL_right_le_of_mem_clampedSubmodule`,
  `TauCeti.Wkp.integral_sq_gradient_le_of_mem_clampedSubmodule`,
  `TauCeti.Wkp.sq_intervalRepresentativeL_le_of_mem_clampedSubmodule`,
  `TauCeti.Wkp.sq_intervalRepresentativeL_right_le_of_mem_clampedSubmodule`,
  `TauCeti.Wkp.integral_sq_value_le_of_mem_clampedSubmodule`,
  `TauCeti.Wkp.exists_mem_clampedSubmodule_sq_sub`,
  `TauCeti.Wkp.exists_not_mem_clampedSubmodule_violating_poincare`: closed clamped-left subspace,
  Taylor formula, sharp cantilever inequalities, and sharpness/counterexample profiles.
* `TauCeti.Wkp.integral_secondDeriv_mul_intervalRepresentativeL_eq`,
  `TauCeti.Wkp.integral_weightedFourthDeriv_mul_eq`,
  `TauCeti.Wkp.integral_weightedFourthDeriv_mul_eq_of_mem_clampedSubmodule`: twice-iterated and
  variable-rigidity fourth-order Sobolev integration by parts.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2010 (DOI: `10.1007/978-0-387-70914-7`).
* G. Leoni, *A First Course in Sobolev Spaces*, American Mathematical Society, 2017
  (DOI: `10.1090/gsm/181`).
* Onur Baysal, Alemdar Hasanov, Alexandre Kawano, *Exponential stability of damped
  Euler-Bernoulli beam controlled by boundary springs and dampers*, arXiv:2307.06170 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti intervalIntegral
open scoped ContDiff ENNReal Interval Topology

/-! ### Section 1: Pointwise multiplication on `W^{1,p}(a, b)` and `W^{2,p}(a, b)` -/

namespace TauCeti.W1p

section IntervalMultiplicationW1p

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local instance instIsFiniteMeasureCantileverIooW1p : IsFiniteMeasure (volume.restrict
    ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

omit [Fact (1 ≤ p)] in
private lemma hasWeakFDerivOn_of_hasWeakLineDerivOn_one {f f' : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict (Ioo a b))) (hf' : MemLp f' p (volume.restrict (Ioo a b)))
    (hd : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f f' 1) :
    HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (hf.toLp f)
      (fun x ↦ innerSL ℝ (hf'.toLp f' x)) := by
  refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
  have hsmul := hd.smul_direction v
  simp only [smul_eq_mul, mul_one] at hsmul
  refine (hsmul.congr_ae hf.coeFn_toLp.symm).congr_ae_deriv (hf'.coeFn_toLp.mono fun x hx ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]

private lemma memLp_intervalRepresentativeL_mul (hab : a < b)
    (u : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) {h : ℝ → ℝ}
    (hh : MemLp h p (volume.restrict (Ioo a b))) :
    MemLp (fun t ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le t) * h t)
      p (volume.restrict (Ioo a b)) := by
  have hc := (W1p.intervalRepresentativeL hab u).continuous.comp (continuous_projIcc (h := hab.le))
  refine MemLp.of_le (hh.const_mul ‖W1p.intervalRepresentativeL hab u‖)
    (hc.aestronglyMeasurable.mul hh.aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (norm_nonneg (W1p.intervalRepresentativeL hab u))]
  exact mul_le_mul_of_nonneg_right
    (ContinuousMap.norm_coe_le_norm (W1p.intervalRepresentativeL hab u) (projIcc a b hab.le t))
    (norm_nonneg (h t))

private lemma memLp_intervalMul_value (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    MemLp (fun t ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le t) *
      W1p.intervalRepresentativeL hab v (projIcc a b hab.le t)) p (volume.restrict (Ioo a b)) :=
  (memLp_intervalRepresentativeL_mul hab u (Lp.memLp (W1p.value v))).ae_eq <|
    (W1p.value_ae_eq_intervalRepresentativeL hab v).mono fun _ ht ↦ by rw [ht]

private lemma memLp_intervalMul_gradient (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    MemLp (fun t ↦ W1p.gradient u t * W1p.intervalRepresentativeL hab v (projIcc a b hab.le t) +
      W1p.intervalRepresentativeL hab u (projIcc a b hab.le t) * W1p.gradient v t)
      p (volume.restrict (Ioo a b)) :=
  ((memLp_intervalRepresentativeL_mul hab v (Lp.memLp (W1p.gradient u))).ae_eq
    (Eventually.of_forall fun _ ↦ mul_comm _ _)).add
    (memLp_intervalRepresentativeL_mul hab u (Lp.memLp (W1p.gradient v)))

private lemma hasWeakLineDerivOn_intervalMul (hab : a < b)
    (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le t) *
        W1p.intervalRepresentativeL hab v (projIcc a b hab.le t))
      (fun t ↦ W1p.gradient u t * W1p.intervalRepresentativeL hab v (projIcc a b hab.le t) +
        W1p.intervalRepresentativeL hab u (projIcc a b hab.le t) * W1p.gradient v t) 1 := by
  set f : ℝ → ℝ := fun t ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le t)
  set g : ℝ → ℝ := fun t ↦ W1p.intervalRepresentativeL hab v (projIcc a b hab.le t)
  set d : ℝ → ℝ := fun t ↦ W1p.gradient u t * g t + f t * W1p.gradient v t
  have hprod : AbsolutelyContinuousOnInterval (fun t ↦ f t * g t) a b := by
    have hmul : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ q.1 * q.2) := contDiff_mul
    exact ((W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u).prodMk
      (W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab v)).comp_of_contDiffAt
      (φ := fun q : ℝ × ℝ ↦ q.1 * q.2) fun _ _ ↦ hmul.contDiffAt
  have hw := (hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩)
    (v := (1 : ℝ)) (f a * g a)).add
    (hasWeakLineDerivOn_intervalIntegral_left
      ((memLp_intervalMul_gradient hab u v).integrable Fact.out))
  refine (hw.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add d))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hsub : uIcc a t ⊆ uIcc a b :=
    uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self ht))
  have hder : ∀ᵐ s, s ∈ uIoc a t → HasDerivAt (fun r ↦ f r * g r) (d s) s := by
    filter_upwards [W1p.ae_hasDerivAt_intervalRepresentativeL hab u,
      W1p.ae_hasDerivAt_intervalRepresentativeL hab v] with s hsu hsv hsI
    rw [uIoc_of_le ht.1.le] at hsI
    exact (hsu (by rw [uIoc_of_le hab.le]; exact ⟨hsI.1, hsI.2.trans ht.2.le⟩)).mul
      (hsv (by rw [uIoc_of_le hab.le]; exact ⟨hsI.1, hsI.2.trans ht.2.le⟩))
  have hftc : ∫ s in a..t, d s = f t * g t - f a * g a :=
    (hprod.mono hsub).integral_eq_sub_of_ae_hasDerivAt hder
  simp only [Pi.add_apply]; linarith

private def intervalMulFun (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  W1p.mk ((memLp_intervalMul_value hab u v).toLp _) ((memLp_intervalMul_gradient hab u v).toLp _)
    (hasWeakFDerivOn_of_hasWeakLineDerivOn_one (memLp_intervalMul_value hab u v)
      (memLp_intervalMul_gradient hab u v) (hasWeakLineDerivOn_intervalMul hab u v))

private lemma value_intervalMulFun_ae (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    (W1p.value (intervalMulFun hab u v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ W1p.intervalRepresentativeL hab u (projIcc a b hab.le t) *
        W1p.intervalRepresentativeL hab v (projIcc a b hab.le t) := by
  rw [intervalMulFun, W1p.value_mk]; exact (memLp_intervalMul_value hab u v).coeFn_toLp

private lemma gradient_intervalMulFun_ae (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    (W1p.gradient (intervalMulFun hab u v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ W1p.gradient u t * W1p.intervalRepresentativeL hab v (projIcc a b hab.le t) +
        W1p.intervalRepresentativeL hab u (projIcc a b hab.le t) * W1p.gradient v t := by
  rw [intervalMulFun, W1p.gradient_mk]; exact (memLp_intervalMul_gradient hab u v).coeFn_toLp

private lemma intervalRepresentativeL_intervalMulFun (hab : a < b)
    (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.intervalRepresentativeL hab (intervalMulFun hab u v) =
      W1p.intervalRepresentativeL hab u * W1p.intervalRepresentativeL hab v :=
  (W1p.intervalRepresentativeL_eq_iff hab _ _).2 (value_intervalMulFun_ae hab u v)

private lemma norm_intervalMulFun_le (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    ‖intervalMulFun hab u v‖ ≤ 3 * ‖W1p.intervalRepresentativeL (p := p) hab‖ * ‖u‖ * ‖v‖ := by
  set U := ‖W1p.intervalRepresentativeL hab u‖
  set V := ‖W1p.intervalRepresentativeL hab v‖
  have hval : ‖W1p.value (intervalMulFun hab u v)‖ ≤ U * ‖W1p.value v‖ := by
    have hU : 0 ≤ U := norm_nonneg _
    rw [← Real.norm_of_nonneg hU, ← norm_smul]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [value_intervalMulFun_ae hab u v, W1p.value_ae_eq_intervalRepresentativeL hab v,
      Lp.coeFn_smul U (W1p.value v)] with t ht hvt hsm
    rw [ht, ← hvt, hsm, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Real.norm_of_nonneg hU]
    exact mul_le_mul_of_nonneg_right
      (ContinuousMap.norm_coe_le_norm (W1p.intervalRepresentativeL hab u) (projIcc a b hab.le t))
      (norm_nonneg (W1p.value v t))
  have hgrad : ‖W1p.gradient (intervalMulFun hab u v)‖ ≤
      V * ‖W1p.gradient u‖ + U * ‖W1p.gradient v‖ := by
    refine Lp.norm_le_add_of_ae_norm_le (norm_nonneg _) (norm_nonneg _)
      ((gradient_intervalMulFun_ae hab u v).mono fun t ht ↦ ?_)
    rw [ht]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, mul_comm ‖W1p.gradient u t‖]
      exact mul_le_mul_of_nonneg_right
        (ContinuousMap.norm_coe_le_norm (W1p.intervalRepresentativeL hab v) (projIcc a b hab.le t))
        (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (ContinuousMap.norm_coe_le_norm (W1p.intervalRepresentativeL hab u) (projIcc a b hab.le t))
        (norm_nonneg _)
  have hsum := W1p.norm_le_norm_value_add_norm_gradient (intervalMulFun hab u v)
  have h1 : U * ‖W1p.value v‖ ≤ ‖W1p.intervalRepresentativeL (p := p) hab‖ * ‖u‖ * ‖v‖ :=
    mul_le_mul ((W1p.intervalRepresentativeL (p := p) hab).le_opNorm u)
      (W1p.norm_value_le v) (norm_nonneg _) (by positivity)
  have h2 : V * ‖W1p.gradient u‖ ≤ ‖W1p.intervalRepresentativeL (p := p) hab‖ * ‖u‖ * ‖v‖ := by
    calc
      V * ‖W1p.gradient u‖ ≤ (‖W1p.intervalRepresentativeL (p := p) hab‖ * ‖v‖) * ‖u‖ :=
        mul_le_mul ((W1p.intervalRepresentativeL (p := p) hab).le_opNorm v)
          (W1p.norm_gradient_le u) (norm_nonneg _) (by positivity)
      _ = ‖W1p.intervalRepresentativeL (p := p) hab‖ * ‖u‖ * ‖v‖ := by ring
  have h3 : U * ‖W1p.gradient v‖ ≤ ‖W1p.intervalRepresentativeL (p := p) hab‖ * ‖u‖ * ‖v‖ :=
    mul_le_mul ((W1p.intervalRepresentativeL (p := p) hab).le_opNorm u)
      (W1p.norm_gradient_le v) (norm_nonneg _) (by positivity)
  linarith

/-- **Pointwise Sobolev multiplication on `W^{1,p}(a, b)` (`1 ≤ p ≤ ∞`) as a bounded bilinear
operator.** Every factor in `W^{1,p}(a, b)` admits a bounded absolutely continuous representative
on `[a, b]`, so the pointwise product defines a bounded bilinear map on `W^{1,p}(a, b)`. -/
def intervalMulBL (hab : a < b) :
    W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p →L[ℝ]
      W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (intervalMulFun hab)
      (fun u₁ u₂ v ↦ W1p.intervalRepresentativeL_injective hab <| by
        rw [map_add, intervalRepresentativeL_intervalMulFun, intervalRepresentativeL_intervalMulFun,
          intervalRepresentativeL_intervalMulFun, map_add, add_mul])
      (fun c u v ↦ W1p.intervalRepresentativeL_injective hab <| by
        rw [map_smul, intervalRepresentativeL_intervalMulFun,
          intervalRepresentativeL_intervalMulFun, map_smul, smul_mul_assoc])
      (fun u v₁ v₂ ↦ W1p.intervalRepresentativeL_injective hab <| by
        rw [map_add, intervalRepresentativeL_intervalMulFun, intervalRepresentativeL_intervalMulFun,
          intervalRepresentativeL_intervalMulFun, map_add, mul_add])
      (fun c u v ↦ W1p.intervalRepresentativeL_injective hab <| by
        rw [map_smul, intervalRepresentativeL_intervalMulFun,
          intervalRepresentativeL_intervalMulFun, map_smul, mul_smul_comm]))
    (3 * ‖W1p.intervalRepresentativeL (p := p) hab‖) (norm_intervalMulFun_le hab)

/-- The canonical continuous representative of `W1p.intervalMulBL hab u v` on `[a, b]` is the
pointwise product of the continuous representatives of `u` and `v`. -/
@[simp↓]
theorem intervalRepresentativeL_intervalMulBL (hab : a < b)
    (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.intervalRepresentativeL hab (W1p.intervalMulBL hab u v) =
      W1p.intervalRepresentativeL hab u * W1p.intervalRepresentativeL hab v :=
  intervalRepresentativeL_intervalMulFun hab u v

/-- Pointwise Sobolev multiplication on `W^{1,p}(a, b)` is commutative. -/
theorem intervalMulBL_comm (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    W1p.intervalMulBL hab u v = W1p.intervalMulBL hab v u :=
  W1p.intervalRepresentativeL_injective hab <| by
    rw [W1p.intervalRepresentativeL_intervalMulBL, W1p.intervalRepresentativeL_intervalMulBL,
      mul_comm]

/-- Almost everywhere on `(a, b)`, the `L^p` value of `W1p.intervalMulBL hab u v` is the pointwise
product of `W1p.value u` and `W1p.value v`. -/
theorem value_intervalMulBL_ae (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    (W1p.value (W1p.intervalMulBL hab u v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ W1p.value u x * W1p.value v x := by
  filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab (W1p.intervalMulBL hab u v),
    W1p.value_ae_eq_intervalRepresentativeL hab u,
    W1p.value_ae_eq_intervalRepresentativeL hab v] with x hmul hu hv
  rw [hmul, W1p.intervalRepresentativeL_intervalMulBL, mul_apply, ← hu, ← hv]

/-- **First-order weak Leibniz rule (representative form):** almost everywhere on `(a, b)`, the
weak gradient of `W1p.intervalMulBL hab u v` equals `u' * v_rep + u_rep * v'`. -/
theorem gradient_intervalMulBL_intervalRepresentativeL_ae (hab : a < b)
    (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    (W1p.gradient (W1p.intervalMulBL hab u v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ W1p.gradient u x * W1p.intervalRepresentativeL hab v (projIcc a b hab.le x) +
        W1p.intervalRepresentativeL hab u (projIcc a b hab.le x) * W1p.gradient v x :=
  gradient_intervalMulFun_ae hab u v

/-- **First-order weak Leibniz rule (`L^p`-value form):** almost everywhere on `(a, b)`, the weak
gradient of `W1p.intervalMulBL hab u v` equals `u' * v + u * v'`. -/
theorem gradient_intervalMulBL_ae (hab : a < b) (u v : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    (W1p.gradient (W1p.intervalMulBL hab u v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ W1p.gradient u x * W1p.value v x + W1p.value u x * W1p.gradient v x := by
  filter_upwards [W1p.gradient_intervalMulBL_intervalRepresentativeL_ae hab u v,
    W1p.value_ae_eq_intervalRepresentativeL hab u,
    W1p.value_ae_eq_intervalRepresentativeL hab v] with x hgrad hu hv
  rw [hgrad, ← hu, ← hv]

end IntervalMultiplicationW1p

end TauCeti.W1p

namespace TauCeti.Wkp

private lemma intervalIntegral_congr_ae_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [integral_of_le hab, integral_Ioc_eq_integral_Ioo, integral_congr_ae h,
    ← integral_Ioc_eq_integral_Ioo, ← integral_of_le hab]

section IntervalMultiplicationWkp

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local instance instIsFiniteMeasureCantileverIooWkp : IsFiniteMeasure (volume.restrict
    ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩

private def smulOneCLM : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)

private lemma gradient_intervalMulBL_eq_value_leibniz (hab : a < b)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    W1p.gradient (W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.firstOrderL 1 v)) =
      W1p.value (W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.firstOrderL 1 v) +
        W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.derivW1pL a b p v)) := by
  rw [map_add]
  apply Lp.ext
  filter_upwards [W1p.gradient_intervalMulBL_ae hab (Wkp.firstOrderL 1 u) (Wkp.firstOrderL 1 v),
    Lp.coeFn_add (W1p.value (W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.firstOrderL 1 v)))
      (W1p.value (W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.derivW1pL a b p v))),
    W1p.value_intervalMulBL_ae hab (Wkp.derivW1pL a b p u) (Wkp.firstOrderL 1 v),
    W1p.value_intervalMulBL_ae hab (Wkp.firstOrderL 1 u) (Wkp.derivW1pL a b p v)]
    with x hgrad hadd h1 h2
  rw [hgrad, hadd, Pi.add_apply, h1, h2, Wkp.value_derivW1pL u, Wkp.value_derivW1pL v,
    ← Wkp.firstOrder_one u, ← Wkp.firstOrder_one v, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply]

private def intervalMulTwoFun (hab : a < b) (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 :=
  let w₁ := W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.firstOrderL 1 v)
  let dw := W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.firstOrderL 1 v) +
    W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.derivW1pL a b p v)
  let D := smulOneCLM.compLpL p (volume.restrict (Ioo a b)) (W1p.gradient dw)
  Wkp.mk 0 w₁ D <| by
    rw [Wkp.iteratedGradient_zero (w₁ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 1),
      gradient_intervalMulBL_eq_value_leibniz hab u v]
    refine (W1p.hasWeakFDerivOn dw).congr_ae_deriv ?_
    filter_upwards [smulOneCLM.coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := p)
      (W1p.gradient dw)] with x hx
    exact ContinuousLinearMap.ext fun y ↦ by
      rw [hx]; simp [smulOneCLM, innerSL_apply_apply, RCLike.inner_apply]

private lemma lowerOrder_one_intervalMulTwoFun (hab : a < b)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.lowerOrder 1 (intervalMulTwoFun hab u v) =
      W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.firstOrderL 1 v) :=
  Wkp.lowerOrder_mk 0 _ _ _

private lemma norm_intervalMulTwoFun_le (hab : a < b)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    ‖intervalMulTwoFun hab u v‖ ≤ 5 * ‖W1p.intervalMulBL (p := p) hab‖ * ‖u‖ * ‖v‖ := by
  set M := ‖W1p.intervalMulBL (p := p) hab‖
  have hM : 0 ≤ M := norm_nonneg _
  set w₁ := W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.firstOrderL 1 v)
  set dw := W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.firstOrderL 1 v) +
    W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.derivW1pL a b p v)
  have hsum : ‖intervalMulTwoFun hab u v‖ ≤
      ‖w₁‖ + ‖smulOneCLM.compLpL p (volume.restrict (Ioo a b)) (W1p.gradient dw)‖ := by
    have h := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 (intervalMulTwoFun hab u v)
    rwa [lowerOrder_one_intervalMulTwoFun, show Wkp.iteratedGradient 1 (intervalMulTwoFun hab u v) =
      smulOneCLM.compLpL p (volume.restrict (Ioo a b)) (W1p.gradient dw) from
      Wkp.iteratedGradient_mk 0 _ _ _] at h
  have hu₁ : ‖Wkp.firstOrderL 1 u‖ ≤ ‖u‖ := by
    rw [Wkp.firstOrderL_apply, Wkp.firstOrder_one]; exact Wkp.norm_lowerOrder_le 1 u
  have hv₁ : ‖Wkp.firstOrderL 1 v‖ ≤ ‖v‖ := by
    rw [Wkp.firstOrderL_apply, Wkp.firstOrder_one]; exact Wkp.norm_lowerOrder_le 1 v
  have hw₁ : ‖w₁‖ ≤ M * ‖u‖ * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm₂ _ _ _).trans <|
      mul_le_mul (mul_le_mul_of_nonneg_left hu₁ hM) hv₁ (norm_nonneg _) (by positivity)
  have hsmulOne : ‖smulOneCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun _ ↦ by
        simp [smulOneCLM, mul_comm]
  have hcomp : ‖smulOneCLM.compLpL p (volume.restrict (Ioo a b))‖ ≤ 1 :=
    (ContinuousLinearMap.norm_compLpL_le (p := p) (μ := volume.restrict (Ioo a b))
      (L := smulOneCLM)).trans hsmulOne
  have hD : ‖smulOneCLM.compLpL p (volume.restrict (Ioo a b)) (W1p.gradient dw)‖ ≤ ‖dw‖ :=
    ((ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right hcomp (norm_nonneg _)).trans_eq (one_mul _))).trans
      (W1p.norm_gradient_le dw)
  have hdu : ‖Wkp.derivW1pL a b p u‖ ≤ 2 * ‖u‖ :=
    ((Wkp.derivW1pL a b p).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right Wkp.norm_derivW1pL_le (norm_nonneg u))
  have hdv : ‖Wkp.derivW1pL a b p v‖ ≤ 2 * ‖v‖ :=
    ((Wkp.derivW1pL a b p).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right Wkp.norm_derivW1pL_le (norm_nonneg v))
  have hdw1 : ‖W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.firstOrderL 1 v)‖ ≤
      2 * M * ‖u‖ * ‖v‖ := by
    calc
      ‖W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.firstOrderL 1 v)‖
          ≤ M * (2 * ‖u‖) * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm₂ _ _ _).trans <|
          mul_le_mul (mul_le_mul_of_nonneg_left hdu hM) hv₁ (norm_nonneg _)
            (mul_nonneg hM (by positivity))
      _ = 2 * M * ‖u‖ * ‖v‖ := by ring
  have hdw2 : ‖W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.derivW1pL a b p v)‖ ≤
      2 * M * ‖u‖ * ‖v‖ := by
    calc
      ‖W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.derivW1pL a b p v)‖
          ≤ M * ‖u‖ * (2 * ‖v‖) :=
        (ContinuousLinearMap.le_opNorm₂ _ _ _).trans <|
          mul_le_mul (mul_le_mul_of_nonneg_left hu₁ hM) hdv (norm_nonneg _)
            (mul_nonneg hM (norm_nonneg _))
      _ = 2 * M * ‖u‖ * ‖v‖ := by ring
  have htri := norm_add_le (W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.firstOrderL 1 v))
    (W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.derivW1pL a b p v))
  linarith

private lemma ext_firstOrderL_one {x y : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2}
    (h : Wkp.firstOrderL 1 x = Wkp.firstOrderL 1 y) : x = y := by
  rw [Wkp.firstOrderL_apply, Wkp.firstOrderL_apply, Wkp.firstOrder_one, Wkp.firstOrder_one] at h
  exact Wkp.ext_lowerOrder 1 h

private lemma firstOrderL_one_intervalMulTwoFun (hab : a < b)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.firstOrderL 1 (intervalMulTwoFun hab u v) =
      W1p.intervalMulBL hab (Wkp.firstOrderL 1 u) (Wkp.firstOrderL 1 v) := by
  rw [Wkp.firstOrderL_apply, Wkp.firstOrder_one]
  exact lowerOrder_one_intervalMulTwoFun hab u v

private lemma intervalMulTwoFun_add_left (hab : a < b)
    (u₁ u₂ v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    intervalMulTwoFun hab (u₁ + u₂) v =
      intervalMulTwoFun hab u₁ v + intervalMulTwoFun hab u₂ v :=
  ext_firstOrderL_one <| by
    rw [(Wkp.firstOrderL 1).map_add, firstOrderL_one_intervalMulTwoFun,
      firstOrderL_one_intervalMulTwoFun, firstOrderL_one_intervalMulTwoFun,
      (Wkp.firstOrderL 1).map_add, (W1p.intervalMulBL hab).map_add, add_apply]

private lemma intervalMulTwoFun_smul_left (hab : a < b) (c : ℝ)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    intervalMulTwoFun hab (c • u) v = c • intervalMulTwoFun hab u v :=
  ext_firstOrderL_one <| by
    rw [(Wkp.firstOrderL 1).map_smul, firstOrderL_one_intervalMulTwoFun,
      firstOrderL_one_intervalMulTwoFun, (Wkp.firstOrderL 1).map_smul,
      (W1p.intervalMulBL hab).map_smul, smul_apply]

private lemma intervalMulTwoFun_add_right (hab : a < b)
    (u v₁ v₂ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    intervalMulTwoFun hab u (v₁ + v₂) =
      intervalMulTwoFun hab u v₁ + intervalMulTwoFun hab u v₂ :=
  ext_firstOrderL_one <| by
    rw [(Wkp.firstOrderL 1).map_add, firstOrderL_one_intervalMulTwoFun,
      firstOrderL_one_intervalMulTwoFun, firstOrderL_one_intervalMulTwoFun,
      (Wkp.firstOrderL 1).map_add, (W1p.intervalMulBL hab (Wkp.firstOrderL 1 u)).map_add]

private lemma intervalMulTwoFun_smul_right (hab : a < b) (c : ℝ)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    intervalMulTwoFun hab u (c • v) = c • intervalMulTwoFun hab u v :=
  ext_firstOrderL_one <| by
    rw [(Wkp.firstOrderL 1).map_smul, firstOrderL_one_intervalMulTwoFun,
      firstOrderL_one_intervalMulTwoFun, (Wkp.firstOrderL 1).map_smul,
      (W1p.intervalMulBL hab (Wkp.firstOrderL 1 u)).map_smul]

/-- **Pointwise Sobolev multiplication on `W^{2,p}(a, b)` (`1 ≤ p ≤ ∞`) as a bounded bilinear
operator.** Lifts `W1p.intervalMulBL` to second order via the weak Leibniz derivative in
`W^{1,p}(a, b)`. -/
def intervalMulTwoBL (hab : a < b) :
    Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 →L[ℝ]
      Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 →L[ℝ] Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2 :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (intervalMulTwoFun (p := p) hab)
      (intervalMulTwoFun_add_left hab) (intervalMulTwoFun_smul_left hab)
      (intervalMulTwoFun_add_right hab) (intervalMulTwoFun_smul_right hab))
    (5 * ‖W1p.intervalMulBL (p := p) hab‖) (norm_intervalMulTwoFun_le hab)

/-- Forgetting the second derivative of `Wkp.intervalMulTwoBL hab u v` recovers
`W1p.intervalMulBL hab` applied to the first-order parts. -/
theorem lowerOrder_one_intervalMulTwoBL (hab : a < b)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.lowerOrder 1 (Wkp.intervalMulTwoBL hab u v) =
      W1p.intervalMulBL hab (Wkp.lowerOrder 1 u) (Wkp.lowerOrder 1 v) := by
  change Wkp.lowerOrder 1 (intervalMulTwoFun hab u v) = _
  rw [lowerOrder_one_intervalMulTwoFun, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply,
    Wkp.firstOrder_one, Wkp.firstOrder_one]

/-- Pointwise Sobolev multiplication on `W^{2,p}(a, b)` is commutative. -/
theorem intervalMulTwoBL_comm (hab : a < b) (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.intervalMulTwoBL hab u v = Wkp.intervalMulTwoBL hab v u := by
  apply Wkp.ext_lowerOrder 1
  rw [Wkp.lowerOrder_one_intervalMulTwoBL, Wkp.lowerOrder_one_intervalMulTwoBL,
    ← Wkp.firstOrder_one u, ← Wkp.firstOrder_one v, W1p.intervalMulBL_comm]

/-- Almost everywhere on `(a, b)`, the `L^p` value of `Wkp.intervalMulTwoBL hab u v` is the
pointwise product of `Wkp.value 2 u` and `Wkp.value 2 v`. -/
theorem value_intervalMulTwoBL_ae (hab : a < b) (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    (Wkp.value 2 (Wkp.intervalMulTwoBL hab u v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ Wkp.value 2 u x * Wkp.value 2 v x := by
  rw [← Wkp.value_lowerOrder_one (Wkp.intervalMulTwoBL hab u v),
    Wkp.lowerOrder_one_intervalMulTwoBL, ← Wkp.firstOrder_one u, ← Wkp.firstOrder_one v]
  filter_upwards [W1p.value_intervalMulBL_ae hab (Wkp.firstOrder 1 u) (Wkp.firstOrder 1 v)]
    with x hx
  rwa [Wkp.value_firstOrder, Wkp.value_firstOrder] at hx

/-- **`W^{1,p}`-level Leibniz rule on `W^{2,p}(a, b)`.** The weak first derivative of
`Wkp.intervalMulTwoBL hab u v` in `W^{1,p}(a, b)` decomposes as `u' * v + u * v'`. -/
theorem derivW1pL_intervalMulTwoBL (hab : a < b) (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.derivW1pL a b p (Wkp.intervalMulTwoBL hab u v) =
      W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.lowerOrder 1 v) +
        W1p.intervalMulBL hab (Wkp.lowerOrder 1 u) (Wkp.derivW1pL a b p v) := by
  apply W1p.ext_value
  rw [Wkp.value_derivW1pL, Wkp.lowerOrder_one_intervalMulTwoBL, ← Wkp.firstOrder_one u,
    ← Wkp.firstOrder_one v, ← Wkp.firstOrderL_apply, ← Wkp.firstOrderL_apply]
  exact gradient_intervalMulBL_eq_value_leibniz hab u v

/-- **`C([a, b])`-level Leibniz rule on `W^{2,p}(a, b)`.** The continuous representative of the
weak first derivative of `Wkp.intervalMulTwoBL hab u v` satisfies the product rule everywhere on
`[a, b]`. -/
theorem derivIntervalRepresentativeL_intervalMulTwoBL (hab : a < b)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    Wkp.derivIntervalRepresentativeL hab (Wkp.intervalMulTwoBL hab u v) =
      Wkp.derivIntervalRepresentativeL hab u *
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) +
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) *
        Wkp.derivIntervalRepresentativeL hab v := by
  rw [Wkp.derivIntervalRepresentativeL_def, Wkp.derivW1pL_intervalMulTwoBL,
    ← Wkp.firstOrder_one u, ← Wkp.firstOrder_one v, map_add,
    W1p.intervalRepresentativeL_intervalMulBL, W1p.intervalRepresentativeL_intervalMulBL,
    ← Wkp.derivIntervalRepresentativeL_def, ← Wkp.derivIntervalRepresentativeL_def]

/-- **Second-order weak Leibniz rule on `W^{2,p}(a, b)`.** Almost everywhere on `(a, b)`, the weak
second derivative of `Wkp.intervalMulTwoBL hab u v` equals `u'' * v + 2 * u' * v' + u * v''`. -/
theorem gradient_derivW1pL_intervalMulTwoBL_ae (hab : a < b)
    (u v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :
    (W1p.gradient (Wkp.derivW1pL a b p (Wkp.intervalMulTwoBL hab u v)) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦
        W1p.gradient (Wkp.derivW1pL a b p u) x *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) (projIcc a b hab.le x) +
        2 * Wkp.derivIntervalRepresentativeL hab u (projIcc a b hab.le x) *
          Wkp.derivIntervalRepresentativeL hab v (projIcc a b hab.le x) +
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) (projIcc a b hab.le x) *
          W1p.gradient (Wkp.derivW1pL a b p v) x := by
  have hgu' := Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab u
  have hgv' := Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab v
  rw [← Wkp.firstOrder_one u] at hgu'
  rw [← Wkp.firstOrder_one v] at hgv'
  rw [Wkp.derivW1pL_intervalMulTwoBL, ← Wkp.firstOrder_one u, ← Wkp.firstOrder_one v, map_add]
  filter_upwards [Lp.coeFn_add
      (W1p.gradient (W1p.intervalMulBL hab (Wkp.derivW1pL a b p u) (Wkp.firstOrder 1 v)))
      (W1p.gradient (W1p.intervalMulBL hab (Wkp.firstOrder 1 u) (Wkp.derivW1pL a b p v))),
    W1p.gradient_intervalMulBL_intervalRepresentativeL_ae hab
      (Wkp.derivW1pL a b p u) (Wkp.firstOrder 1 v),
    W1p.gradient_intervalMulBL_intervalRepresentativeL_ae hab
      (Wkp.firstOrder 1 u) (Wkp.derivW1pL a b p v), hgu', hgv']
    with x hadd h1 h2 hgu hgv
  rw [hadd, Pi.add_apply, h1, h2, hgu, hgv, ← Wkp.derivIntervalRepresentativeL_def,
    ← Wkp.derivIntervalRepresentativeL_def]
  ring

end IntervalMultiplicationWkp

/-! ### Section 2: Classical `C⁴([a, b])` constructor with `[a, b]` trace identifications -/

section ClassicalFour

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo (f : ℝ → ℝ) :
    ∀ (i : ℕ) {x : ℝ}, x ∈ Ioo a b →
      iteratedDerivWithin i f (Icc a b) x = iteratedDeriv i f x
  | 0, _, _ => rfl
  | i + 1, x, hx => by
      rw [iteratedDerivWithin_succ, iteratedDeriv_succ,
        derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact Filter.EventuallyEq.deriv_eq <|
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun _ hy ↦
          iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo f i hy

/-- **Classical `C⁴([a, b])` constructor for `W^{4,p}(a, b)` with `[a, b]` trace
identifications.** If `a < b` and `f ∈ C⁴([a, b])`, then `f` lifts to `w ∈ W^{4,p}(a, b)` whose
weak derivatives of orders `0..4` agree almost everywhere on `(a, b)` with `iteratedDeriv i f`,
and whose continuous representatives on `[a, b]` (for `Wkp.toOrderL` and
`Wkp.iteratedLineDerivL 2 2`, values and first derivatives) equal the interval derivatives of `f`
at every point of `[a, b]`. -/
theorem exists_four_of_contDiffOn_Icc (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 4 f (Icc a b)) :
    ∃ w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 4,
      (Wkp.value 4 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f ∧
      (W1p.gradient (Wkp.lowerOrder 1 (Wkp.toOrderL (by decide : 2 ≤ 4) w)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] deriv f ∧
      (Wkp.value 2 (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 2 f ∧
      (W1p.gradient
          (Wkp.lowerOrder 1 (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 3 f ∧
      (W1p.gradient
          (Wkp.derivW1pL a b p (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w)) : ℝ → ℝ)
        =ᵐ[volume.restrict (Ioo a b)] iteratedDeriv 4 f ∧
      (∀ x : Icc a b,
        W1p.intervalRepresentativeL hab
          (Wkp.lowerOrder 1 (Wkp.toOrderL (by decide : 2 ≤ 4) w)) x = f x) ∧
      (∀ x : Icc a b,
        Wkp.derivIntervalRepresentativeL hab (Wkp.toOrderL (by decide : 2 ≤ 4) w) x =
          derivWithin f (Icc a b) x) ∧
      (∀ x : Icc a b,
        W1p.intervalRepresentativeL hab
            (Wkp.lowerOrder 1 (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w)) x =
          iteratedDerivWithin 2 f (Icc a b) x) ∧
      (∀ x : Icc a b,
        Wkp.derivIntervalRepresentativeL hab
            (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w) x =
          iteratedDerivWithin 3 f (Icc a b) x) := by
  obtain ⟨w, hc0, hc1, hc2, hc3, hw4⟩ := Sobolev.exists_four_of_contDiffOn_Icc (p := p) hab hf
  have hc0' : ∀ x : Icc a b,
      W1p.intervalRepresentativeL hab
        (Wkp.lowerOrder 1 (Wkp.toOrderL (by decide : 2 ≤ 4) w)) x = f x :=
    fun x ↦ by rw [hc0 x, iteratedDerivWithin_zero]
  have hc1' : ∀ x : Icc a b,
      Wkp.derivIntervalRepresentativeL hab (Wkp.toOrderL (by decide : 2 ≤ 4) w) x =
        derivWithin f (Icc a b) x :=
    fun x ↦ by rw [hc1 x, iteratedDerivWithin_one]
  refine ⟨w, ?_, ?_, ?_, ?_, ?_, hc0', hc1', hc2, hc3⟩
  · rw [← Wkp.value_toOrderL (by decide : 2 ≤ 4) w, ← Wkp.value_lowerOrder_one]
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab
        (Wkp.lowerOrder 1 (Wkp.toOrderL (by decide : 2 ≤ 4) w)),
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, hc0', projIcc_of_mem hab.le (Ioo_subset_Icc_self htI)]
  · filter_upwards [Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab
        (Wkp.toOrderL (by decide : 2 ≤ 4) w), ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, hc1', projIcc_of_mem hab.le (Ioo_subset_Icc_self htI), ← iteratedDerivWithin_one,
      iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo f 1 htI, iteratedDeriv_one]
  · rw [← Wkp.value_lowerOrder_one]
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab
        (Wkp.lowerOrder 1 (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w)),
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, hc2, projIcc_of_mem hab.le (Ioo_subset_Icc_self htI),
      iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo f 2 htI]
  · filter_upwards [Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab
        (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w),
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, hc3, projIcc_of_mem hab.le (Ioo_subset_Icc_self htI),
      iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo f 3 htI]
  · have h4eq :
        W1p.gradient (Wkp.derivW1pL a b p (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w)) =
          Wkp.iteratedLineDerivZeroL 4 (fun _ ↦ (1 : ℝ)) w := by
      rw [← Sobolev.iteratedLineDerivZeroL_two_eq_gradient,
        ← Sobolev.iteratedLineDerivZeroL_four_eq]
    rw [h4eq]
    filter_upwards [hw4, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, iteratedDerivWithin_Icc_eq_iteratedDeriv_of_mem_Ioo f 4 htI]

end ClassicalFour

/-! ### Section 3: Closed clamped-left subspace and sharp cantilever inequalities -/

section ClampedCantilever

section GeneralExponent

variable {a b : ℝ}

/-- **The clamped-left Sobolev subspace** of `W^{2,p}(a, b)` (`1 ≤ p ≤ ∞`), consisting of
second-order Sobolev functions whose continuous value and first-derivative representatives vanish at
the left endpoint `a`. -/
@[expose] def clampedSubmodule (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) :=
  Sobolev.clampedW2pSubmodule hab p

/-- Definitional characterization of `Wkp.clampedSubmodule` as the intersection of the left
endpoint value and derivative trace kernels. -/
theorem clampedSubmodule_def (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Wkp.clampedSubmodule hab p =
      LinearMap.ker ((ContinuousMap.evalCLM ℝ (⟨a, left_mem_Icc.2 hab.le⟩ : Icc a b)).comp
        ((W1p.intervalRepresentativeL (p := p) hab).comp (Wkp.firstOrderL 1))).toLinearMap ⊓
      LinearMap.ker ((ContinuousMap.evalCLM ℝ (⟨a, left_mem_Icc.2 hab.le⟩ : Icc a b)).comp
        (Wkp.derivIntervalRepresentativeL (p := p) hab)).toLinearMap := by
  ext u
  rw [Wkp.clampedSubmodule, Sobolev.mem_clampedW2pSubmodule_iff, Sobolev.traceLeft0L_apply,
    Sobolev.traceLeft1L_apply]
  simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply]
  rw [Wkp.firstOrderL_apply 1 u, Wkp.firstOrder_one u]

/-- Membership in `Wkp.clampedSubmodule hab p` holds if and only if both left-endpoint traces
vanish. -/
@[grind =]
theorem mem_clampedSubmodule_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {hab : a < b}
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2} :
    u ∈ Wkp.clampedSubmodule hab p ↔
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
        Wkp.derivIntervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0 := by
  rw [Wkp.clampedSubmodule, Sobolev.mem_clampedW2pSubmodule_iff, Sobolev.traceLeft0L_apply,
    Sobolev.traceLeft1L_apply]

/-- `Wkp.clampedSubmodule hab p` is a closed linear subspace of `W^{2,p}(a, b)`. -/
theorem isClosed_clampedSubmodule (hab : a < b) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (Wkp.clampedSubmodule hab p : Set (Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2)) :=
  Sobolev.isClosed_clampedW2pSubmodule hab p

/-- **First-derivative integral representation on `Wkp.clampedSubmodule`:** for `u` clamped at `a`
and `x ∈ [a, b]`, `u'(x) = ∫ s in a..x, u''(s)`. -/
theorem derivIntervalRepresentativeL_eq_integral_of_mem_clampedSubmodule
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2} (hu : u ∈ Wkp.clampedSubmodule hab p)
    (x : Icc a b) :
    Wkp.derivIntervalRepresentativeL hab u x =
      ∫ s in a..x.val, W1p.gradient (Wkp.derivW1pL a b p u) s := by
  rw [← Sobolev.iteratedLineDerivZeroL_two_eq_gradient a b p u]
  exact Sobolev.derivIntervalRepresentativeL_eq_integral_of_mem_clampedW2p hab hu x

/-- **Taylor integral representation on `Wkp.clampedSubmodule` (`1 ≤ p ≤ ∞`):** for every
`u ∈ Wkp.clampedSubmodule hab p` and `x ∈ [a, b]`, `u(x) = ∫ s in a..x, (x - s) * u''(s)`. -/
theorem intervalRepresentativeL_eq_taylor_integral_of_mem_clampedSubmodule
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2} (hu : u ∈ Wkp.clampedSubmodule hab p)
    (x : Icc a b) :
    W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) x =
      ∫ s in a..x.val, (x.val - s) * W1p.gradient (Wkp.derivW1pL a b p u) s := by
  rw [← Sobolev.iteratedLineDerivZeroL_two_eq_gradient a b p u]
  exact Sobolev.intervalRepresentativeL_eq_taylor_integral_of_mem_clampedW2p hab hu x

end GeneralExponent

section HilbertCantilever

variable {a b : ℝ}

/-- **Pointwise first-derivative cantilever bound:** for `u ∈ Wkp.clampedSubmodule hab 2` and
`x ∈ [a, b]`, `(u'(x)) ^ 2 ≤ (x - a) * ∫_a^b (u'') ^ 2`. -/
theorem sq_derivIntervalRepresentativeL_le_of_mem_clampedSubmodule (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ Wkp.clampedSubmodule hab 2)
    (x : Icc a b) :
    (Wkp.derivIntervalRepresentativeL hab u x) ^ 2 ≤
      (x.val - a) * ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 := by
  rw [← Sobolev.iteratedLineDerivZeroL_two_eq_gradient a b 2 u]
  exact Sobolev.sq_derivIntervalRepresentativeL_le_clampedH2 hab hu x

/-- **Right-endpoint first-derivative cantilever trace bound:** for
`u ∈ Wkp.clampedSubmodule hab 2`, `(u'(b)) ^ 2 ≤ (b - a) * ∫_a^b (u'') ^ 2`. -/
theorem sq_derivIntervalRepresentativeL_right_le_of_mem_clampedSubmodule (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ Wkp.clampedSubmodule hab 2) :
    (Wkp.derivIntervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩) ^ 2 ≤
      (b - a) * ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 := by
  rw [← Sobolev.iteratedLineDerivZeroL_two_eq_gradient a b 2 u]
  exact Sobolev.sq_derivIntervalRepresentativeL_right_le_clampedH2 hab hu

/-- **First-derivative cantilever Poincaré inequality:** for `u ∈ Wkp.clampedSubmodule hab 2`,
`∫_a^b (u') ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫_a^b (u'') ^ 2`. -/
theorem integral_sq_gradient_le_of_mem_clampedSubmodule (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ Wkp.clampedSubmodule hab 2) :
    ∫ x in a..b, (W1p.gradient (Wkp.lowerOrder 1 u) x) ^ 2 ≤
      (b - a) ^ 2 / 2 * ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 := by
  rw [← Sobolev.iteratedLineDerivZeroL_two_eq_gradient a b 2 u]
  exact Sobolev.integral_sq_gradient_le_clampedH2 hab hu

/-- **Pointwise value cantilever bound:** for `u ∈ Wkp.clampedSubmodule hab 2` and `x ∈ [a, b]`,
`(u(x)) ^ 2 ≤ ((x - a) ^ 3 / 3) * ∫_a^b (u'') ^ 2`. -/
theorem sq_intervalRepresentativeL_le_of_mem_clampedSubmodule (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ Wkp.clampedSubmodule hab 2)
    (x : Icc a b) :
    (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) x) ^ 2 ≤
      (x.val - a) ^ 3 / 3 * ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 := by
  rw [← Sobolev.iteratedLineDerivZeroL_two_eq_gradient a b 2 u]
  exact Sobolev.sq_intervalRepresentativeL_le_clampedH2 hab hu x

/-- **Right-endpoint value cantilever trace bound:** for `u ∈ Wkp.clampedSubmodule hab 2`,
`(u(b)) ^ 2 ≤ ((b - a) ^ 3 / 3) * ∫_a^b (u'') ^ 2`. -/
theorem sq_intervalRepresentativeL_right_le_of_mem_clampedSubmodule (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ Wkp.clampedSubmodule hab 2) :
    (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 u) ⟨b, right_mem_Icc.2 hab.le⟩) ^ 2 ≤
      (b - a) ^ 3 / 3 * ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 := by
  rw [← Sobolev.iteratedLineDerivZeroL_two_eq_gradient a b 2 u]
  exact Sobolev.sq_intervalRepresentativeL_right_le_clampedH2 hab hu

/-- **Value cantilever Poincaré inequality:** for `u ∈ Wkp.clampedSubmodule hab 2`,
`∫_a^b u ^ 2 ≤ ((b - a) ^ 4 / 12) * ∫_a^b (u'') ^ 2`. -/
theorem integral_sq_value_le_of_mem_clampedSubmodule (hab : a < b)
    {u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hu : u ∈ Wkp.clampedSubmodule hab 2) :
    ∫ x in a..b, (Wkp.value 2 u x) ^ 2 ≤
      (b - a) ^ 4 / 12 * ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 := by
  rw [← Sobolev.iteratedLineDerivZeroL_two_eq_gradient a b 2 u]
  exact Sobolev.integral_sq_value_le_clampedH2 hab hu

/-- **Sharpness profile for the clamped cantilever inequality:** the quadratic function
`x ↦ (x - a) ^ 2` defines a nonzero element of `Wkp.clampedSubmodule hab 2` attaining exact
equality `(u'(b)) ^ 2 = (b - a) * ∫_a^b (u'') ^ 2`. -/
theorem exists_mem_clampedSubmodule_sq_sub (hab : a < b) :
    ∃ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      u ∈ Wkp.clampedSubmodule hab 2 ∧
      u ≠ 0 ∧
      (Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] (fun x ↦ (x - a) ^ 2) ∧
      (Wkp.derivIntervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩) ^ 2 =
        (b - a) * ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2 := by
  obtain ⟨u, hclamp, hne, hval, heq⟩ := Sobolev.exists_mem_clampedH2_sq_sub hab
  rw [Sobolev.iteratedLineDerivZeroL_two_eq_gradient a b 2 u] at heq
  exact ⟨u, hclamp, hne, hval, heq⟩

/-- **Non-clamped counterexample:** the constant function `1` defines an element of `W^{2,2}(a, b)`
outside `Wkp.clampedSubmodule hab 2` that violates the clamped cantilever Poincaré inequality. -/
theorem exists_not_mem_clampedSubmodule_violating_poincare (hab : a < b) :
    ∃ u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2,
      u ∉ Wkp.clampedSubmodule hab 2 ∧
      ¬ (∫ x in a..b, (Wkp.value 2 u x) ^ 2 ≤
        (b - a) ^ 4 / 12 * ∫ s in a..b, (W1p.gradient (Wkp.derivW1pL a b 2 u) s) ^ 2) := by
  obtain ⟨u, hnot, hviol⟩ := Sobolev.exists_not_mem_clampedH2_violating_poincare hab
  rw [Sobolev.iteratedLineDerivZeroL_two_eq_gradient a b 2 u] at hviol
  exact ⟨u, hnot, hviol⟩

end HilbertCantilever

end ClampedCantilever

/-! ### Section 4: Twice-iterated and fourth-order Sobolev integration by parts -/

section FourthOrderIBP

/-- **Twice-iterated Sobolev integration by parts on `(a, b)`.**
For `1 ≤ p, q ≤ ∞`, `m ∈ W^{2,p}(a, b)`, and `v ∈ W^{2,q}(a, b)`,
`∫_a^b m'' v = (m'(b) v(b) - m'(a) v(a)) - (m(b) v'(b) - m(a) v'(a)) + ∫_a^b m v''`. -/
theorem integral_secondDeriv_mul_intervalRepresentativeL_eq
    {a b : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hab : a < b)
    (m : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p 2) (v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ q 2) :
    ∫ x in a..b,
        W1p.gradient (Wkp.derivW1pL a b p m) x *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) (projIcc a b hab.le x) =
      (Wkp.derivIntervalRepresentativeL hab m ⟨b, right_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) ⟨b, right_mem_Icc.2 hab.le⟩ -
        Wkp.derivIntervalRepresentativeL hab m ⟨a, left_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) ⟨a, left_mem_Icc.2 hab.le⟩) -
      (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 m) ⟨b, right_mem_Icc.2 hab.le⟩ *
          Wkp.derivIntervalRepresentativeL hab v ⟨b, right_mem_Icc.2 hab.le⟩ -
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 m) ⟨a, left_mem_Icc.2 hab.le⟩ *
          Wkp.derivIntervalRepresentativeL hab v ⟨a, left_mem_Icc.2 hab.le⟩) +
      ∫ x in a..b,
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 m) (projIcc a b hab.le x) *
          W1p.gradient (Wkp.derivW1pL a b q v) x := by
  have h := Sobolev.integral_secondDeriv_mul_intervalRepresentativeL_eq hab m v
  rw [Sobolev.iteratedLineDerivZeroL_two_eq_gradient,
    Sobolev.iteratedLineDerivZeroL_two_eq_gradient,
    Sobolev.traceRight1L_apply, Sobolev.traceRight0L_apply,
    Sobolev.traceLeft1L_apply, Sobolev.traceLeft0L_apply,
    Sobolev.traceRight0L_apply, Sobolev.traceRight1L_apply,
    Sobolev.traceLeft0L_apply, Sobolev.traceLeft1L_apply] at h
  exact h

/-- **Variable-rigidity fourth-order Sobolev integration by parts on `(a, b)`.**
For `r ∈ W^{2,2}(a, b)`, `w ∈ W^{4,2}(a, b)`, and `v ∈ W^{2,2}(a, b)`, forming the bending-moment
product `m = Wkp.intervalMulTwoBL hab r (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ 1) w) ∈ W^{2,2}(a, b)`
gives `∫_a^b (r w'')'' v = [(r w'')' v]_a^b - [r w'' v']_a^b + ∫_a^b r w'' v''`. -/
theorem integral_weightedFourthDeriv_mul_eq {a b : ℝ} (hab : a < b)
    (r : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4)
    (v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    ∫ x in a..b,
        W1p.gradient (Wkp.derivW1pL a b 2
          (Wkp.intervalMulTwoBL hab r
            (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w))) x *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) (projIcc a b hab.le x) =
      (Wkp.derivIntervalRepresentativeL hab
          (Wkp.intervalMulTwoBL hab r (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w))
          ⟨b, right_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) ⟨b, right_mem_Icc.2 hab.le⟩ -
        Wkp.derivIntervalRepresentativeL hab
          (Wkp.intervalMulTwoBL hab r (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w))
          ⟨a, left_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) ⟨a, left_mem_Icc.2 hab.le⟩) -
      (W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 r) ⟨b, right_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab
            (Wkp.lowerOrder 1 (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w))
            ⟨b, right_mem_Icc.2 hab.le⟩ *
          Wkp.derivIntervalRepresentativeL hab v ⟨b, right_mem_Icc.2 hab.le⟩ -
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 r) ⟨a, left_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab
            (Wkp.lowerOrder 1 (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w))
            ⟨a, left_mem_Icc.2 hab.le⟩ *
          Wkp.derivIntervalRepresentativeL hab v ⟨a, left_mem_Icc.2 hab.le⟩) +
      ∫ x in a..b,
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 r) (projIcc a b hab.le x) *
          W1p.gradient (Wkp.derivW1pL a b 2 (Wkp.toOrderL (by decide : 2 ≤ 4) w)) x *
          W1p.gradient (Wkp.derivW1pL a b 2 v) x := by
  let w2 : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 := Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w
  have hibp := Wkp.integral_secondDeriv_mul_intervalRepresentativeL_eq hab
    (Wkp.intervalMulTwoBL hab r w2) v
  have hrep : W1p.intervalRepresentativeL hab
      (Wkp.lowerOrder 1 (Wkp.intervalMulTwoBL hab r w2)) =
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 r) *
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 w2) := by
    rw [Wkp.lowerOrder_one_intervalMulTwoBL, ← Wkp.firstOrder_one r,
      ← Wkp.firstOrder_one w2, W1p.intervalRepresentativeL_intervalMulBL]
  have hcongr : ∫ x in a..b,
      W1p.intervalRepresentativeL hab
        (Wkp.lowerOrder 1 (Wkp.intervalMulTwoBL hab r w2))
        (projIcc a b hab.le x) * W1p.gradient (Wkp.derivW1pL a b 2 v) x =
      ∫ x in a..b,
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 r) (projIcc a b hab.le x) *
          W1p.gradient (Wkp.derivW1pL a b 2 (Wkp.toOrderL (by decide : 2 ≤ 4) w)) x *
          W1p.gradient (Wkp.derivW1pL a b 2 v) x := by
    refine intervalIntegral_congr_ae_Ioo hab.le ?_
    have hw := W1p.value_ae_eq_intervalRepresentativeL hab (Wkp.firstOrder 1 w2)
    rw [Wkp.value_firstOrder,
      Wkp.value_iteratedLineDerivL_eq_iteratedLineDerivZeroL 2 2 (fun _ ↦ (1 : ℝ)) w,
      Sobolev.iteratedLineDerivZeroL_two_eq_gradient] at hw
    exact hw.mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [hrep, ← Wkp.firstOrder_one r, ← Wkp.firstOrder_one w2,
        mul_apply, ← hx]
  rw [hibp, hcongr, hrep, ← Wkp.firstOrder_one r, ← Wkp.firstOrder_one w2,
    mul_apply, mul_apply]

/-- **Clamped variable-rigidity fourth-order Sobolev integration by parts.**
When the test function `v` lies in `Wkp.clampedSubmodule hab 2`, the `x = a` boundary terms vanish
identically, leaving only the free-end boundary terms at `x = b` and the symmetric bending energy
pairing `∫_a^b r w'' v''`. -/
theorem integral_weightedFourthDeriv_mul_eq_of_mem_clampedSubmodule {a b : ℝ} (hab : a < b)
    (r : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) (w : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 4)
    {v : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2} (hv : v ∈ Wkp.clampedSubmodule hab 2) :
    ∫ x in a..b,
        W1p.gradient (Wkp.derivW1pL a b 2
          (Wkp.intervalMulTwoBL hab r
            (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w))) x *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) (projIcc a b hab.le x) =
      Wkp.derivIntervalRepresentativeL hab
          (Wkp.intervalMulTwoBL hab r (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w))
          ⟨b, right_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 v) ⟨b, right_mem_Icc.2 hab.le⟩ -
      W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 r) ⟨b, right_mem_Icc.2 hab.le⟩ *
          W1p.intervalRepresentativeL hab
            (Wkp.lowerOrder 1 (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w))
            ⟨b, right_mem_Icc.2 hab.le⟩ *
          Wkp.derivIntervalRepresentativeL hab v ⟨b, right_mem_Icc.2 hab.le⟩ +
      ∫ x in a..b,
        W1p.intervalRepresentativeL hab (Wkp.lowerOrder 1 r) (projIcc a b hab.le x) *
          W1p.gradient (Wkp.derivW1pL a b 2 (Wkp.toOrderL (by decide : 2 ≤ 4) w)) x *
          W1p.gradient (Wkp.derivW1pL a b 2 v) x := by
  obtain ⟨hv0, hv1⟩ := Wkp.mem_clampedSubmodule_iff.1 hv
  rw [Wkp.integral_weightedFourthDeriv_mul_eq hab r w v, hv1, mul_zero, sub_zero]
  linarith [congrArg (Wkp.derivIntervalRepresentativeL hab
    (Wkp.intervalMulTwoBL hab r (Wkp.iteratedLineDerivL 2 2 (fun _ ↦ (1 : ℝ)) w))
    ⟨a, left_mem_Icc.2 hab.le⟩ * ·) hv0]

end FourthOrderIBP

end TauCeti.Wkp

end
