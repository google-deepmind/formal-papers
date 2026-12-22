/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Sum of Translates Functions: Kernels, External Fields, Simplices, and Maxima

Foundational definitions and APIs for Fenton's sum of translates method on the unit interval
$[0, 1]$ and the additive unit circle $\mathbb{T} = \mathbb{R} / \mathbb{Z}$ (`UnitAddCircle`),
with extended-real values in $\underline{\mathbb{R}} = \mathbb{R} \cup \{-\infty\}$ represented
by `EReal` (bounded away from `⊤`).

## Main declarations

* **Kernel predicates and log-sine kernel**:
  `SumOfTranslates.IsKernelFun`, `SumOfTranslates.IsSingularKernel`,
  `SumOfTranslates.IsStrictConcaveKernel`, `SumOfTranslates.IsPeriodicKernel`,
  `SumOfTranslates.HasPeriodizedMonotonicity`, `SumOfTranslates.logSinKernel`,
  `SumOfTranslates.isKernelFun_logSinKernel`, `SumOfTranslates.isSingularKernel_logSinKernel`,
  `SumOfTranslates.isStrictConcaveKernel_logSinKernel`,
  `SumOfTranslates.isPeriodicKernel_logSinKernel`,
  `SumOfTranslates.hasPeriodizedMonotonicity_logSinKernel`.
* **External field predicates**:
  `SumOfTranslates.IsFieldFunOnIcc`, `SumOfTranslates.IsPeriodicFieldFun`.
* **Interval, lifted cyclic, and torus simplices and cutting maps**:
  `SumOfTranslates.extendedNode`, `SumOfTranslates.intervalSimplex`,
  `SumOfTranslates.closedIntervalSimplex`, `SumOfTranslates.intervalPiece`,
  `SumOfTranslates.liftedCyclicSimplex`, `SumOfTranslates.openLiftedCyclicSimplex`,
  `SumOfTranslates.liftedArc`, `SumOfTranslates.torusCut`, `SumOfTranslates.torusCutInv`,
  `SumOfTranslates.torusLift0`, `SumOfTranslates.torusClosedArc`,
  `SumOfTranslates.closedTorusSimplex`, `SumOfTranslates.openTorusSimplex`,
  `SumOfTranslates.torusDiag`, `SumOfTranslates.torusArc`.
* **Sum of translates functions and minimax/maximin envelopes**:
  `SumOfTranslates.pureSumTranslates`, `SumOfTranslates.sumTranslates`,
  `SumOfTranslates.intervalMax`, `SumOfTranslates.intervalMaxSup`,
  `SumOfTranslates.intervalMaxInf`, `SumOfTranslates.intervalMinimax`,
  `SumOfTranslates.intervalMaximin`, `SumOfTranslates.torusFun`,
  `SumOfTranslates.liftedArcMax`, `SumOfTranslates.liftedMaxSup`,
  `SumOfTranslates.liftedMaxInf`, `SumOfTranslates.torusPureSumTranslates`,
  `SumOfTranslates.torusSumTranslates`, `SumOfTranslates.torusArcMax`,
  `SumOfTranslates.torusMaxSup`, `SumOfTranslates.torusMaxInf`,
  `SumOfTranslates.torusMinimax`, `SumOfTranslates.torusMaximin`,
  `SumOfTranslates.IsTorusEquioscillating`.

## References

* Béla Nagy, Szilárd Gy. Révész, *On the weighted trigonometric Bojanov-Chebyshev extremal
  problem*, arXiv:2309.06083 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace SumOfTranslates

/-! ### Kernel functions and periodized monotonicity -/

/-- A function $K : [-1, 1] \to \mathrm{EReal}$ is a kernel function if it takes finite real
values on $(-1, 0) \cup (0, 1)$, is concave on both $(-1, 0)$ and $(0, 1)$, never takes `⊤` on
$[-1, 1]$, and is extended continuous at $-1$, $0$, and $1$. -/
structure IsKernelFun (K : ℝ → EReal) : Prop where
  ne_top : ∀ t ∈ Icc (-1 : ℝ) 1, K t ≠ ⊤
  ne_bot_neg : ∀ t ∈ Ioo (-1 : ℝ) 0, K t ≠ ⊥
  ne_bot_pos : ∀ t ∈ Ioo (0 : ℝ) 1, K t ≠ ⊥
  concave_neg : ConcaveOn ℝ (Ioo (-1 : ℝ) 0) (fun t ↦ (K t).toReal)
  concave_pos : ConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ (K t).toReal)
  continuousAt_zero : ContinuousAt K 0
  continuousWithinAt_neg_one : ContinuousWithinAt K (Ici (-1 : ℝ)) (-1)
  continuousWithinAt_one : ContinuousWithinAt K (Iic (1 : ℝ)) 1

/-- A kernel function is singular if $K(0) = -\infty$. -/
def IsSingularKernel (K : ℝ → EReal) : Prop := K 0 = ⊥

/-- Unfolding lemma for `IsSingularKernel`. -/
theorem isSingularKernel_def (K : ℝ → EReal) : IsSingularKernel K ↔ K 0 = ⊥ := Iff.rfl

/-- Characterization of `IsSingularKernel`. -/
theorem isSingularKernel_iff {K : ℝ → EReal} : IsSingularKernel K ↔ K 0 = ⊥ := Iff.rfl

/-- A kernel function is strictly concave if its real part is strictly concave on both $(-1, 0)$
and $(0, 1)$. -/
def IsStrictConcaveKernel (K : ℝ → EReal) : Prop :=
  StrictConcaveOn ℝ (Ioo (-1 : ℝ) 0) (fun t ↦ (K t).toReal) ∧
    StrictConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ (K t).toReal)

/-- Unfolding lemma for `IsStrictConcaveKernel`. -/
theorem isStrictConcaveKernel_def (K : ℝ → EReal) :
    IsStrictConcaveKernel K ↔
      StrictConcaveOn ℝ (Ioo (-1 : ℝ) 0) (fun t ↦ (K t).toReal) ∧
        StrictConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ (K t).toReal) := Iff.rfl

/-- Characterization of `IsStrictConcaveKernel`. -/
theorem isStrictConcaveKernel_iff {K : ℝ → EReal} :
    IsStrictConcaveKernel K ↔
      StrictConcaveOn ℝ (Ioo (-1 : ℝ) 0) (fun t ↦ (K t).toReal) ∧
        StrictConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ (K t).toReal) := Iff.rfl

/-- A periodic kernel function is a kernel function extending $1$-periodically to $\mathbb{R}$. -/
def IsPeriodicKernel (K : ℝ → EReal) : Prop :=
  IsKernelFun K ∧ Function.Periodic K 1

/-- Unfolding lemma for `IsPeriodicKernel`. -/
theorem isPeriodicKernel_def (K : ℝ → EReal) :
    IsPeriodicKernel K ↔ IsKernelFun K ∧ Function.Periodic K 1 := Iff.rfl

/-- Characterization of `IsPeriodicKernel`. -/
theorem isPeriodicKernel_iff {K : ℝ → EReal} :
    IsPeriodicKernel K ↔ IsKernelFun K ∧ Function.Periodic K 1 := Iff.rfl

/-- Periodized $c$-monotonicity $(PM_c)$: $K'(t) - K'(t - 1) \ge c$ for almost every
$t \in [0, 1]$. -/
def HasPeriodizedMonotonicity (K : ℝ → EReal) (c : ℝ) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
    c ≤ deriv (fun s ↦ (K s).toReal) t - deriv (fun s ↦ (K s).toReal) (t - 1)

/-- Unfolding lemma for `HasPeriodizedMonotonicity`. -/
theorem hasPeriodizedMonotonicity_def (K : ℝ → EReal) (c : ℝ) :
    HasPeriodizedMonotonicity K c ↔
      ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
        c ≤ deriv (fun s ↦ (K s).toReal) t - deriv (fun s ↦ (K s).toReal) (t - 1) := Iff.rfl

/-- A $1$-periodic kernel satisfies periodized $0$-monotonicity $(PM_0)$. -/
theorem IsPeriodicKernel.hasPeriodizedMonotonicity_zero {K : ℝ → EReal}
    (hK : IsPeriodicKernel K) : HasPeriodizedMonotonicity K 0 := by
  refine ae_of_all _ fun t ↦ ?_
  have hper : (fun s ↦ (K (s - 1)).toReal) = (fun s ↦ (K s).toReal) := by
    ext s
    have h1 : K (s - 1) = K s := by
      simpa using (hK.2 (s - 1)).symm
    rw [h1]
  have hd : deriv (fun s ↦ (K s).toReal) (t - 1) = deriv (fun s ↦ (K s).toReal) t := by
    have hcomp : deriv (fun s ↦ (K (s - 1)).toReal) t = deriv (fun s ↦ (K s).toReal) (t - 1) := by
      simpa using deriv_comp_sub_const (fun s ↦ (K s).toReal) 1 t
    rw [← hcomp, hper]
  rw [hd, sub_self]

/-! ### The log-sine kernel -/

/-- The log-trigonometric kernel $K_{\sin}(t) = \log \lvert \sin(\pi t) \rvert$ (with value `⊥`
at integer points). -/
def logSinKernel (t : ℝ) : EReal :=
  if Real.sin (Real.pi * t) = 0 then ⊥ else (Real.log |Real.sin (Real.pi * t)| : EReal)

/-- Definitional formula for `logSinKernel`. -/
theorem logSinKernel_def (t : ℝ) :
    logSinKernel t =
      if Real.sin (Real.pi * t) = 0 then ⊥
      else (Real.log |Real.sin (Real.pi * t)| : EReal) := rfl

/-- On $(0, 1)$, `logSinKernel` evaluates to $\log \sin(\pi t)$. -/
@[simp, grind =]
theorem logSinKernel_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    logSinKernel t = (Real.log (Real.sin (Real.pi * t)) : EReal) := by
  have hpos : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
      (by nlinarith [Real.pi_pos, ht.2])
  simp [logSinKernel_def, hpos.ne', abs_of_pos hpos]

/-- On $(-1, 0)$, `logSinKernel` evaluates to $\log (-\sin(\pi t))$. -/
@[simp, grind =]
theorem logSinKernel_of_mem_Ioo_neg {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 0) :
    logSinKernel t = (Real.log (-Real.sin (Real.pi * t)) : EReal) := by
  have hneg : Real.sin (Real.pi * t) < 0 := by
    have hp : 0 < Real.sin (Real.pi * (-t)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (neg_pos.mpr ht.2))
        (by nlinarith [Real.pi_pos, ht.1])
    have : Real.sin (Real.pi * (-t)) = -Real.sin (Real.pi * t) := by
      rw [mul_neg, Real.sin_neg]
    linarith
  simp [logSinKernel_def, hneg.ne, abs_of_neg hneg]

/-- Evenness of `logSinKernel`. -/
@[simp, grind =]
theorem logSinKernel_neg (t : ℝ) : logSinKernel (-t) = logSinKernel t := by
  simp [logSinKernel_def, mul_neg, Real.sin_neg, abs_neg]

/-- Unit periodicity of `logSinKernel`. -/
theorem periodic_logSinKernel : Function.Periodic logSinKernel 1 := by
  intro t
  have hsin : Real.sin (Real.pi * (t + 1)) = -Real.sin (Real.pi * t) := by
    rw [mul_add, mul_one, Real.sin_add_pi]
  simp [logSinKernel_def, hsin, abs_neg]

/-- `logSinKernel` vanishes to `⊥` at integer points. -/
@[simp]
theorem logSinKernel_int (k : ℤ) : logSinKernel k = ⊥ := by
  have hsin : Real.sin (Real.pi * k) = 0 := by
    rw [mul_comm]
    exact Real.sin_int_mul_pi k
  simp [logSinKernel_def, hsin]

/-- `logSinKernel` is `⊥` at `0`. -/
@[simp]
theorem logSinKernel_zero : logSinKernel 0 = ⊥ := by
  simpa using logSinKernel_int 0

/-- `logSinKernel` is `⊥` at `-1`. -/
theorem logSinKernel_neg_one : logSinKernel (-1) = ⊥ := by
  simpa using logSinKernel_int (-1)

/-- `logSinKernel` is `⊥` at `1`. -/
@[simp]
theorem logSinKernel_one : logSinKernel 1 = ⊥ := by
  simpa using logSinKernel_int 1

/-- `logSinKernel` never takes `⊤`. -/
theorem logSinKernel_ne_top (t : ℝ) : logSinKernel t ≠ ⊤ := by
  rw [logSinKernel_def]
  split_ifs <;> simp

/-- Real value of `logSinKernel` on `(0, 1)`. -/
theorem toReal_logSinKernel_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (logSinKernel t).toReal = Real.log (Real.sin (Real.pi * t)) := by
  rw [logSinKernel_of_mem_Ioo ht, EReal.toReal_coe]

/-- Real value of `logSinKernel` on `(-1, 0)`. -/
theorem toReal_logSinKernel_of_mem_Ioo_neg {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 0) :
    (logSinKernel t).toReal = Real.log (-Real.sin (Real.pi * t)) := by
  rw [logSinKernel_of_mem_Ioo_neg ht, EReal.toReal_coe]

private theorem hasDerivAt_sin_pi_mul (t : ℝ) :
    HasDerivAt (fun u ↦ Real.sin (Real.pi * u)) (Real.cos (Real.pi * t) * Real.pi) t := by
  have hm : HasDerivAt (fun u ↦ Real.pi * u) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  simpa [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi * t)).comp t hm

private theorem hasDerivAt_cos_pi_mul (t : ℝ) :
    HasDerivAt (fun u ↦ Real.cos (Real.pi * u)) (-Real.sin (Real.pi * t) * Real.pi) t := by
  have hm : HasDerivAt (fun u ↦ Real.pi * u) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  simpa [Function.comp_def] using (Real.hasDerivAt_cos (Real.pi * t)).comp t hm

private theorem strictConcaveOn_logSin_Ioo :
    StrictConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ Real.log (Real.sin (Real.pi * t))) := by
  have hconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ -Real.log (Real.sin (Real.pi * t))) := by
    refine strictConvexOn_of_deriv2_pos (convex_Ioo 0 1) ?_ ?_
    · refine ContinuousOn.neg ?_
      intro t ht
      have hpos : 0 < Real.sin (Real.pi * t) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
          (by nlinarith [Real.pi_pos, ht.2])
      exact (Continuous.continuousAt (by fun_prop)).continuousWithinAt.log hpos.ne'
    · intro t ht
      rw [interior_Ioo] at ht
      have hpos : 0 < Real.sin (Real.pi * t) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
          (by nlinarith [Real.pi_pos, ht.2])
      have hderiv_eq : EqOn (deriv (fun s ↦ -Real.log (Real.sin (Real.pi * s))))
          (fun s ↦ -Real.pi * (Real.cos (Real.pi * s) / Real.sin (Real.pi * s)))
          (Ioo 0 1) := by
        intro s hs
        have hs_pos : 0 < Real.sin (Real.pi * s) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1)
            (by nlinarith [Real.pi_pos, hs.2])
        have h2 : HasDerivAt (fun u ↦ -Real.log (Real.sin (Real.pi * u)))
            (-(Real.cos (Real.pi * s) * Real.pi / Real.sin (Real.pi * s))) s :=
          ((hasDerivAt_sin_pi_mul s).log hs_pos.ne').neg
        rw [h2.deriv]
        ring
      have hcos_sin : HasDerivAt (fun s ↦ Real.cos (Real.pi * s) / Real.sin (Real.pi * s))
          (((-Real.sin (Real.pi * t) * Real.pi) * Real.sin (Real.pi * t) -
            Real.cos (Real.pi * t) * (Real.cos (Real.pi * t) * Real.pi)) /
            (Real.sin (Real.pi * t)) ^ 2) t :=
        (hasDerivAt_cos_pi_mul t).div (hasDerivAt_sin_pi_mul t) hpos.ne'
      have h2eq : deriv^[2] (fun s ↦ -Real.log (Real.sin (Real.pi * s))) t =
          deriv (fun s ↦ -Real.pi * (Real.cos (Real.pi * s) / Real.sin (Real.pi * s))) t := by
        simpa [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] using
          Filter.EventuallyEq.deriv_eq
            (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hderiv_eq)
      rw [h2eq, (hcos_sin.const_mul (-Real.pi)).deriv]
      have hsq : Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (Real.pi * t)
      have hsimp : -Real.pi *
          ((-Real.sin (Real.pi * t) * Real.pi * Real.sin (Real.pi * t) -
            Real.cos (Real.pi * t) * (Real.cos (Real.pi * t) * Real.pi)) /
            Real.sin (Real.pi * t) ^ 2) =
          Real.pi ^ 2 / Real.sin (Real.pi * t) ^ 2 := by
        have hpos2 : Real.sin (Real.pi * t) ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
        field_simp
        nlinarith [hsq]
      rw [hsimp]
      positivity
  refine ⟨hconv.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := hconv.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul, mul_neg] at h ⊢
  linarith

/-- `logSinKernel` is a kernel function. -/
theorem isKernelFun_logSinKernel : IsKernelFun logSinKernel where
  ne_top t _ := logSinKernel_ne_top t
  ne_bot_neg t ht := by rw [logSinKernel_of_mem_Ioo_neg ht]; exact EReal.coe_ne_bot _
  ne_bot_pos t ht := by rw [logSinKernel_of_mem_Ioo ht]; exact EReal.coe_ne_bot _
  concave_neg := by
    refine ⟨convex_Ioo (-1) 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : -x ∈ Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr hx.2, neg_lt.mp (by simpa using hx.1)⟩
    have hy' : -y ∈ Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr hy.2, neg_lt.mp (by simpa using hy.1)⟩
    have hxy' : -(a • x + b • y) ∈ Ioo (0 : ℝ) 1 := by
      have hcomb : a • x + b • y ∈ Ioo (-1 : ℝ) 0 := (convex_Ioo (-1) 0) hx hy ha hb hab
      exact ⟨neg_pos.mpr hcomb.2, neg_lt.mp (by simpa using hcomb.1)⟩
    have h := strictConcaveOn_logSin_Ioo.concaveOn.2 hx' hy' ha hb hab
    have hl : (logSinKernel x).toReal = Real.log (Real.sin (Real.pi * (-x))) := by
      rw [← logSinKernel_neg x, toReal_logSinKernel_of_mem_Ioo hx']
    have hr : (logSinKernel y).toReal = Real.log (Real.sin (Real.pi * (-y))) := by
      rw [← logSinKernel_neg y, toReal_logSinKernel_of_mem_Ioo hy']
    have hm : (logSinKernel (a • x + b • y)).toReal =
        Real.log (Real.sin (Real.pi * (-(a • x + b • y)))) := by
      rw [← logSinKernel_neg, toReal_logSinKernel_of_mem_Ioo hxy']
    dsimp only at h ⊢
    rw [hl, hr, hm]
    simpa [smul_eq_mul, neg_add, mul_neg, add_comm] using h
  concave_pos := by
    refine strictConcaveOn_logSin_Ioo.concaveOn.congr ?_
    intro t ht
    exact (toReal_logSinKernel_of_mem_Ioo ht).symm
  continuousAt_zero := by
    rw [ContinuousAt, logSinKernel_zero]
    refine EReal.tendsto_nhds_bot_iff_real.mpr fun r ↦ ?_
    have hsin0 : Tendsto (fun t : ℝ ↦ |Real.sin (Real.pi * t)|) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ |Real.sin (Real.pi * t)|) := by fun_prop
      simpa using hcont.tendsto 0
    have hexp : 0 < Real.exp r := Real.exp_pos r
    filter_upwards [hsin0 (Iio_mem_nhds hexp)] with t ht
    rw [logSinKernel_def]
    split_ifs with h0
    · exact EReal.bot_lt_coe r
    · exact EReal.coe_lt_coe_iff.mpr ((Real.log_lt_iff_lt_exp (abs_pos.mpr h0)).mpr ht)
  continuousWithinAt_neg_one := by
    rw [ContinuousWithinAt, logSinKernel_neg_one]
    refine EReal.tendsto_nhds_bot_iff_real.mpr fun r ↦ ?_
    have hsin1 : Tendsto (fun t : ℝ ↦ |Real.sin (Real.pi * t)|) (𝓝[≥] (-1 : ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ |Real.sin (Real.pi * t)|) (-1) := by fun_prop
      simpa [Real.sin_neg, Real.sin_pi] using hcont.continuousWithinAt.tendsto
    filter_upwards [hsin1 (Iio_mem_nhds (Real.exp_pos r))] with t ht
    rw [logSinKernel_def]
    split_ifs with h0
    · exact EReal.bot_lt_coe r
    · exact EReal.coe_lt_coe_iff.mpr ((Real.log_lt_iff_lt_exp (abs_pos.mpr h0)).mpr ht)
  continuousWithinAt_one := by
    rw [ContinuousWithinAt, logSinKernel_one]
    refine EReal.tendsto_nhds_bot_iff_real.mpr fun r ↦ ?_
    have hsin1 : Tendsto (fun t : ℝ ↦ |Real.sin (Real.pi * t)|) (𝓝[≤] (1 : ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ |Real.sin (Real.pi * t)|) 1 := by fun_prop
      simpa [Real.sin_pi] using hcont.continuousWithinAt.tendsto
    filter_upwards [hsin1 (Iio_mem_nhds (Real.exp_pos r))] with t ht
    rw [logSinKernel_def]
    split_ifs with h0
    · exact EReal.bot_lt_coe r
    · exact EReal.coe_lt_coe_iff.mpr ((Real.log_lt_iff_lt_exp (abs_pos.mpr h0)).mpr ht)

/-- `logSinKernel` is singular. -/
theorem isSingularKernel_logSinKernel : IsSingularKernel logSinKernel :=
  logSinKernel_zero

/-- `logSinKernel` is strictly concave on $(-1, 0)$ and $(0, 1)$. -/
theorem isStrictConcaveKernel_logSinKernel : IsStrictConcaveKernel logSinKernel := by
  refine ⟨⟨convex_Ioo (-1) 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩, ?_⟩
  · have hx' : -x ∈ Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr hx.2, neg_lt.mp (by simpa using hx.1)⟩
    have hy' : -y ∈ Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr hy.2, neg_lt.mp (by simpa using hy.1)⟩
    have hxy' : -(a • x + b • y) ∈ Ioo (0 : ℝ) 1 := by
      have hcomb : a • x + b • y ∈ Ioo (-1 : ℝ) 0 :=
        (convex_Ioo (-1) 0) hx hy ha.le hb.le hab
      exact ⟨neg_pos.mpr hcomb.2, neg_lt.mp (by simpa using hcomb.1)⟩
    have h := strictConcaveOn_logSin_Ioo.2 hx' hy' (neg_inj.not.mpr hxy) ha hb hab
    have hl : (logSinKernel x).toReal = Real.log (Real.sin (Real.pi * (-x))) := by
      rw [← logSinKernel_neg x, toReal_logSinKernel_of_mem_Ioo hx']
    have hr : (logSinKernel y).toReal = Real.log (Real.sin (Real.pi * (-y))) := by
      rw [← logSinKernel_neg y, toReal_logSinKernel_of_mem_Ioo hy']
    have hm : (logSinKernel (a • x + b • y)).toReal =
        Real.log (Real.sin (Real.pi * (-(a • x + b • y)))) := by
      rw [← logSinKernel_neg, toReal_logSinKernel_of_mem_Ioo hxy']
    dsimp only at h ⊢
    rw [hl, hr, hm]
    simpa [smul_eq_mul, neg_add, mul_neg, add_comm] using h
  · refine ⟨convex_Ioo 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hcomb : a • x + b • y ∈ Ioo (0 : ℝ) 1 :=
      (convex_Ioo 0 1) hx hy ha.le hb.le hab
    dsimp only
    rw [toReal_logSinKernel_of_mem_Ioo hx, toReal_logSinKernel_of_mem_Ioo hy,
      toReal_logSinKernel_of_mem_Ioo hcomb]
    exact strictConcaveOn_logSin_Ioo.2 hx hy hxy ha hb hab

/-- `logSinKernel` is a $1$-periodic kernel function. -/
theorem isPeriodicKernel_logSinKernel : IsPeriodicKernel logSinKernel :=
  ⟨isKernelFun_logSinKernel, periodic_logSinKernel⟩

/-- `logSinKernel` satisfies $(PM_0)$. -/
theorem hasPeriodizedMonotonicity_logSinKernel : HasPeriodizedMonotonicity logSinKernel 0 :=
  isPeriodicKernel_logSinKernel.hasPeriodizedMonotonicity_zero

/-! ### External field functions -/

/-- An external $n$-field function on $[0, 1]$ is bounded above on $[0, 1]$ and attains finite
values at more than $n$ points of $[0, 1)$ or more than $n$ points of $(0, 1]$. -/
def IsFieldFunOnIcc (n : ℕ) (J : ℝ → EReal) : Prop :=
  (∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, J t ≤ (B : EReal)) ∧
    ((∃ s : Finset ℝ, (∀ t ∈ s, t ∈ Ico (0 : ℝ) 1 ∧ J t ≠ ⊥) ∧ n < s.card) ∨
      (∃ s : Finset ℝ, (∀ t ∈ s, t ∈ Ioc (0 : ℝ) 1 ∧ J t ≠ ⊥) ∧ n < s.card))

/-- Unfolding lemma for `IsFieldFunOnIcc`. -/
theorem isFieldFunOnIcc_def (n : ℕ) (J : ℝ → EReal) :
    IsFieldFunOnIcc n J ↔
      (∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, J t ≤ (B : EReal)) ∧
        ((∃ s : Finset ℝ, (∀ t ∈ s, t ∈ Ico (0 : ℝ) 1 ∧ J t ≠ ⊥) ∧ n < s.card) ∨
          (∃ s : Finset ℝ, (∀ t ∈ s, t ∈ Ioc (0 : ℝ) 1 ∧ J t ≠ ⊥) ∧ n < s.card)) := Iff.rfl

/-- An external $1$-periodic $n$-field function on $\mathbb{R}$ is $1$-periodic, bounded above by
a real constant, and attains finite values at more than $n$ points of $[0, 1)$. -/
def IsPeriodicFieldFun (n : ℕ) (J : ℝ → EReal) : Prop :=
  Function.Periodic J 1 ∧
    (∃ B : ℝ, ∀ t : ℝ, J t ≤ (B : EReal)) ∧
    ∃ s : Finset ℝ, (∀ t ∈ s, t ∈ Ico (0 : ℝ) 1 ∧ J t ≠ ⊥) ∧ n < s.card

/-- Unfolding lemma for `IsPeriodicFieldFun`. -/
theorem isPeriodicFieldFun_def (n : ℕ) (J : ℝ → EReal) :
    IsPeriodicFieldFun n J ↔
      Function.Periodic J 1 ∧
        (∃ B : ℝ, ∀ t : ℝ, J t ≤ (B : EReal)) ∧
        ∃ s : Finset ℝ, (∀ t ∈ s, t ∈ Ico (0 : ℝ) 1 ∧ J t ≠ ⊥) ∧ n < s.card := Iff.rfl

/-- Every $1$-periodic $n$-field function restricts to an $n$-field function on $[0, 1]$. -/
theorem IsPeriodicFieldFun.isFieldFunOnIcc {n : ℕ} {J : ℝ → EReal}
    (hJ : IsPeriodicFieldFun n J) : IsFieldFunOnIcc n J :=
  ⟨⟨hJ.2.1.choose, fun t _ ↦ hJ.2.1.choose_spec t⟩, Or.inl hJ.2.2⟩

/-- Every $1$-periodic $n$-field function never attains `⊤`. -/
theorem IsPeriodicFieldFun.ne_top {n : ℕ} {J : ℝ → EReal} (hJ : IsPeriodicFieldFun n J)
    (t : ℝ) : J t ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (hJ.2.1.choose_spec t)

/-- Every $n$-field function on $[0, 1]$ never attains `⊤` on $[0, 1]$. -/
theorem IsFieldFunOnIcc.ne_top {n : ℕ} {J : ℝ → EReal} (hJ : IsFieldFunOnIcc n J)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : J t ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (hJ.1.choose_spec t ht)

/-! ### Simplices, torus cuts, and arcs -/

/-- The extended node list $0 = x_0, x_1, \dots, x_n, x_{n+1} = 1$ for $x \in \mathbb{R}^n$. -/
def extendedNode {n : ℕ} (x : Fin n → ℝ) (i : Fin (n + 2)) : ℝ :=
  if h0 : i.val = 0 then 0
  else if hn : i.val ≤ n then x ⟨i.val - 1, by omega⟩
  else 1

/-- Value of `extendedNode` at index `0`. -/
@[simp, grind =]
theorem extendedNode_zero {n : ℕ} (x : Fin n → ℝ) : extendedNode x 0 = 0 := by
  simp [extendedNode]

/-- Value of `extendedNode` at the top endpoint $n + 1$. -/
@[simp, grind =]
theorem extendedNode_last {n : ℕ} (x : Fin n → ℝ) :
    extendedNode x (Fin.last (n + 1)) = 1 := by
  simp [extendedNode]

/-- Value of `extendedNode` at interior indices `j.castSucc.succ`. -/
@[simp, grind =]
theorem extendedNode_castSucc_succ {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    extendedNode x j.castSucc.succ = x j := by
  simp [extendedNode, show j.val + 1 ≤ n by omega]

/-- Unfolding lemma for `extendedNode`. -/
theorem extendedNode_def {n : ℕ} (x : Fin n → ℝ) (i : Fin (n + 2)) :
    extendedNode x i =
      if h0 : i.val = 0 then 0
      else if hn : i.val ≤ n then x ⟨i.val - 1, by omega⟩
      else 1 := rfl

/-- Value of `extendedNode x k.castSucc` for `k.val ≠ 0`. -/
theorem extendedNode_castSucc_of_ne_zero {n : ℕ} (x : Fin n → ℝ) {k : Fin (n + 1)}
    (hk : k.val ≠ 0) :
    extendedNode x k.castSucc = x ⟨k.val - 1, by have := k.isLt; omega⟩ := by
  have hk_le : k.val ≤ n := by have := k.isLt; omega
  simp [extendedNode, hk, hk_le]

/-- Value of `extendedNode x k.succ` for `k.val < n`. -/
theorem extendedNode_succ_of_lt {n : ℕ} (x : Fin n → ℝ) {k : Fin (n + 1)}
    (hk : k.val < n) :
    extendedNode x k.succ = x ⟨k.val, hk⟩ := by
  have hk_le : k.val + 1 ≤ n := hk
  simp [extendedNode, hk_le]

/-- `extendedNode x i` depends continuously on `x`. -/
theorem continuous_extendedNode {n : ℕ} (i : Fin (n + 2)) :
    Continuous (fun x : Fin n → ℝ ↦ extendedNode x i) := by
  simp only [extendedNode]
  split_ifs
  · exact continuous_const
  · exact continuous_apply _
  · exact continuous_const

/-- The open interval simplex $S_{[0,1]} = \{x \in (0, 1)^n : 0 < x_1 < \dots < x_n < 1\}$. -/
def intervalSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | StrictMono (extendedNode x)}

/-- The closed interval simplex
$\overline{S}_{[0,1]} = \{x \in [0, 1]^n : 0 \le x_1 \le \dots \le x_n \le 1\}$. -/
def closedIntervalSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | Monotone (extendedNode x)}

/-- Characterization of `intervalSimplex`. -/
@[simp, grind =]
theorem mem_intervalSimplex_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ intervalSimplex n ↔ StrictMono (extendedNode x) := Iff.rfl

/-- Characterization of `closedIntervalSimplex`. -/
@[simp, grind =]
theorem mem_closedIntervalSimplex_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ closedIntervalSimplex n ↔ Monotone (extendedNode x) := Iff.rfl

/-- Coordinates of points in `closedIntervalSimplex n` lie in $[0, 1]$. -/
theorem mem_Icc_of_mem_closedIntervalSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ closedIntervalSimplex n) (j : Fin n) : x j ∈ Icc (0 : ℝ) 1 := by
  have h1 : extendedNode x 0 ≤ extendedNode x j.castSucc.succ := hx (Fin.zero_le _)
  have h2 : extendedNode x j.castSucc.succ ≤ extendedNode x (Fin.last (n + 1)) :=
    hx (Fin.le_last _)
  rw [extendedNode_zero, extendedNode_castSucc_succ] at h1
  rw [extendedNode_castSucc_succ, extendedNode_last] at h2
  exact ⟨h1, h2⟩

/-- Coordinates of points in `intervalSimplex n` lie in $(0, 1)$. -/
theorem mem_Ioo_of_mem_intervalSimplex {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ intervalSimplex n) (j : Fin n) : x j ∈ Ioo (0 : ℝ) 1 := by
  have h1 : extendedNode x 0 < extendedNode x j.castSucc.succ :=
    hx (Fin.lt_def.mpr (by simp))
  have h2 : extendedNode x j.castSucc.succ < extendedNode x (Fin.last (n + 1)) :=
    hx (Fin.lt_def.mpr (by simp))
  rw [extendedNode_zero, extendedNode_castSucc_succ] at h1
  rw [extendedNode_castSucc_succ, extendedNode_last] at h2
  exact ⟨h1, h2⟩

/-- The $k$-th subinterval $I_k(x) = [x_k, x_{k+1}]$ ($0 \le k \le n$) on $[0, 1]$. -/
def intervalPiece {n : ℕ} (x : Fin n → ℝ) (k : Fin (n + 1)) : Set ℝ :=
  Icc (extendedNode x k.castSucc) (extendedNode x k.succ)

/-- Definitional formula for `intervalPiece`. -/
theorem intervalPiece_def {n : ℕ} (x : Fin n → ℝ) (k : Fin (n + 1)) :
    intervalPiece x k = Icc (extendedNode x k.castSucc) (extendedNode x k.succ) := rfl

/-- On `closedIntervalSimplex n`, the intervals $I_k(x)$ cover $[0, 1]$. -/
theorem iUnion_intervalPiece_eq_Icc {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ closedIntervalSimplex n) :
    (⋃ k : Fin (n + 1), intervalPiece x k) = Icc (0 : ℝ) 1 := by
  ext t
  simp only [mem_iUnion, intervalPiece_def, mem_Icc]
  constructor
  · rintro ⟨k, hkt1, hkt2⟩
    have h0 : extendedNode x 0 ≤ extendedNode x k.castSucc := hx (Fin.zero_le _)
    have h1 : extendedNode x k.succ ≤ extendedNode x (Fin.last (n + 1)) := hx (Fin.le_last _)
    rw [extendedNode_zero] at h0
    rw [extendedNode_last] at h1
    exact ⟨h0.trans hkt1, hkt2.trans h1⟩
  · rintro ⟨ht0, ht1⟩
    by_cases h : ∀ k : Fin (n + 1), t < extendedNode x k.succ
    · refine ⟨0, ?_, (h 0).le⟩
      have h0 : extendedNode x (0 : Fin (n + 1)).castSucc = 0 := by simp
      rw [h0]
      exact ht0
    · push Not at h
      let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun k ↦ extendedNode x k.succ ≤ t)
      have hSne : S.Nonempty := by
        obtain ⟨k, hk⟩ := h
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      let k₀ := S.max' hSne
      have hk₀ : extendedNode x k₀.succ ≤ t := (Finset.mem_filter.mp (S.max'_mem hSne)).2
      by_cases hk₀_last : k₀ = Fin.last n
      · refine ⟨Fin.last n, ?_, ?_⟩
        · have hle : extendedNode x (Fin.last n).castSucc ≤ extendedNode x (Fin.last n).succ :=
            hx (Fin.castSucc_le_succ _)
          have hlast : extendedNode x (Fin.last n).succ = 1 := by simp
          have hk₀' : extendedNode x (Fin.last n).succ ≤ t := hk₀_last ▸ hk₀
          linarith
        · have hlast : extendedNode x (Fin.last n).succ = 1 := by simp
          rw [hlast]
          exact ht1
      · have hk₀_lt : k₀.val < n := by
          have := k₀.isLt
          have hne : k₀.val ≠ n := fun heq ↦ hk₀_last (Fin.ext heq)
          omega
        let k₁ : Fin (n + 1) := ⟨k₀.val + 1, by omega⟩
        have hk₁_not : ¬ (extendedNode x k₁.succ ≤ t) := by
          intro hle
          have hmem : k₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
          have hle_max : k₁ ≤ k₀ := S.le_max' k₁ hmem
          have : k₁.val ≤ k₀.val := Fin.le_def.mp hle_max
          change k₀.val + 1 ≤ k₀.val at this
          omega
        refine ⟨k₁, ?_, (lt_of_not_ge hk₁_not).le⟩
        have hcast : k₁.castSucc = k₀.succ := Fin.ext rfl
        rw [hcast]
        exact hk₀

/-- The closed lifted cyclic simplex
$\overline{\Sigma}_n = \{x \in \mathbb{R}^n : x_0 \le \dots \le x_{n-1} \le x_0 + 1\}$. -/
def liftedCyclicSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | Monotone x ∧ ∀ hn : 0 < n, x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ x ⟨0, hn⟩ + 1}

/-- The open lifted cyclic simplex
$\Sigma_n = \{x \in \mathbb{R}^n : x_0 < \dots < x_{n-1} < x_0 + 1\}$. -/
def openLiftedCyclicSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ ∀ hn : 0 < n, x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < x ⟨0, hn⟩ + 1}

/-- Right endpoint of the $k$-th lifted arc for $x \in \mathbb{R}^n$. -/
def liftedArcEnd {n : ℕ} [NeZero n] (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  if h : k.val + 1 < n then x ⟨k.val + 1, h⟩ else x 0 + 1

/-- The $k$-th lifted arc $I_k(x) \subseteq \mathbb{R}$ for $x \in \mathbb{R}^n$. -/
def liftedArc {n : ℕ} [NeZero n] (x : Fin n → ℝ) (k : Fin n) : Set ℝ :=
  Icc (x k) (liftedArcEnd x k)

/-- Definitional formula for `liftedArc`. -/
theorem liftedArc_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) (k : Fin n) :
    liftedArc x k = Icc (x k) (liftedArcEnd x k) := rfl

/-- The torus covering cut $\pi_c(r) = [r]_{\mathbb{T}} + c$. -/
def torusCut (c : UnitAddCircle) (r : ℝ) : UnitAddCircle := (r : UnitAddCircle) + c

/-- Canonical lift of $t \in \mathbb{T}$ into $[0, 1)$. -/
def torusLift0 (t : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 t : ℝ)

/-- Inverse of the torus cut $\pi_c$, mapping $\mathbb{T} \to [0, 1)$. -/
def torusCutInv (c t : UnitAddCircle) : ℝ :=
  torusLift0 (t - c)

/-- Definitional formula for `torusLift0`. -/
theorem torusLift0_def (t : UnitAddCircle) :
    torusLift0 t = (AddCircle.equivIco (1 : ℝ) 0 t : ℝ) := rfl

/-- `torusLift0 t` lies in `[0, 1)`. -/
theorem torusLift0_mem_Ico (t : UnitAddCircle) : torusLift0 t ∈ Ico (0 : ℝ) 1 := by
  simpa [torusLift0] using (AddCircle.equivIco (1 : ℝ) 0 t).coe_prop

/-- Coercing `torusLift0 t` back to `UnitAddCircle` recovers `t`. -/
@[simp]
theorem coe_torusLift0 (t : UnitAddCircle) : ((torusLift0 t : ℝ) : UnitAddCircle) = t := by
  simp [torusLift0]

/-- `torusLift0` is a left inverse on `[0, 1)`. -/
@[simp]
theorem torusLift0_coe_of_mem {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    torusLift0 (r : UnitAddCircle) = r := by
  simp only [torusLift0]
  have hr' : r ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hr
  simpa using AddCircle.equivIco_coe_of_mem hr'

/-- Definitional formula for `torusCut`. -/
theorem torusCut_apply (c : UnitAddCircle) (r : ℝ) :
    torusCut c r = (r : UnitAddCircle) + c := rfl

/-- Definitional formula for `torusCutInv`. -/
theorem torusCutInv_def (c t : UnitAddCircle) :
    torusCutInv c t = torusLift0 (t - c) := rfl

/-- Left inverse property of `torusCutInv` for $r \in [0, 1)$. -/
@[simp]
theorem torusCutInv_torusCut {c : UnitAddCircle} {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    torusCutInv c (torusCut c r) = r := by
  simp only [torusCutInv, torusCut, add_sub_cancel_right, torusLift0]
  have hr' : r ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hr
  simpa using AddCircle.equivIco_coe_of_mem hr'

/-- Right inverse property of `torusCut` and `torusCutInv`. -/
@[simp]
theorem torusCut_torusCutInv (c t : UnitAddCircle) :
    torusCut c (torusCutInv c t) = t := by
  simp only [torusCut, torusCutInv, torusLift0, AddCircle.coe_equivIco, sub_add_cancel]

/-- Range of `torusCutInv` is $[0, 1)$. -/
theorem torusCutInv_mem_Ico (c t : UnitAddCircle) : torusCutInv c t ∈ Ico (0 : ℝ) 1 := by
  simpa [torusCutInv, torusLift0] using (AddCircle.equivIco (1 : ℝ) 0 (t - c)).coe_prop

/-- Closed counterclockwise arc $[a, b] \subseteq \mathbb{T}$ (returning $\{a\}$ when $a = b$). -/
def torusClosedArc (a b : UnitAddCircle) : Set UnitAddCircle :=
  torusCut a '' Icc 0 (torusCutInv a b)

/-- Closed torus cyclic simplex $\overline{L} \subseteq \mathbb{T}^n$. -/
def closedTorusSimplex (n : ℕ) : Set (Fin n → UnitAddCircle) :=
  {y | ∃ x ∈ liftedCyclicSimplex n, ∀ i, (x i : UnitAddCircle) = y i}

/-- Open torus cyclic simplex $L \subseteq \mathbb{T}^n$. -/
def openTorusSimplex (n : ℕ) : Set (Fin n → UnitAddCircle) :=
  {y | ∃ x ∈ openLiftedCyclicSimplex n, ∀ i, (x i : UnitAddCircle) = y i}

/-- The diagonal $\Delta = \{(a, \dots, a) : a \in \mathbb{T}\} \subseteq \mathbb{T}^n$. -/
def torusDiag (n : ℕ) : Set (Fin n → UnitAddCircle) :=
  {y | ∀ i j, y i = y j}

/-- The $k$-th torus arc $I_k^*(y) \subseteq \mathbb{T}$ for $y \in \mathbb{T}^n$ ($n \ge 1$). -/
def torusArc {n : ℕ} [NeZero n] (y : Fin n → UnitAddCircle) (k : Fin n) :
    Set UnitAddCircle := by
  classical
  exact if n = 1 then univ
    else if y ∈ torusDiag n then
      if k.val + 1 = n then univ else {y k}
    else torusClosedArc (y k) (y (k + 1))

/-! ### Sum of translates functions and maxima -/

/-- Pure sum of translates $f(x, t) = \sum_{j=1}^n K_j(t - x_j)$ on $\mathbb{R}$. -/
def pureSumTranslates {n : ℕ} (K : Fin n → ℝ → EReal) (x : Fin n → ℝ) (t : ℝ) : EReal :=
  ∑ j : Fin n, K j (t - x j)

/-- Sum of translates $F(x, t) = J(t) + f(x, t)$ on $\mathbb{R}$. -/
def sumTranslates {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal) (x : Fin n → ℝ) (t : ℝ) :
    EReal :=
  J t + pureSumTranslates K x t

/-- Definitional formula for `pureSumTranslates`. -/
@[simp, grind =]
theorem pureSumTranslates_apply {n : ℕ} (K : Fin n → ℝ → EReal) (x : Fin n → ℝ) (t : ℝ) :
    pureSumTranslates K x t = ∑ j : Fin n, K j (t - x j) := rfl

/-- Definitional formula for `sumTranslates`. -/
@[simp, grind =]
theorem sumTranslates_apply {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (x : Fin n → ℝ) (t : ℝ) :
    sumTranslates K J x t = J t + pureSumTranslates K x t := rfl

/-- Interval maximum $m_k(x) = \sup_{t \in I_k(x)} F(x, t)$ on $[0, 1]$. -/
def intervalMax {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (x : Fin n → ℝ) (k : Fin (n + 1)) : EReal :=
  ⨆ t ∈ intervalPiece x k, sumTranslates K J x t

/-- Global maximum $\overline{m}(x) = \sup_{t \in [0, 1]} F(x, t)$. -/
def intervalMaxSup {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (x : Fin n → ℝ) : EReal :=
  ⨆ t ∈ Icc (0 : ℝ) 1, sumTranslates K J x t

/-- Minimum of interval maxima $\underline{m}(x) = \min_{0 \le k \le n} m_k(x)$. -/
def intervalMaxInf {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (x : Fin n → ℝ) : EReal :=
  ⨅ k : Fin (n + 1), intervalMax K J x k

/-- Interval minimax value
$M(\overline{S}_{[0,1]}) = \inf_{x \in \overline{S}_{[0,1]}} \overline{m}(x)$. -/
def intervalMinimax {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal) : EReal :=
  ⨅ x ∈ closedIntervalSimplex n, intervalMaxSup K J x

/-- Interval maximin value
$m(\overline{S}_{[0,1]}) = \sup_{x \in \overline{S}_{[0,1]}} \underline{m}(x)$. -/
def intervalMaximin {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal) : EReal :=
  ⨆ x ∈ closedIntervalSimplex n, intervalMaxInf K J x

/-- On `closedIntervalSimplex n`, $\overline{m}(x) = \max_{0 \le k \le n} m_k(x)$. -/
theorem intervalMaxSup_eq_iSup_intervalMax {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    {x : Fin n → ℝ} (hx : x ∈ closedIntervalSimplex n) :
    intervalMaxSup K J x = ⨆ k : Fin (n + 1), intervalMax K J x k := by
  rw [intervalMaxSup, ← iUnion_intervalPiece_eq_Icc hx]
  simp only [intervalMax, iSup_iUnion]

/-- Descend a real-line function $g : \mathbb{R} \to \mathrm{EReal}$ to $\mathbb{T}$ via
`torusLift0`. When $g$ is $1$-periodic, this equals $g$ on representatives. -/
def torusFun (g : ℝ → EReal) (t : UnitAddCircle) : EReal :=
  g (torusLift0 t)

/-- Definitional formula for `torusFun`. -/
theorem torusFun_def (g : ℝ → EReal) (t : UnitAddCircle) :
    torusFun g t = g (torusLift0 t) := rfl

/-- Evaluation of `torusFun` on a real representative for a $1$-periodic function. -/
theorem torusFun_coe_of_periodic {g : ℝ → EReal} (hg : Function.Periodic g 1) (r : ℝ) :
    torusFun g (r : UnitAddCircle) = g r := by
  rw [torusFun, torusLift0]
  have hmem : ((AddCircle.equivIco (1 : ℝ) 0 (r : UnitAddCircle) : ℝ) : UnitAddCircle) =
      (r : UnitAddCircle) := AddCircle.coe_equivIco
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hmem)
  have h1 : (AddCircle.equivIco (1 : ℝ) 0 (r : UnitAddCircle) : ℝ) = r - k * 1 := by
    have : (k : ℤ) • (1 : ℝ) = (k : ℝ) * 1 := zsmul_eq_mul 1 k
    linarith
  rw [h1, sub_eq_add_neg, show -(k * 1 : ℝ) = ((-k : ℤ) : ℝ) * 1 by push_cast; ring]
  exact hg.int_mul (-k) r

/-- Pure sum of translates on $\mathbb{T}$. -/
def torusPureSumTranslates {n : ℕ} (K : Fin n → ℝ → EReal)
    (y : Fin n → UnitAddCircle) (t : UnitAddCircle) : EReal :=
  ∑ j : Fin n, torusFun (K j) (t - y j)

/-- Sum of translates on $\mathbb{T}$. -/
def torusSumTranslates {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (y : Fin n → UnitAddCircle) (t : UnitAddCircle) : EReal :=
  torusFun J t + torusPureSumTranslates K y t

/-- Definitional formula for `torusPureSumTranslates`. -/
@[simp, grind =]
theorem torusPureSumTranslates_apply {n : ℕ} (K : Fin n → ℝ → EReal)
    (y : Fin n → UnitAddCircle) (t : UnitAddCircle) :
    torusPureSumTranslates K y t = ∑ j : Fin n, torusFun (K j) (t - y j) := rfl

/-- Definitional formula for `torusSumTranslates`. -/
@[simp, grind =]
theorem torusSumTranslates_apply {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (y : Fin n → UnitAddCircle) (t : UnitAddCircle) :
    torusSumTranslates K J y t = torusFun J t + torusPureSumTranslates K y t := rfl

/-- On real representatives for $1$-periodic $K_j$ and $J$, `torusSumTranslates` equals
`sumTranslates`. -/
theorem torusSumTranslates_coe {n : ℕ} {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    (hK : ∀ j, Function.Periodic (K j) 1) (hJ : Function.Periodic J 1)
    (x : Fin n → ℝ) (r : ℝ) :
    torusSumTranslates K J (fun j ↦ (x j : UnitAddCircle)) (r : UnitAddCircle) =
      sumTranslates K J x r := by
  simp only [torusSumTranslates_apply, torusPureSumTranslates_apply, sumTranslates_apply,
    pureSumTranslates_apply, torusFun_coe_of_periodic hJ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← QuotientAddGroup.mk_sub]
  exact torusFun_coe_of_periodic (hK j) (r - x j)

/-- Lifted arc maximum $m_k^*(x) = \sup_{t \in I_k(x)} F(x, t)$ on $\mathbb{R}$. -/
def liftedArcMax {n : ℕ} [NeZero n] (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (x : Fin n → ℝ) (k : Fin n) : EReal :=
  ⨆ t ∈ liftedArc x k, sumTranslates K J x t

/-- Lifted global maximum $\overline{m}^*(x) = \max_{k} m_k^*(x)$. -/
def liftedMaxSup {n : ℕ} [NeZero n] (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (x : Fin n → ℝ) : EReal :=
  ⨆ k : Fin n, liftedArcMax K J x k

/-- Lifted minimum of arc maxima $\underline{m}^*(x) = \min_{k} m_k^*(x)$. -/
def liftedMaxInf {n : ℕ} [NeZero n] (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (x : Fin n → ℝ) : EReal :=
  ⨅ k : Fin n, liftedArcMax K J x k

/-- Torus arc maximum $m_k^*(y) = \sup_{t \in I_k^*(y)} F(y, t)$. -/
def torusArcMax {n : ℕ} [NeZero n] (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (y : Fin n → UnitAddCircle) (k : Fin n) : EReal :=
  ⨆ t ∈ torusArc y k, torusSumTranslates K J y t

/-- Torus global maximum $\overline{m}^*(y) = \sup_{t \in \mathbb{T}} F(y, t)$. -/
def torusMaxSup {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (y : Fin n → UnitAddCircle) : EReal :=
  ⨆ t : UnitAddCircle, torusSumTranslates K J y t

/-- Torus minimum of arc maxima $\underline{m}^*(y) = \min_{1 \le k \le n} m_k^*(y)$. -/
def torusMaxInf {n : ℕ} [NeZero n] (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (y : Fin n → UnitAddCircle) : EReal :=
  ⨅ k : Fin n, torusArcMax K J y k

/-- Torus minimax value $M^*(\overline{L}) = \inf_{y \in \overline{L}} \overline{m}^*(y)$. -/
def torusMinimax {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal) : EReal :=
  ⨅ y ∈ closedTorusSimplex n, torusMaxSup K J y

/-- Torus maximin value $m^*(\overline{L}) = \sup_{y \in \overline{L}} \underline{m}^*(y)$. -/
def torusMaximin {n : ℕ} [NeZero n] (K : Fin n → ℝ → EReal) (J : ℝ → EReal) :
    EReal :=
  ⨆ y ∈ closedTorusSimplex n, torusMaxInf K J y

/-- Equioscillation predicate on $\mathbb{T}$: all arc maxima $m_k^*(y)$ are equal. -/
def IsTorusEquioscillating {n : ℕ} [NeZero n] (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (y : Fin n → UnitAddCircle) : Prop :=
  ∀ j k : Fin n, torusArcMax K J y j = torusArcMax K J y k

/-- Characterization of `IsTorusEquioscillating`. -/
@[simp, grind =]
theorem isTorusEquioscillating_iff {n : ℕ} [NeZero n] {K : Fin n → ℝ → EReal} {J : ℝ → EReal}
    {y : Fin n → UnitAddCircle} :
    IsTorusEquioscillating K J y ↔ ∀ j k : Fin n, torusArcMax K J y j = torusArcMax K J y k :=
  Iff.rfl

/-! ### Additional API and lifted-to-torus arc correspondence -/

/-- Unfolding lemma for `intervalMax`. -/
theorem intervalMax_def {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (x : Fin n → ℝ) (k : Fin (n + 1)) :
    intervalMax K J x k = ⨆ t ∈ intervalPiece x k, sumTranslates K J x t := rfl

/-- Unfolding lemma for `intervalMaxSup`. -/
theorem intervalMaxSup_def {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (x : Fin n → ℝ) :
    intervalMaxSup K J x = ⨆ t ∈ Icc (0 : ℝ) 1, sumTranslates K J x t := rfl

/-- Unfolding lemma for `intervalMaxInf`. -/
theorem intervalMaxInf_def {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (x : Fin n → ℝ) :
    intervalMaxInf K J x = ⨅ k : Fin (n + 1), intervalMax K J x k := rfl

/-- Unfolding lemma for `liftedArcMax`. -/
theorem liftedArcMax_def {n : ℕ} [NeZero n] (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (x : Fin n → ℝ) (k : Fin n) :
    liftedArcMax K J x k = ⨆ t ∈ liftedArc x k, sumTranslates K J x t := rfl

/-- Unfolding lemma for `liftedMaxSup`. -/
theorem liftedMaxSup_def {n : ℕ} [NeZero n] (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (x : Fin n → ℝ) :
    liftedMaxSup K J x = ⨆ k : Fin n, liftedArcMax K J x k := rfl

/-- Unfolding lemma for `liftedMaxInf`. -/
theorem liftedMaxInf_def {n : ℕ} [NeZero n] (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (x : Fin n → ℝ) :
    liftedMaxInf K J x = ⨅ k : Fin n, liftedArcMax K J x k := rfl

/-- Unfolding lemma for `torusArcMax`. -/
theorem torusArcMax_def {n : ℕ} [NeZero n] (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (y : Fin n → UnitAddCircle) (k : Fin n) :
    torusArcMax K J y k = ⨆ t ∈ torusArc y k, torusSumTranslates K J y t := rfl

/-- Unfolding lemma for `torusMaxSup`. -/
theorem torusMaxSup_def {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (y : Fin n → UnitAddCircle) :
    torusMaxSup K J y = ⨆ t : UnitAddCircle, torusSumTranslates K J y t := rfl

/-- Unfolding lemma for `torusMaxInf`. -/
theorem torusMaxInf_def {n : ℕ} [NeZero n] (K : Fin n → ℝ → EReal) (J : ℝ → EReal)
    (y : Fin n → UnitAddCircle) :
    torusMaxInf K J y = ⨅ k : Fin n, torusArcMax K J y k := rfl

/-- Unfolding lemma for `torusMinimax`. -/
theorem torusMinimax_def {n : ℕ} (K : Fin n → ℝ → EReal) (J : ℝ → EReal) :
    torusMinimax K J = ⨅ y ∈ closedTorusSimplex n, torusMaxSup K J y := rfl

/-- Unfolding lemma for `torusMaximin`. -/
theorem torusMaximin_def {n : ℕ} [NeZero n] (K : Fin n → ℝ → EReal) (J : ℝ → EReal) :
    torusMaximin K J = ⨆ y ∈ closedTorusSimplex n, torusMaxInf K J y := rfl

/-- Unfolding lemma for `torusClosedArc`. -/
theorem torusClosedArc_def (a b : UnitAddCircle) :
    torusClosedArc a b = torusCut a '' Icc 0 (torusCutInv a b) := rfl

/-- Membership in `liftedCyclicSimplex n`. -/
@[simp, grind =]
theorem mem_liftedCyclicSimplex_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ liftedCyclicSimplex n ↔
      Monotone x ∧ ∀ hn : 0 < n, x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ x ⟨0, hn⟩ + 1 :=
  Iff.rfl

/-- Membership in `openLiftedCyclicSimplex n`. -/
@[simp, grind =]
theorem mem_openLiftedCyclicSimplex_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ openLiftedCyclicSimplex n ↔
      StrictMono x ∧ ∀ hn : 0 < n, x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < x ⟨0, hn⟩ + 1 :=
  Iff.rfl

/-- Membership in `closedTorusSimplex n`. -/
@[simp, grind =]
theorem mem_closedTorusSimplex_iff {n : ℕ} {y : Fin n → UnitAddCircle} :
    y ∈ closedTorusSimplex n ↔
      ∃ x ∈ liftedCyclicSimplex n, ∀ i, (x i : UnitAddCircle) = y i := Iff.rfl

/-- Membership in `openTorusSimplex n`. -/
@[simp, grind =]
theorem mem_openTorusSimplex_iff {n : ℕ} {y : Fin n → UnitAddCircle} :
    y ∈ openTorusSimplex n ↔
      ∃ x ∈ openLiftedCyclicSimplex n, ∀ i, (x i : UnitAddCircle) = y i := Iff.rfl

/-- Every $1$-periodic kernel never takes `⊤`. -/
theorem IsPeriodicKernel.ne_top {K : ℝ → EReal} (hK : IsPeriodicKernel K) (t : ℝ) : K t ≠ ⊤ := by
  have hmem : torusLift0 (t : UnitAddCircle) ∈ Icc (-1 : ℝ) 1 := by
    have hIco : torusLift0 (t : UnitAddCircle) ∈ Ico (0 : ℝ) 1 := by
      simpa [torusLift0] using (AddCircle.equivIco (1 : ℝ) 0 (t : UnitAddCircle)).coe_prop
    exact ⟨by linarith [hIco.1], hIco.2.le⟩
  have h1 : torusFun K (t : UnitAddCircle) ≠ ⊤ := hK.1.ne_top _ hmem
  rwa [torusFun_coe_of_periodic hK.2] at h1

/-- Outside $\mathbb{Z}$, a $1$-periodic kernel never takes `⊥`. -/
theorem IsPeriodicKernel.ne_bot_of_coe_ne_zero {K : ℝ → EReal} (hK : IsPeriodicKernel K)
    {t : ℝ} (ht : (t : UnitAddCircle) ≠ 0) : K t ≠ ⊥ := by
  have hIco : torusLift0 (t : UnitAddCircle) ∈ Ico (0 : ℝ) 1 := by
    simpa [torusLift0] using (AddCircle.equivIco (1 : ℝ) 0 (t : UnitAddCircle)).coe_prop
  have hne0 : torusLift0 (t : UnitAddCircle) ≠ 0 := by
    intro h0
    apply ht
    have hcoe : ((torusLift0 (t : UnitAddCircle) : ℝ) : UnitAddCircle) = (t : UnitAddCircle) :=
      AddCircle.coe_equivIco
    rw [← hcoe, h0, AddCircle.coe_zero]
  have hpos : torusLift0 (t : UnitAddCircle) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hIco.1 hne0.symm, hIco.2⟩
  have h1 : torusFun K (t : UnitAddCircle) ≠ ⊥ := hK.1.ne_bot_pos _ hpos
  rwa [torusFun_coe_of_periodic hK.2] at h1

/-- Endpoints of `liftedArc` are ordered for $x \in \overline{\Sigma}_n$. -/
theorem le_liftedArcEnd_of_mem {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : x ∈ liftedCyclicSimplex n) (k : Fin n) : x k ≤ liftedArcEnd x k := by
  rw [liftedArcEnd]
  split_ifs with h
  · exact hx.1 (Fin.le_def.mpr (by dsimp; omega))
  · have hlast : k = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
      Fin.ext (by have := k.isLt; change k.val = n - 1; omega)
    rw [hlast]
    exact hx.2 (NeZero.pos n)

/-- Length of each `liftedArc` for $x \in \overline{\Sigma}_n$ is at most $1$. -/
theorem liftedArcEnd_sub_le_one_of_mem {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : x ∈ liftedCyclicSimplex n) (k : Fin n) : liftedArcEnd x k - x k ≤ 1 := by
  rw [liftedArcEnd]
  split_ifs with h
  · have h0 : x 0 ≤ x k := hx.1 (Fin.zero_le k)
    have h1 : x ⟨k.val + 1, h⟩ ≤ x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
      hx.1 (Fin.le_def.mpr (by dsimp; omega))
    have h2 : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ≤ x 0 + 1 :=
      hx.2 (NeZero.pos n)
    linarith
  · have h0 : x 0 ≤ x k := hx.1 (Fin.zero_le k)
    linarith

/-- Endpoints of `liftedArc` are strictly ordered and have width $< 1$ for
$x \in \Sigma_n$. -/
theorem lt_liftedArcEnd_of_mem_open {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : x ∈ openLiftedCyclicSimplex n) (k : Fin n) : x k < liftedArcEnd x k := by
  rw [liftedArcEnd]
  split_ifs with h
  · exact hx.1 (Fin.lt_def.mpr (by simp))
  · have hlast : k = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
      Fin.ext (by have := k.isLt; change k.val = n - 1; omega)
    rw [hlast]
    exact hx.2 (NeZero.pos n)

/-- For $n = 1$, `torusArc y 0 = univ`. -/
@[simp]
theorem torusArc_of_one {y : Fin 1 → UnitAddCircle} (k : Fin 1) :
    torusArc y k = univ := by
  simp [torusArc]

/-- For $y \notin \Delta$ ($n \ge 2$), `torusArc y k = torusClosedArc (y k) (y (k + 1))`. -/
theorem torusArc_of_not_mem_diag {n : ℕ} [NeZero n] {y : Fin n → UnitAddCircle}
    (hn : n ≠ 1) (hy : y ∉ torusDiag n) (k : Fin n) :
    torusArc y k = torusClosedArc (y k) (y (k + 1)) := by
  classical
  simp [torusArc, hn, hy]

/-- On `liftedCyclicSimplex n`, if `(x k : UnitAddCircle)` and `(liftedArcEnd x k : UnitAddCircle)`
differ (or `liftedArcEnd x k - x k < 1`), then the image of `liftedArc x k` in $\mathbb{T}$ equals
`torusClosedArc (x k) (liftedArcEnd x k)`. -/
theorem image_liftedArc_eq_torusClosedArc {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : x ∈ liftedCyclicSimplex n) (k : Fin n) (hlt : liftedArcEnd x k - x k < 1) :
    ((↑) : ℝ → UnitAddCircle) '' liftedArc x k =
      torusClosedArc (x k : UnitAddCircle) (liftedArcEnd x k : UnitAddCircle) := by
  set a := x k
  set b := liftedArcEnd x k
  have hab : a ≤ b := le_liftedArcEnd_of_mem hx k
  have hba : b - a ∈ Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hab, hlt⟩
  have hcut : torusCutInv (a : UnitAddCircle) (b : UnitAddCircle) = b - a := by
    have h1 : (b : UnitAddCircle) = torusCut (a : UnitAddCircle) (b - a) := by
      simp only [torusCut_apply]
      rw [← QuotientAddGroup.mk_add, sub_add_cancel]
    rw [h1, torusCutInv_torusCut hba]
  rw [torusClosedArc_def, hcut, liftedArc_def]
  ext t
  simp only [mem_image, mem_Icc, torusCut_apply]
  constructor
  · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
    refine ⟨r - a, ⟨sub_nonneg.mpr hr1, sub_le_sub_right hr2 a⟩, ?_⟩
    rw [← QuotientAddGroup.mk_add, sub_add_cancel]
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    refine ⟨s + a, ⟨by linarith, by linarith⟩, ?_⟩
    rw [QuotientAddGroup.mk_add]

/-- On `liftedCyclicSimplex n`, the lifted arc `(k : Fin n)` projects to `(y (k + 1))`. -/
theorem coe_liftedArcEnd {n : ℕ} [NeZero n] (x : Fin n → ℝ) (k : Fin n) :
    (liftedArcEnd x k : UnitAddCircle) = ((x (k + 1) : ℝ) : UnitAddCircle) := by
  rw [liftedArcEnd]
  split_ifs with h
  · have hk1 : k + 1 = ⟨k.val + 1, h⟩ := by
      ext
      simp [Fin.val_add, Nat.mod_eq_of_lt h]
    rw [hk1]
  · have hk1 : k + 1 = 0 := by
      ext
      have hklt : k.val < n := k.isLt
      have hkn : k.val + 1 = n := by omega
      simp [Fin.val_add, hkn]
    rw [hk1, QuotientAddGroup.mk_add, show ((1 : ℝ) : UnitAddCircle) = 0 from
      AddCircle.coe_period (1 : ℝ), add_zero]

/-- For $x \in \overline{\Sigma}_n$ whose projection $y = \pi(x)$ is not on the diagonal $\Delta$
(or for $n = 1$), `liftedArcMax K J x k = torusArcMax K J y k`. -/
theorem liftedArcMax_eq_torusArcMax {n : ℕ} [NeZero n] {K : Fin n → ℝ → EReal}
    {J : ℝ → EReal} (hK : ∀ j, Function.Periodic (K j) 1) (hJ : Function.Periodic J 1)
    {x : Fin n → ℝ} (hx : x ∈ liftedCyclicSimplex n)
    (hdiag : n = 1 ∨ (fun j ↦ (x j : UnitAddCircle)) ∉ torusDiag n) (k : Fin n) :
    liftedArcMax K J x k = torusArcMax K J (fun j ↦ (x j : UnitAddCircle)) k := by
  set y : Fin n → UnitAddCircle := fun j ↦ (x j : UnitAddCircle)
  have himg : ((↑) : ℝ → UnitAddCircle) '' liftedArc x k = torusArc y k := by
    rcases hdiag with rfl | hnd
    · rw [torusArc_of_one]
      have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0
      have hlen : liftedArcEnd x 0 = x 0 + 1 := by simp [liftedArcEnd]
      rw [eq_univ_iff_forall]
      intro t
      have hr := (AddCircle.equivIco (1 : ℝ) (x 0) t).coe_prop
      refine ⟨(AddCircle.equivIco (1 : ℝ) (x 0) t : ℝ), ?_, AddCircle.coe_equivIco⟩
      rw [liftedArc_def, hlen]
      exact ⟨hr.1, hr.2.le⟩
    · have hn : n ≠ 1 := by
        intro h1
        subst h1
        exact hnd fun i j ↦ by simp [y, Subsingleton.elim i j]
      rw [torusArc_of_not_mem_diag hn hnd k]
      have hlt : liftedArcEnd x k - x k < 1 := by
        refine lt_of_le_of_ne (liftedArcEnd_sub_le_one_of_mem hx k) fun heq ↦ hnd ?_
        have hlast_le : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ≤ x 0 + 1 :=
          hx.2 (NeZero.pos n)
        have hconst : ∀ i : Fin n, (x i : UnitAddCircle) = (x 0 : UnitAddCircle) := by
          intro i
          rw [liftedArcEnd] at heq
          split_ifs at heq with hk
          · have h0k : x 0 ≤ x k := hx.1 (Fin.zero_le k)
            have hk1_last : x ⟨k.val + 1, hk⟩ ≤
                x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
              hx.1 (Fin.le_def.mpr (by dsimp; omega))
            have hxk : x k = x 0 := by linarith
            have hxk1 : x ⟨k.val + 1, hk⟩ = x 0 + 1 := by linarith
            rcases le_or_gt i.val k.val with hik | hik
            · have hi0 : x 0 ≤ x i := hx.1 (Fin.zero_le i)
              have hik' : x i ≤ x k := hx.1 (Fin.le_def.mpr hik)
              rw [show x i = x 0 by linarith]
            · have hk1i : x ⟨k.val + 1, hk⟩ ≤ x i := hx.1 (Fin.le_def.mpr (by dsimp; omega))
              have hilast : x i ≤ x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
                hx.1 (Fin.le_def.mpr (by have := i.isLt; dsimp; omega))
              rw [show x i = x 0 + 1 by linarith, QuotientAddGroup.mk_add,
                show ((1 : ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period (1 : ℝ), add_zero]
          · have hklast : k = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
              Fin.ext (by have := k.isLt; change k.val = n - 1; omega)
            rw [hklast] at heq
            have hi0 : x 0 ≤ x i := hx.1 (Fin.zero_le i)
            have hilast : x i ≤ x ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
              hx.1 (Fin.le_def.mpr (by have := i.isLt; dsimp; omega))
            rw [show x i = x 0 by linarith]
        intro i j
        dsimp [y]
        rw [hconst i, hconst j]
      rw [image_liftedArc_eq_torusClosedArc hx k hlt, coe_liftedArcEnd x k]
  rw [liftedArcMax_def, torusArcMax_def, ← himg, iSup_image]
  congr 1 with r
  congr 1 with _
  exact (torusSumTranslates_coe hK hJ x r).symm

end SumOfTranslates

