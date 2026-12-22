/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedHardy.WeightSequence
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Weighted Hardy Hilbert Spaces on the Unit Disc

This module constructs the canonical Hilbert space `Complex.WeightedHardySpace β` ($H^2(\beta)$)
associated with a positive disc weight `β : ℕ → ℝ` (`[IsDiscWeight β]`), realized simultaneously as
holomorphic functions on `Metric.ball (0 : ℂ) 1` (normalized to `0` outside the open unit disc) and
via Taylor coefficients `a : ℕ → ℂ` satisfying `∑' n, ‖a n‖ ^ 2 * β n < ∞`.

## Main declarations

* `Complex.WeightedHardySpace`: weighted Hardy Hilbert space $H^2(\beta)$ with `FunLike` coercion
  to `ℂ → ℂ`, function extensionality `ext`, coefficient extensionality `ext_coeff`, constructors
  `ofCoeff` and `ofHolomorphicOn`, power-series expansion `hasFPowerSeriesOnBall`, and
  holomorphicity `differentiableOn`.
* `Complex.WeightedHardySpace.weightedEll2Iso`, `Complex.WeightedHardySpace.monomial`,
  `Complex.WeightedHardySpace.hilbertBasis`: linear isometric equivalence with `lp (fun _ ↦ ℂ) 2`,
  analytic monomials, orthonormal basis, polynomial span density, and continuous weight-comparison
  operators `inclusionCLM`, `equivOfWeightBounds`, and `equivSupTailWeight`.
* `Complex.WeightedHardySpace.coeffCLM`, `Complex.WeightedHardySpace.evalCLM`,
  `Complex.WeightedHardySpace.reproducingKernel`, `Complex.WeightedHardySpace.iteratedDerivCLM`,
  `Complex.WeightedHardySpace.derivReproducingKernel`: bounded Taylor-coefficient, evaluation, and
  iterated-derivative functionals, reproducing kernels, boundary norm divergence, and weak
  convergence to `0` of normalized derivative kernels.
* `Complex.hasPolynomialDecay_iff_norm_reproducingKernel_le`,
  `Complex.IsSlowlyOscillating.exists_monotone_norm_reproducingKernel_div_le`: reproducing-kernel
  norm characterizations of polynomial decay and slow oscillation.
* `Complex.WeightedHardySpace.rotationIso`, `Complex.WeightedHardySpace.hardySpaceIso`: circle
  rotation unitary group on $H^2(\beta)$ and linear isometric identification of
  `WeightedHardySpace (fun _ ↦ 1)` with `TauCeti.HardySpace`.

## References

* Pascal Lefèvre, Daniel Li, Hervé Queffélec, Luis Rodríguez-Piazza, *Characterization of
  weighted Hardy spaces on which all composition operators are bounded*, arXiv:2312.03482 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Complex

/-! ### Section 1: Weighted Hardy Space, Power Series Holomorphy, and Constructors -/

/-- The weighted Hardy space $H^2(\beta)$ on `Metric.ball (0 : ℂ) 1`, consisting of holomorphic
functions `z ↦ ∑' n, coeff n * z ^ n` on the open unit disc (normalized to `0` outside
`Metric.ball (0 : ℂ) 1`) whose Taylor coefficients satisfy `∑' n, ‖coeff n‖ ^ 2 * β n < ∞`. -/
structure WeightedHardySpace (β : ℕ → ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- The Taylor coefficient sequence `(a_n)_{n ≥ 0}` on `Metric.ball (0 : ℂ) 1`. -/
  coeff : ℕ → ℂ
  /-- Square-summability of Taylor coefficients against the weight `β`. -/
  summable_norm_sq_mul : Summable (fun n : ℕ ↦ ‖coeff n‖ ^ 2 * β n)
  /-- Pointwise Taylor-series evaluation on `Metric.ball (0 : ℂ) 1` and `0` outside. -/
  toFun_eq' : ∀ z : ℂ,
    toFun z = (Metric.ball (0 : ℂ) 1).indicator (fun w ↦ ∑' n : ℕ, coeff n * w ^ n) z

namespace WeightedHardySpace

/-- Two elements of `WeightedHardySpace β` are equal if their Taylor coefficients agree. -/
theorem ext_coeff {β : ℕ → ℝ} {f g : WeightedHardySpace β}
    (h : ∀ n : ℕ, f.coeff n = g.coeff n) : f = g := by
  cases f with | mk tf cf hsf htf =>
  cases g with | mk tg cg hsg htg =>
  have hc : cf = cg := funext h; subst hc
  have ht : tf = tg := funext fun z ↦ (htf z).trans (htg z).symm; subst ht; rfl

private lemma coeff_injective (β : ℕ → ℝ) :
    Function.Injective (coeff (β := β)) := fun _ _ h ↦ ext_coeff (congrFun h)

private lemma one_le_radius_ofScalars {β : ℕ → ℝ} [IsDiscWeight β] {a : ℕ → ℂ}
    (ha : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n)) :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hz : ((r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
    exact_mod_cast hr
  refine FormalMultilinearSeries.le_radius_of_summable_norm _
    ((IsDiscWeight.summable_norm_mul_pow ha hz).congr fun n ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg,
    FormalMultilinearSeries.ofScalars_norm]

private lemma hasFPowerSeriesOnBall_toFun {β : ℕ → ℝ} [IsDiscWeight β]
    (f : WeightedHardySpace β) :
    HasFPowerSeriesOnBall f.toFun (FormalMultilinearSeries.ofScalars ℂ f.coeff) 0 1 := by
  have hrad := one_le_radius_ofScalars f.summable_norm_sq_mul
  refine (((FormalMultilinearSeries.ofScalars ℂ f.coeff).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr fun z hz ↦ ?_
  have hzb : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [← ENNReal.coe_one, Metric.eball_coe] using hz
  rw [f.toFun_eq' z, indicator_of_mem hzb, FormalMultilinearSeries.sum]
  exact tsum_congr fun n ↦ by simp; ring

private lemma coeff_eq_iteratedDeriv_toFun {β : ℕ → ℝ} [IsDiscWeight β]
    (f : WeightedHardySpace β) (n : ℕ) :
    f.coeff n = iteratedDeriv n f.toFun 0 / (n.factorial : ℂ) := by
  have hfact := (hasFPowerSeriesOnBall_toFun f).factorial_smul (1 : ℂ) n
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hfact
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_comm, hfact]

/-- `FunLike` coercion of `WeightedHardySpace β` to functions `ℂ → ℂ`, evaluating to the convergent
Taylor series on `Metric.ball (0 : ℂ) 1` and `0` outside. -/
instance instFunLike {β : ℕ → ℝ} [IsDiscWeight β] : FunLike (WeightedHardySpace β) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := ext_coeff fun n ↦ by
    rw [coeff_eq_iteratedDeriv_toFun f n, coeff_eq_iteratedDeriv_toFun g n,
      show f.toFun = g.toFun from h]

theorem coe_def {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) (z : ℂ) :
    f z = (Metric.ball (0 : ℂ) 1).indicator (fun w ↦ ∑' n : ℕ, f.coeff n * w ^ n) z :=
  f.toFun_eq' z

/-- Inside `Metric.ball (0 : ℂ) 1`, `f : WeightedHardySpace β` evaluates to its Taylor series. -/
theorem apply_of_mem {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : f z = ∑' n : ℕ, f.coeff n * z ^ n := by
  rw [f.coe_def z, indicator_of_mem hz]

/-- Outside `Metric.ball (0 : ℂ) 1`, every `f : WeightedHardySpace β` is normalized to `0`. -/
theorem eq_zero_of_notMem {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : f z = 0 := by
  rw [f.coe_def z, indicator_of_notMem hz]

/-- On `Metric.ball (0 : ℂ) 1`, the Taylor series of `f` converges absolutely to `f z`. -/
theorem hasSum_coeff_mul_pow {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : HasSum (fun n : ℕ ↦ f.coeff n * z ^ n) (f z) := by
  rw [f.apply_of_mem hz]; exact (IsDiscWeight.summable_mul_pow f.summable_norm_sq_mul hz).hasSum

/-- Two elements of `WeightedHardySpace β` are equal iff they agree on `Metric.ball (0 : ℂ) 1`. -/
@[ext] theorem ext {β : ℕ → ℝ} [IsDiscWeight β] {f g : WeightedHardySpace β}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z) : f = g :=
  DFunLike.ext f g fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · exact h z hz
    · rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

/-- Every `f : WeightedHardySpace β` is represented on `Metric.ball (0 : ℂ) 1` by the formal
multilinear series `FormalMultilinearSeries.ofScalars ℂ f.coeff`. -/
theorem hasFPowerSeriesOnBall {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ f.coeff) 0 1 :=
  hasFPowerSeriesOnBall_toFun f

/-- Every `f : WeightedHardySpace β` is analytic on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) :
    AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
  simpa using f.hasFPowerSeriesOnBall.analyticAt_of_mem
    (y := z) (by simpa [← ENNReal.coe_one, Metric.eball_coe] using hz)

/-- Every `f : WeightedHardySpace β` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) :
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := f.analyticOnNhd.differentiableOn

/-- Every `f : WeightedHardySpace β` is continuous on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) :
    ContinuousOn f (Metric.ball (0 : ℂ) 1) := f.differentiableOn.continuousOn

/-- Identification of the `n`-th coefficient `f.coeff n` with `iteratedDeriv n f 0 / n!`. -/
theorem coeff_eq_iteratedDeriv {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) (n : ℕ) :
    f.coeff n = iteratedDeriv n f 0 / (n.factorial : ℂ) := coeff_eq_iteratedDeriv_toFun f n

@[simp, grind =] theorem apply_zero {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) :
    f 0 = f.coeff 0 := by
  rw [f.apply_of_mem (mem_ball_self zero_lt_one),
    tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn], pow_zero, mul_one]

/-- Construct an element of `WeightedHardySpace β` from a Taylor coefficient sequence `a : ℕ → ℂ`
satisfying `Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n)`. -/
def ofCoeff {β : ℕ → ℝ} (a : ℕ → ℂ) (ha : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n)) :
    WeightedHardySpace β :=
  ⟨(Metric.ball (0 : ℂ) 1).indicator (fun w ↦ ∑' n : ℕ, a n * w ^ n), a, ha, fun _ ↦ rfl⟩

theorem ofCoeff_def {β : ℕ → ℝ} [IsDiscWeight β] (a : ℕ → ℂ)
    (ha : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n)) (z : ℂ) :
    ofCoeff a ha z = (Metric.ball (0 : ℂ) 1).indicator (fun w ↦ ∑' n : ℕ, a n * w ^ n) z := rfl

@[simp, grind =] theorem coeff_ofCoeff {β : ℕ → ℝ} (a : ℕ → ℂ)
    (ha : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n)) (n : ℕ) : (ofCoeff a ha).coeff n = a n := rfl

@[simp, grind =] theorem ofCoeff_apply_of_mem {β : ℕ → ℝ} [IsDiscWeight β] (a : ℕ → ℂ)
    (ha : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ofCoeff a ha z = ∑' n : ℕ, a n * z ^ n := by rw [ofCoeff_def, indicator_of_mem hz]

@[simp, grind =] theorem ofCoeff_apply_of_notMem {β : ℕ → ℝ} [IsDiscWeight β] (a : ℕ → ℂ)
    (ha : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n)) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    ofCoeff a ha z = 0 := by rw [ofCoeff_def, indicator_of_notMem hz]

/-- Construct an element of `WeightedHardySpace β` from a holomorphic function `g` on
`Metric.ball (0 : ℂ) 1` whose Taylor coefficients at `0` satisfy
`Summable (fun n ↦ ‖iteratedDeriv n g 0 / n!‖ ^ 2 * β n)`. -/
def ofHolomorphicOn {β : ℕ → ℝ} (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hsum : Summable (fun n : ℕ ↦ ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2 * β n)) :
    WeightedHardySpace β where
  toFun := (Metric.ball (0 : ℂ) 1).indicator g
  coeff n := iteratedDeriv n g 0 / (n.factorial : ℂ)
  summable_norm_sq_mul := hsum
  toFun_eq' z := by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [indicator_of_mem hz, indicator_of_mem hz,
        ← Complex.taylorSeries_eq_on_ball' (c := 0) (r := 1) hz hg]
      exact tsum_congr fun n ↦ by rw [sub_zero, div_eq_inv_mul]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]

theorem ofHolomorphicOn_def {β : ℕ → ℝ} [IsDiscWeight β] (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hsum : Summable (fun n : ℕ ↦ ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2 * β n)) (z : ℂ) :
    ofHolomorphicOn g hg hsum z = (Metric.ball (0 : ℂ) 1).indicator g z := rfl

@[simp, grind =] theorem coeff_ofHolomorphicOn {β : ℕ → ℝ} (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hsum : Summable (fun n : ℕ ↦ ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2 * β n)) (n : ℕ) :
    (ofHolomorphicOn g hg hsum).coeff n = iteratedDeriv n g 0 / (n.factorial : ℂ) := rfl

@[simp, grind =] theorem ofHolomorphicOn_apply_of_mem {β : ℕ → ℝ} [IsDiscWeight β] (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hsum : Summable (fun n : ℕ ↦ ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2 * β n))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ofHolomorphicOn g hg hsum z = g z := by rw [ofHolomorphicOn_def, indicator_of_mem hz]

@[simp, grind =] theorem ofHolomorphicOn_apply_of_notMem {β : ℕ → ℝ} [IsDiscWeight β] (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hsum : Summable (fun n : ℕ ↦ ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2 * β n))
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    ofHolomorphicOn g hg hsum z = 0 := by rw [ofHolomorphicOn_def, indicator_of_notMem hz]

/-! ### Section 2: Hilbert Space Structure, `lp 2` Isometry, Basis, and Weight Comparison -/

private lemma summable_add_coeff {β : ℕ → ℝ} [IsDiscWeight β]
    {a b : ℕ → ℂ} (ha : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * β n))
    (hb : Summable (fun n : ℕ ↦ ‖b n‖ ^ 2 * β n)) :
    Summable (fun n : ℕ ↦ ‖a n + b n‖ ^ 2 * β n) := by
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg n))
    (fun n ↦ ?_) ((ha.add hb).mul_left 2)
  have htri : ‖a n + b n‖ ^ 2 ≤ 2 * (‖a n‖ ^ 2 + ‖b n‖ ^ 2) := by
    nlinarith [norm_add_le (a n) (b n), sq_nonneg (‖a n‖ - ‖b n‖), norm_nonneg (a n + b n)]
  linarith [mul_le_mul_of_nonneg_right htri (IsDiscWeight.nonneg (β := β) n)]

/-- Zero element of `WeightedHardySpace β`. -/
instance instZero {β : ℕ → ℝ} : Zero (WeightedHardySpace β) where
  zero := ⟨0, 0, by simp, fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1 <;> simp [hz, indicator_of_mem, indicator_of_notMem]⟩

/-- Pointwise addition on `WeightedHardySpace β`. -/
instance instAdd {β : ℕ → ℝ} [IsDiscWeight β] : Add (WeightedHardySpace β) where
  add f g := ⟨f.toFun + g.toFun, f.coeff + g.coeff,
    by exact summable_add_coeff f.summable_norm_sq_mul g.summable_norm_sq_mul,
    fun z ↦ by
      simp only [Pi.add_apply, f.toFun_eq' z, g.toFun_eq' z]
      by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
      · rw [indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem hz,
          ← (IsDiscWeight.summable_mul_pow f.summable_norm_sq_mul hz).tsum_add
            (IsDiscWeight.summable_mul_pow g.summable_norm_sq_mul hz)]
        exact tsum_congr fun n ↦ (add_mul _ _ _).symm
      · simp [indicator_of_notMem hz]⟩

/-- Pointwise negation on `WeightedHardySpace β`. -/
instance instNeg {β : ℕ → ℝ} : Neg (WeightedHardySpace β) where
  neg f := ⟨-f.toFun, -f.coeff, by simpa using f.summable_norm_sq_mul, fun z ↦ by
    simp only [Pi.neg_apply, f.toFun_eq' z]
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · simp [indicator_of_mem hz, neg_mul, tsum_neg]
    · simp [indicator_of_notMem hz]⟩

/-- Pointwise subtraction on `WeightedHardySpace β`. -/
instance instSub {β : ℕ → ℝ} [IsDiscWeight β] : Sub (WeightedHardySpace β) where
  sub f g := ⟨f.toFun - g.toFun, f.coeff - g.coeff, by
      refine (summable_add_coeff f.summable_norm_sq_mul (-g).summable_norm_sq_mul).congr fun n ↦ ?_
      change ‖f.coeff n + -g.coeff n‖ ^ 2 * β n = ‖f.coeff n - g.coeff n‖ ^ 2 * β n
      rw [← sub_eq_add_neg],
    fun z ↦ by
      simp only [Pi.sub_apply, f.toFun_eq' z, g.toFun_eq' z]
      by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
      · rw [indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem hz,
          ← (IsDiscWeight.summable_mul_pow f.summable_norm_sq_mul hz).tsum_sub
            (IsDiscWeight.summable_mul_pow g.summable_norm_sq_mul hz)]
        exact tsum_congr fun n ↦ (sub_mul _ _ _).symm
      · simp [indicator_of_notMem hz]⟩

/-- Scalar multiplication by `ℂ` on `WeightedHardySpace β`. -/
instance instSMulComplex {β : ℕ → ℝ} : SMul ℂ (WeightedHardySpace β) where
  smul c f := ⟨c • f.toFun, c • f.coeff, by
      refine (f.summable_norm_sq_mul.mul_left (‖c‖ ^ 2)).congr fun n ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_assoc],
    fun z ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, f.toFun_eq' z]
      by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
      · rw [indicator_of_mem hz, indicator_of_mem hz, ← tsum_mul_left]
        exact tsum_congr fun n ↦ (mul_assoc c (f.coeff n) (z ^ n)).symm
      · simp [indicator_of_notMem hz]⟩

/-- Scalar multiplication by `ℝ` on `WeightedHardySpace β`. -/
instance instSMulReal {β : ℕ → ℝ} : SMul ℝ (WeightedHardySpace β) where smul r f := (r : ℂ) • f

/-- Scalar multiplication by `ℕ` on `WeightedHardySpace β`. -/
instance instSMulNat {β : ℕ → ℝ} : SMul ℕ (WeightedHardySpace β) where smul n f := (n : ℂ) • f

/-- Scalar multiplication by `ℤ` on `WeightedHardySpace β`. -/
instance instSMulInt {β : ℕ → ℝ} : SMul ℤ (WeightedHardySpace β) where smul k f := (k : ℂ) • f

@[simp, grind =] theorem zero_apply {β : ℕ → ℝ} [IsDiscWeight β] (z : ℂ) :
    (0 : WeightedHardySpace β) z = 0 := rfl

@[simp, grind =] theorem add_apply {β : ℕ → ℝ} [IsDiscWeight β] (f g : WeightedHardySpace β)
    (z : ℂ) : (f + g) z = f z + g z := rfl

@[simp, grind =] theorem neg_apply {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β)
    (z : ℂ) : (-f) z = -f z := rfl

@[simp, grind =] theorem sub_apply {β : ℕ → ℝ} [IsDiscWeight β] (f g : WeightedHardySpace β)
    (z : ℂ) : (f - g) z = f z - g z := rfl

@[simp, grind =] theorem smul_apply {β : ℕ → ℝ} [IsDiscWeight β] (c : ℂ)
    (f : WeightedHardySpace β) (z : ℂ) : (c • f) z = c * f z := rfl

@[simp, grind =] theorem real_smul_apply {β : ℕ → ℝ} [IsDiscWeight β] (r : ℝ)
    (f : WeightedHardySpace β) (z : ℂ) : (r • f) z = (r : ℂ) * f z := rfl

@[simp, grind =] theorem coeff_zero {β : ℕ → ℝ} (n : ℕ) :
    (0 : WeightedHardySpace β).coeff n = 0 := rfl

@[simp, grind =] theorem coeff_add {β : ℕ → ℝ} [IsDiscWeight β] (f g : WeightedHardySpace β)
    (n : ℕ) : (f + g).coeff n = f.coeff n + g.coeff n := rfl

@[simp, grind =] theorem coeff_neg {β : ℕ → ℝ} (f : WeightedHardySpace β) (n : ℕ) :
    (-f).coeff n = -f.coeff n := rfl

@[simp, grind =] theorem coeff_sub {β : ℕ → ℝ} [IsDiscWeight β] (f g : WeightedHardySpace β)
    (n : ℕ) : (f - g).coeff n = f.coeff n - g.coeff n := rfl

@[simp, grind =] theorem coeff_smul {β : ℕ → ℝ} (c : ℂ) (f : WeightedHardySpace β) (n : ℕ) :
    (c • f).coeff n = c * f.coeff n := rfl

@[simp, grind =] theorem coeff_real_smul {β : ℕ → ℝ} (r : ℝ) (f : WeightedHardySpace β) (n : ℕ) :
    (r • f).coeff n = (r : ℂ) * f.coeff n := rfl

/-- Additive commutative group structure on `WeightedHardySpace β`. -/
instance instAddCommGroup {β : ℕ → ℝ} [IsDiscWeight β] : AddCommGroup (WeightedHardySpace β) :=
  Function.Injective.addCommGroup coeff (by exact coeff_injective β)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f n ↦ funext fun m ↦ (nsmul_eq_mul n (f.coeff m)).symm)
    (fun f k ↦ funext fun m ↦ (zsmul_eq_mul (f.coeff m) k).symm)

/-- Complex vector space structure on `WeightedHardySpace β`. -/
instance instModule {β : ℕ → ℝ} [IsDiscWeight β] : Module ℂ (WeightedHardySpace β) :=
  Function.Injective.module ℂ ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩
    (by exact coeff_injective β) (fun _ _ ↦ rfl)

/-- Real vector space structure on `WeightedHardySpace β`. -/
instance instModuleReal {β : ℕ → ℝ} [IsDiscWeight β] : Module ℝ (WeightedHardySpace β) :=
  Function.Injective.module ℝ ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩
    (by exact coeff_injective β) (fun r f ↦ funext fun m ↦ by simp [Complex.real_smul])

/-- Scalar tower `ℝ → ℂ → WeightedHardySpace β`. -/
instance instIsScalarTower {β : ℕ → ℝ} :
    IsScalarTower ℝ ℂ (WeightedHardySpace β) where
  smul_assoc r c f := ext_coeff fun n ↦ by simp [coeff_smul, coeff_real_smul, mul_assoc]

/-- Norm `‖f‖ = Real.sqrt (∑' n, ‖f.coeff n‖ ^ 2 * β n)` on `WeightedHardySpace β`. -/
instance instNorm {β : ℕ → ℝ} : Norm (WeightedHardySpace β) where
  norm f := Real.sqrt (∑' n : ℕ, ‖f.coeff n‖ ^ 2 * β n)

/-- Norm formula `‖f‖ = Real.sqrt (∑' n, ‖f.coeff n‖ ^ 2 * β n)`. -/
theorem norm_eq_sqrt_tsum {β : ℕ → ℝ} (f : WeightedHardySpace β) :
    ‖f‖ = Real.sqrt (∑' n : ℕ, ‖f.coeff n‖ ^ 2 * β n) := rfl

private lemma memℓp_coeff_mul_sqrt {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) :
    Memℓp (fun n : ℕ ↦ f.coeff n * (Real.sqrt (β n) : ℂ)) 2 := by
  refine memℓp_gen (f.summable_norm_sq_mul.congr fun n ↦ ?_)
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (IsDiscWeight.nonneg n)]

private lemma summable_div_sqrt_sq_mul {β : ℕ → ℝ} [IsDiscWeight β]
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable (fun n : ℕ ↦ ‖x n / (Real.sqrt (β n) : ℂ)‖ ^ 2 * β n) := by
  have hx : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  refine hx.congr fun n ↦ ?_
  have hpos : 0 < β n := IsDiscWeight.pos n
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt hpos.le, div_mul_cancel₀ _ hpos.ne']

private def toLpAux {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) :
    lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ f.coeff n * (Real.sqrt (β n) : ℂ), memℓp_coeff_mul_sqrt f⟩

private lemma toLpAux_apply {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) (n : ℕ) :
    toLpAux f n = f.coeff n * (Real.sqrt (β n) : ℂ) := rfl

private lemma toLpAux_add {β : ℕ → ℝ} [IsDiscWeight β] (f g : WeightedHardySpace β) :
    toLpAux (f + g) = toLpAux f + toLpAux g := by
  ext n; change (f.coeff n + g.coeff n) * _ = f.coeff n * _ + g.coeff n * _; ring

private lemma toLpAux_smul {β : ℕ → ℝ} [IsDiscWeight β] (c : ℂ) (f : WeightedHardySpace β) :
    toLpAux (c • f) = c • toLpAux f := by
  ext n; change (c * f.coeff n) * _ = c * (f.coeff n * _); ring

private lemma norm_toLpAux {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) :
    ‖toLpAux f‖ = ‖f‖ := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (toLpAux f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  have htsum : ∑' n : ℕ, ‖toLpAux f n‖ ^ 2 = ∑' n : ℕ, ‖f.coeff n‖ ^ 2 * β n :=
    tsum_congr fun n ↦ by
      simp only [toLpAux_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (IsDiscWeight.nonneg n)]
  rw [norm_eq_sqrt_tsum, ← htsum, ← h, Real.sqrt_sq (norm_nonneg _)]

/-- `NormedSpace.Core ℂ` witness on `WeightedHardySpace β`. -/
theorem normedCore {β : ℕ → ℝ} [IsDiscWeight β] :
    NormedSpace.Core ℂ (WeightedHardySpace β) where
  norm_nonneg _ := Real.sqrt_nonneg _
  norm_eq_zero_iff f := by
    rw [← norm_toLpAux, norm_eq_zero]
    refine ⟨fun h ↦ ext_coeff fun n ↦ ?_, fun h ↦ by subst h; ext n; simp [toLpAux]⟩
    have hsq : (Real.sqrt (β n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (IsDiscWeight.pos n)).ne'
    exact (mul_eq_zero.mp (congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x n) h)).resolve_right hsq
  norm_smul c f := by rw [← norm_toLpAux, ← norm_toLpAux, toLpAux_smul, norm_smul]
  norm_triangle f g := by
    rw [← norm_toLpAux, ← norm_toLpAux, ← norm_toLpAux, toLpAux_add]; exact norm_add_le _ _

/-- Normed additive commutative group structure on `WeightedHardySpace β`. -/
instance instNormedAddCommGroup {β : ℕ → ℝ} [IsDiscWeight β] :
    NormedAddCommGroup (WeightedHardySpace β) := NormedAddCommGroup.ofCore (normedCore (β := β))

/-- Normed complex vector space structure on `WeightedHardySpace β`. -/
instance instNormedSpace {β : ℕ → ℝ} [IsDiscWeight β] :
    NormedSpace ℂ (WeightedHardySpace β) := NormedSpace.ofCore (normedCore (β := β))

/-- Normed real vector space structure on `WeightedHardySpace β`. -/
instance instNormedSpaceReal {β : ℕ → ℝ} [IsDiscWeight β] :
    NormedSpace ℝ (WeightedHardySpace β) := NormedSpace.restrictScalars ℝ ℂ (WeightedHardySpace β)

/-- Squared norm formula `‖f‖ ^ 2 = ∑' n, ‖f.coeff n‖ ^ 2 * β n`. -/
theorem norm_sq_eq_tsum {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) :
    ‖f‖ ^ 2 = ∑' n : ℕ, ‖f.coeff n‖ ^ 2 * β n :=
  Real.sq_sqrt (tsum_nonneg fun n ↦ mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg n))

/-- Weighted $\ell^2(\beta)$ inner product `⟪f, g⟫_ℂ = ∑' n, conj (f.coeff n) * g.coeff n * β n`. -/
instance instInner {β : ℕ → ℝ} : Inner ℂ (WeightedHardySpace β) where
  inner f g := ∑' n : ℕ, starRingEnd ℂ (f.coeff n) * g.coeff n * (β n : ℂ)

theorem inner_def {β : ℕ → ℝ} (f g : WeightedHardySpace β) :
    ⟪f, g⟫_ℂ = ∑' n : ℕ, starRingEnd ℂ (f.coeff n) * g.coeff n * (β n : ℂ) := rfl

private lemma inner_term_eq_toLpAux {β : ℕ → ℝ} [IsDiscWeight β]
    (f g : WeightedHardySpace β) (n : ℕ) :
    starRingEnd ℂ (f.coeff n) * g.coeff n * (β n : ℂ) = ⟪toLpAux f n, toLpAux g n⟫_ℂ := by
  have hsq : ((Real.sqrt (β n) : ℂ) * (Real.sqrt (β n) : ℂ)) = (β n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (IsDiscWeight.nonneg n)]
  simp only [toLpAux_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← hsq]; ring

/-- The weighted inner-product series `∑' n, conj (f.coeff n) * g.coeff n * β n` is summable. -/
theorem summable_inner_term {β : ℕ → ℝ} [IsDiscWeight β] (f g : WeightedHardySpace β) :
    Summable (fun n : ℕ ↦ starRingEnd ℂ (f.coeff n) * g.coeff n * (β n : ℂ)) :=
  (lp.summable_inner (toLpAux f) (toLpAux g)).congr fun n ↦ (inner_term_eq_toLpAux f g n).symm

private lemma inner_eq_toLpAux {β : ℕ → ℝ} [IsDiscWeight β] (f g : WeightedHardySpace β) :
    ⟪f, g⟫_ℂ = ⟪toLpAux f, toLpAux g⟫_ℂ := by
  rw [inner_def, lp.inner_eq_tsum]; exact tsum_congr (inner_term_eq_toLpAux f g)

/-- Complex inner product space structure on `WeightedHardySpace β`. -/
instance instInnerProductSpace {β : ℕ → ℝ} [IsDiscWeight β] :
    InnerProductSpace ℂ (WeightedHardySpace β) :=
  { instNormedSpace with
    norm_sq_eq_re_inner := fun f ↦ by
      rw [← norm_toLpAux f, inner_eq_toLpAux, norm_sq_eq_re_inner (𝕜 := ℂ)]
    conj_inner_symm := fun f g ↦ by rw [inner_eq_toLpAux, inner_eq_toLpAux, inner_conj_symm]
    add_left := fun f g h ↦ by
      rw [inner_eq_toLpAux, toLpAux_add f g, inner_add_left, ← inner_eq_toLpAux, ← inner_eq_toLpAux]
    smul_left := fun f g c ↦ by
      rw [inner_eq_toLpAux, toLpAux_smul c f, inner_smul_left, ← inner_eq_toLpAux] }

/-- Canonical linear isometric equivalence between `WeightedHardySpace β` and `lp (fun _ ↦ ℂ) 2`
via `f ↦ (n ↦ f.coeff n * √(β n))`. -/
def weightedEll2Iso (β : ℕ → ℝ) [IsDiscWeight β] :
    WeightedHardySpace β ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f := ⟨fun n ↦ f.coeff n * (Real.sqrt (β n) : ℂ), by exact memℓp_coeff_mul_sqrt f⟩
  map_add' f g := by ext n; change (f.coeff n + g.coeff n) * _ = f.coeff n * _ + g.coeff n * _; ring
  map_smul' c f := by ext n; change (c * f.coeff n) * _ = c * (f.coeff n * _); ring
  invFun x := ofCoeff (fun n ↦ x n / (Real.sqrt (β n) : ℂ)) (by exact summable_div_sqrt_sq_mul x)
  left_inv f := ext_coeff fun n ↦ by
    have hsq : (Real.sqrt (β n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (IsDiscWeight.pos n)).ne'
    simp [mul_div_cancel_right₀ _ hsq]
  right_inv x := by
    ext n
    have hsq : (Real.sqrt (β n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (IsDiscWeight.pos n)).ne'
    simp [div_mul_cancel₀ _ hsq]
  norm_map' f := by exact norm_toLpAux f

theorem weightedEll2Iso_def (β : ℕ → ℝ) [IsDiscWeight β] (f : WeightedHardySpace β) :
    (weightedEll2Iso β f : ℕ → ℂ) = fun n ↦ f.coeff n * (Real.sqrt (β n) : ℂ) := rfl

@[simp, grind =] theorem weightedEll2Iso_apply_apply (β : ℕ → ℝ) [IsDiscWeight β]
    (f : WeightedHardySpace β) (n : ℕ) :
    weightedEll2Iso β f n = f.coeff n * (Real.sqrt (β n) : ℂ) := rfl

@[simp, grind =] theorem coeff_weightedEll2Iso_symm (β : ℕ → ℝ) [IsDiscWeight β]
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    ((weightedEll2Iso β).symm x).coeff n = x n / (Real.sqrt (β n) : ℂ) := rfl

theorem weightedEll2Iso_symm_apply_of_mem (β : ℕ → ℝ) [IsDiscWeight β]
    (x : lp (fun _ : ℕ ↦ ℂ) 2) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (weightedEll2Iso β).symm x z = ∑' n : ℕ, (x n / (Real.sqrt (β n) : ℂ)) * z ^ n :=
  ((weightedEll2Iso β).symm x).apply_of_mem hz

/-- `WeightedHardySpace β` is a complete Hilbert space. -/
instance instCompleteSpace {β : ℕ → ℝ} [IsDiscWeight β] : CompleteSpace (WeightedHardySpace β) :=
  (weightedEll2Iso β).toIsometryEquiv.completeSpace

/-- The analytic monomial `z ↦ z ^ n` in `WeightedHardySpace β`. -/
def monomial (β : ℕ → ℝ) (n : ℕ) : WeightedHardySpace β where
  toFun := (Metric.ball (0 : ℂ) 1).indicator (fun z ↦ z ^ n)
  coeff m := if m = n then 1 else 0
  summable_norm_sq_mul := summable_of_ne_finset_zero (s := {n}) fun m hm ↦ by
    simp [show m ≠ n by simpa using hm]
  toFun_eq' z := by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [indicator_of_mem hz, indicator_of_mem hz, tsum_eq_single n fun m hm ↦ by simp [hm]]
      simp
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]

theorem monomial_def (β : ℕ → ℝ) [IsDiscWeight β] (n : ℕ) (z : ℂ) :
    monomial β n z = (Metric.ball (0 : ℂ) 1).indicator (fun w ↦ w ^ n) z := rfl

@[simp, grind =] theorem coeff_monomial (β : ℕ → ℝ) (n m : ℕ) :
    (monomial β n).coeff m = if m = n then 1 else 0 := rfl

@[simp, grind =] theorem monomial_apply_of_mem (β : ℕ → ℝ) [IsDiscWeight β] (n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : monomial β n z = z ^ n := indicator_of_mem hz _

@[simp, grind =] theorem monomial_apply_of_notMem (β : ℕ → ℝ) [IsDiscWeight β] (n : ℕ) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : monomial β n z = 0 := indicator_of_notMem hz _

@[simp, grind =] theorem weightedEll2Iso_monomial (β : ℕ → ℝ) [IsDiscWeight β] (n : ℕ) :
    weightedEll2Iso β (monomial β n) = lp.single 2 n (Real.sqrt (β n) : ℂ) := by
  ext m; simp only [weightedEll2Iso_apply_apply, coeff_monomial, lp.single_apply]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn]

@[simp, grind =] theorem norm_monomial (β : ℕ → ℝ) [IsDiscWeight β] (n : ℕ) :
    ‖monomial β n‖ = Real.sqrt (β n) := by
  rw [← (weightedEll2Iso β).norm_map, weightedEll2Iso_monomial,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

@[simp, grind =] theorem inner_monomial (β : ℕ → ℝ) (m n : ℕ) :
    ⟪monomial β m, monomial β n⟫_ℂ = if m = n then (β n : ℂ) else 0 := by
  rw [inner_def, tsum_eq_single m fun k hk ↦ by simp [hk]]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn]

@[simp] theorem monomial_ne_zero (β : ℕ → ℝ) [IsDiscWeight β] (n : ℕ) : monomial β n ≠ 0 := by
  rw [← norm_pos_iff, norm_monomial]; exact Real.sqrt_pos.mpr (IsDiscWeight.pos n)

/-- `WeightedHardySpace β` is nontrivial (witnessed by `monomial β 0 ≠ 0`). -/
instance instNontrivial {β : ℕ → ℝ} [IsDiscWeight β] : Nontrivial (WeightedHardySpace β) :=
  ⟨⟨monomial β 0, 0, monomial_ne_zero β 0⟩⟩

/-- Canonical orthonormal Hilbert basis `e_n(z) = (√(β n))⁻¹ • z ^ n` of `WeightedHardySpace β`. -/
def hilbertBasis (β : ℕ → ℝ) [IsDiscWeight β] : HilbertBasis ℕ ℂ (WeightedHardySpace β) :=
  HilbertBasis.ofRepr (weightedEll2Iso β)

theorem hilbertBasis_def (β : ℕ → ℝ) [IsDiscWeight β] :
    hilbertBasis β = HilbertBasis.ofRepr (weightedEll2Iso β) := rfl

@[simp] theorem hilbertBasis_repr (β : ℕ → ℝ) [IsDiscWeight β] :
    (hilbertBasis β).repr = weightedEll2Iso β := rfl

@[simp, grind =] theorem hilbertBasis_repr_apply (β : ℕ → ℝ) [IsDiscWeight β]
    (f : WeightedHardySpace β) (n : ℕ) :
    (hilbertBasis β).repr f n = f.coeff n * (Real.sqrt (β n) : ℂ) := rfl

/-- Explicit formula `hilbertBasis β n = ((Real.sqrt (β n))⁻¹ : ℂ) • monomial β n`. -/
theorem hilbertBasis_apply (β : ℕ → ℝ) [IsDiscWeight β] (n : ℕ) :
    hilbertBasis β n = ((Real.sqrt (β n))⁻¹ : ℂ) • monomial β n := by
  apply (weightedEll2Iso β).injective
  have hrepr : weightedEll2Iso β (hilbertBasis β n) = lp.single 2 n (1 : ℂ) :=
    (hilbertBasis β).repr_self n
  have hsq : (Real.sqrt (β n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (IsDiscWeight.pos n)).ne'
  rw [hrepr, map_smul, weightedEll2Iso_monomial]
  ext m; simp only [lp.single_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hmn : m = n
  · subst hmn; rw [Pi.single_eq_same, Pi.single_eq_same, inv_mul_cancel₀ hsq]
  · rw [Pi.single_eq_of_ne hmn, Pi.single_eq_of_ne hmn, mul_zero]

@[simp, grind =] theorem coeff_hilbertBasis (β : ℕ → ℝ) [IsDiscWeight β] (n m : ℕ) :
    (hilbertBasis β n).coeff m = if m = n then ((Real.sqrt (β n))⁻¹ : ℂ) else 0 := by
  rw [hilbertBasis_apply, coeff_smul, coeff_monomial]; split_ifs <;> simp

/-- Every `f : WeightedHardySpace β` is the norm-convergent sum `∑' n, f.coeff n • monomial β n`. -/
theorem hasSum_coeff_smul_monomial {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) :
    HasSum (fun n : ℕ ↦ f.coeff n • monomial β n) f := by
  refine ((hilbertBasis β).hasSum_repr f).congr_fun fun n ↦ ?_
  have hsq : (Real.sqrt (β n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (IsDiscWeight.pos n)).ne'
  rw [hilbertBasis_repr_apply, hilbertBasis_apply, smul_smul, mul_assoc,
    mul_inv_cancel₀ hsq, mul_one]

/-- The algebraic span of `monomial β` coincides with the algebraic span of `hilbertBasis β`. -/
theorem span_monomial_eq_span_hilbertBasis (β : ℕ → ℝ) [IsDiscWeight β] :
    Submodule.span ℂ (Set.range (monomial β)) = Submodule.span ℂ (Set.range (hilbertBasis β)) := by
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨n, rfl⟩
  · have hsq : (Real.sqrt (β n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (IsDiscWeight.pos n)).ne'
    have hsmul := Submodule.smul_mem _ (Real.sqrt (β n) : ℂ)
      (Submodule.subset_span (Set.mem_range_self (f := hilbertBasis β) n))
    rwa [hilbertBasis_apply, smul_smul, mul_inv_cancel₀ hsq, one_smul] at hsmul
  · rw [hilbertBasis_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))

/-- Analytic polynomials (the complex span of `monomial β`) are dense in `WeightedHardySpace β`. -/
theorem dense_span_monomial (β : ℕ → ℝ) [IsDiscWeight β] :
    Dense (Submodule.span ℂ (Set.range (monomial β)) : Set (WeightedHardySpace β)) := by
  rw [span_monomial_eq_span_hilbertBasis, Submodule.dense_iff_topologicalClosure_eq_top]
  exact (hilbertBasis β).dense_span

private lemma summable_inclusion {β₁ β₂ : ℕ → ℝ} [IsDiscWeight β₁] {C : ℝ}
    (hle : ∀ n : ℕ, β₁ n ≤ C * β₂ n) (f : WeightedHardySpace β₂) :
    Summable (fun n : ℕ ↦ ‖f.coeff n‖ ^ 2 * β₁ n) :=
  Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (IsDiscWeight.nonneg n))
    (fun n ↦ by linarith [mul_le_mul_of_nonneg_left (hle n) (sq_nonneg ‖f.coeff n‖)])
    (f.summable_norm_sq_mul.mul_left C)

/-- Continuous weight-comparison inclusion `WeightedHardySpace β₂ →L[ℂ] WeightedHardySpace β₁` when
`∀ n, β₁ n ≤ C * β₂ n`. -/
def inclusionCLM {β₁ β₂ : ℕ → ℝ} [IsDiscWeight β₁] [IsDiscWeight β₂] {C : ℝ}
    (hle : ∀ n : ℕ, β₁ n ≤ C * β₂ n) : WeightedHardySpace β₂ →L[ℂ] WeightedHardySpace β₁ :=
  LinearMap.mkContinuous
    { toFun := fun (f : WeightedHardySpace β₂) ↦
        ⟨f.toFun, f.coeff, by exact summable_inclusion hle f, f.toFun_eq'⟩
      map_add' := fun _ _ ↦ ext_coeff fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext_coeff fun _ ↦ rfl }
    (Real.sqrt C) fun f ↦ by
      have hC : 0 ≤ C :=
        (pos_of_mul_pos_left ((IsDiscWeight.pos 0).trans_le (hle 0)) (IsDiscWeight.nonneg 0)).le
      change Real.sqrt (∑' n : ℕ, ‖f.coeff n‖ ^ 2 * β₁ n) ≤ Real.sqrt C * ‖f‖
      rw [norm_eq_sqrt_tsum f, ← Real.sqrt_mul hC, ← tsum_mul_left]
      exact Real.sqrt_le_sqrt ((summable_inclusion hle f).tsum_le_tsum
        (fun n ↦ by linarith [mul_le_mul_of_nonneg_left (hle n) (sq_nonneg ‖f.coeff n‖)])
        (f.summable_norm_sq_mul.mul_left C))

theorem inclusionCLM_def {β₁ β₂ : ℕ → ℝ} [IsDiscWeight β₁] [IsDiscWeight β₂] {C : ℝ}
    (hle : ∀ n : ℕ, β₁ n ≤ C * β₂ n) (f : WeightedHardySpace β₂) :
    (inclusionCLM hle f).coeff = f.coeff := rfl

@[simp, grind =] theorem inclusionCLM_apply {β₁ β₂ : ℕ → ℝ} [IsDiscWeight β₁] [IsDiscWeight β₂]
    {C : ℝ} (hle : ∀ n : ℕ, β₁ n ≤ C * β₂ n) (f : WeightedHardySpace β₂) (z : ℂ) :
    inclusionCLM hle f z = f z := rfl

@[simp, grind =] theorem coeff_inclusionCLM {β₁ β₂ : ℕ → ℝ} [IsDiscWeight β₁] [IsDiscWeight β₂]
    {C : ℝ} (hle : ∀ n : ℕ, β₁ n ≤ C * β₂ n) (f : WeightedHardySpace β₂) (n : ℕ) :
    (inclusionCLM hle f).coeff n = f.coeff n := rfl

/-- Operator norm bound `‖inclusionCLM hle‖ ≤ Real.sqrt C`. -/
theorem norm_inclusionCLM_le {β₁ β₂ : ℕ → ℝ} [IsDiscWeight β₁] [IsDiscWeight β₂] {C : ℝ}
    (hle : ∀ n : ℕ, β₁ n ≤ C * β₂ n) : ‖inclusionCLM hle‖ ≤ Real.sqrt C :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg C) _

/-- Continuous linear equivalence `WeightedHardySpace β₁ ≃L[ℂ] WeightedHardySpace β₂` between
comparable disc weights satisfying `c * β₁ n ≤ β₂ n ≤ C * β₁ n` (`0 < c`). -/
def equivOfWeightBounds {β₁ β₂ : ℕ → ℝ} [IsDiscWeight β₁] [IsDiscWeight β₂] {c C : ℝ}
    (hc : 0 < c) (hlo : ∀ n : ℕ, c * β₁ n ≤ β₂ n) (hhi : ∀ n : ℕ, β₂ n ≤ C * β₁ n) :
    WeightedHardySpace β₁ ≃L[ℂ] WeightedHardySpace β₂ :=
  ContinuousLinearEquiv.ofContinuousLinearMap (inclusionCLM hhi)
    (inclusionCLM (C := c⁻¹) fun n ↦ by
      calc
        β₁ n = c⁻¹ * (c * β₁ n) := (inv_mul_cancel_left₀ hc.ne' _).symm
        _ ≤ c⁻¹ * β₂ n := mul_le_mul_of_nonneg_left (hlo n) (inv_nonneg.mpr hc.le))
    (ContinuousLinearMap.ext fun _ ↦ ext_coeff fun _ ↦ rfl)
    (ContinuousLinearMap.ext fun _ ↦ ext_coeff fun _ ↦ rfl)

theorem equivOfWeightBounds_def {β₁ β₂ : ℕ → ℝ} [IsDiscWeight β₁] [IsDiscWeight β₂] {c C : ℝ}
    (hc : 0 < c) (hlo : ∀ n : ℕ, c * β₁ n ≤ β₂ n) (hhi : ∀ n : ℕ, β₂ n ≤ C * β₁ n)
    (f : WeightedHardySpace β₁) : equivOfWeightBounds hc hlo hhi f = inclusionCLM hhi f := rfl

@[simp, grind =] theorem equivOfWeightBounds_apply {β₁ β₂ : ℕ → ℝ}
    [IsDiscWeight β₁] [IsDiscWeight β₂] {c C : ℝ}
    (hc : 0 < c) (hlo : ∀ n : ℕ, c * β₁ n ≤ β₂ n) (hhi : ∀ n : ℕ, β₂ n ≤ C * β₁ n)
    (f : WeightedHardySpace β₁) (z : ℂ) : equivOfWeightBounds hc hlo hhi f z = f z := rfl

@[simp, grind =] theorem coeff_equivOfWeightBounds {β₁ β₂ : ℕ → ℝ}
    [IsDiscWeight β₁] [IsDiscWeight β₂] {c C : ℝ}
    (hc : 0 < c) (hlo : ∀ n : ℕ, c * β₁ n ≤ β₂ n) (hhi : ∀ n : ℕ, β₂ n ≤ C * β₁ n)
    (f : WeightedHardySpace β₁) (n : ℕ) :
    (equivOfWeightBounds hc hlo hhi f).coeff n = f.coeff n := rfl

@[simp, grind =] theorem equivOfWeightBounds_symm_apply {β₁ β₂ : ℕ → ℝ}
    [IsDiscWeight β₁] [IsDiscWeight β₂] {c C : ℝ}
    (hc : 0 < c) (hlo : ∀ n : ℕ, c * β₁ n ≤ β₂ n) (hhi : ∀ n : ℕ, β₂ n ≤ C * β₁ n)
    (g : WeightedHardySpace β₂) (z : ℂ) : (equivOfWeightBounds hc hlo hhi).symm g z = g z := rfl

@[simp, grind =] theorem coeff_equivOfWeightBounds_symm {β₁ β₂ : ℕ → ℝ}
    [IsDiscWeight β₁] [IsDiscWeight β₂] {c C : ℝ}
    (hc : 0 < c) (hlo : ∀ n : ℕ, c * β₁ n ≤ β₂ n) (hhi : ∀ n : ℕ, β₂ n ≤ C * β₁ n)
    (g : WeightedHardySpace β₂) (n : ℕ) :
    ((equivOfWeightBounds hc hlo hhi).symm g).coeff n = g.coeff n := rfl

/-- Canonical continuous linear equivalence between `WeightedHardySpace β` and
`WeightedHardySpace (supTailWeight β)` for an essentially decreasing disc weight `β`. -/
def equivSupTailWeight {β : ℕ → ℝ} [IsDiscWeight β] (hβ : IsEssentiallyDecreasing β) :
    let _ : IsDiscWeight (supTailWeight β) := IsDiscWeight.supTailWeight hβ.bddAbove
    WeightedHardySpace β ≃L[ℂ] WeightedHardySpace (supTailWeight β) :=
  let _ : IsDiscWeight (supTailWeight β) := IsDiscWeight.supTailWeight hβ.bddAbove
  let hspec := (isEssentiallyDecreasing_iff_supTailWeight_le.mp hβ).2
  equivOfWeightBounds zero_lt_one
    (fun n ↦ by simpa using le_supTailWeight hβ.bddAbove n) hspec.choose_spec.2

theorem equivSupTailWeight_def {β : ℕ → ℝ} [IsDiscWeight β]
    (hβ : IsEssentiallyDecreasing β) (f : WeightedHardySpace β) :
    (equivSupTailWeight hβ f).coeff = f.coeff := rfl

theorem equivSupTailWeight_apply {β : ℕ → ℝ}
    [IsDiscWeight β] (hβ : IsEssentiallyDecreasing β)
    (f : WeightedHardySpace β) (z : ℂ) :
    let _ : IsDiscWeight (supTailWeight β) := IsDiscWeight.supTailWeight hβ.bddAbove
    equivSupTailWeight hβ f z = f z := rfl

@[simp, grind =] theorem coeff_equivSupTailWeight {β : ℕ → ℝ}
    [IsDiscWeight β] (hβ : IsEssentiallyDecreasing β)
    (f : WeightedHardySpace β) (n : ℕ) : (equivSupTailWeight hβ f).coeff n = f.coeff n := rfl

/-! ### Section 3: Evaluation, Derivative Functionals, and Reproducing Kernels -/

/-- Each Taylor coefficient satisfies `‖f.coeff n‖ ≤ (Real.sqrt (β n))⁻¹ * ‖f‖`. -/
theorem norm_coeff_le {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) (n : ℕ) :
    ‖f.coeff n‖ ≤ (Real.sqrt (β n))⁻¹ * ‖f‖ := by
  have hsq : 0 < Real.sqrt (β n) := Real.sqrt_pos.mpr (IsDiscWeight.pos n)
  have hlp : ‖weightedEll2Iso β f n‖ ≤ ‖weightedEll2Iso β f‖ :=
    lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (weightedEll2Iso β f) n
  rw [weightedEll2Iso_apply_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq.le,
    LinearIsometryEquiv.norm_map] at hlp
  exact (le_inv_mul_iff₀ hsq).mpr (by linarith)

/-- Continuous linear functional `f ↦ f.coeff n` extracting the `n`-th Taylor coefficient. -/
def coeffCLM (β : ℕ → ℝ) [IsDiscWeight β] (n : ℕ) : WeightedHardySpace β →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.coeff n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (Real.sqrt (β n))⁻¹ (fun f ↦ norm_coeff_le f n)

theorem coeffCLM_def (β : ℕ → ℝ) [IsDiscWeight β] (n : ℕ) :
    (coeffCLM β n : WeightedHardySpace β → ℂ) = fun f ↦ f.coeff n := rfl

@[simp, grind =] theorem coeffCLM_apply (β : ℕ → ℝ) [IsDiscWeight β] (n : ℕ)
    (f : WeightedHardySpace β) : coeffCLM β n f = f.coeff n := rfl

@[simp, grind =] theorem norm_coeffCLM (β : ℕ → ℝ) [IsDiscWeight β] (n : ℕ) :
    ‖coeffCLM β n‖ = (Real.sqrt (β n))⁻¹ := by
  apply le_antisymm (LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)
  have hnorm : ‖hilbertBasis β n‖ = 1 := (hilbertBasis β).orthonormal.1 n
  have hval : ‖coeffCLM β n (hilbertBasis β n)‖ = (Real.sqrt (β n))⁻¹ := by
    simp [coeffCLM_apply, coeff_hilbertBasis, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    (Real.sqrt (β n))⁻¹ = ‖coeffCLM β n (hilbertBasis β n)‖ := hval.symm
    _ ≤ ‖coeffCLM β n‖ * ‖hilbertBasis β n‖ := (coeffCLM β n).le_opNorm _
    _ = ‖coeffCLM β n‖ := by rw [hnorm, mul_one]

private lemma summable_reproducingKernel_coeff {β : ℕ → ℝ} [IsDiscWeight β] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖(starRingEnd ℂ z) ^ n / (β n : ℂ)‖ ^ 2 * β n) := by
  have hr : ‖z‖ ∈ Set.Ico (0 : ℝ) 1 := ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
  refine (IsDiscWeight.summable_pow_two_mul_div (β := β) hr).congr fun n ↦ ?_
  have hpos : 0 < β n := IsDiscWeight.pos n
  rw [norm_div, norm_pow, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    div_pow]
  field_simp [hpos.ne']; rw [← pow_mul, mul_comm 2 n]

/-- The reproducing kernel `K_z(w) = ∑' n, (conj z * w) ^ n / β n` in `WeightedHardySpace β` at an
interior point `z ∈ Metric.ball (0 : ℂ) 1`. -/
def reproducingKernel (β : ℕ → ℝ) [IsDiscWeight β] {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    WeightedHardySpace β :=
  ofCoeff (fun n ↦ (starRingEnd ℂ z) ^ n / (β n : ℂ)) (by exact summable_reproducingKernel_coeff hz)

theorem reproducingKernel_def (β : ℕ → ℝ) [IsDiscWeight β] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (reproducingKernel β hz).coeff = fun n ↦ (starRingEnd ℂ z) ^ n / (β n : ℂ) := rfl

@[simp, grind =] theorem coeff_reproducingKernel (β : ℕ → ℝ) [IsDiscWeight β] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    (reproducingKernel β hz).coeff n = (starRingEnd ℂ z) ^ n / (β n : ℂ) := rfl

/-- Pointwise series formula for `reproducingKernel β hz` on `Metric.ball (0 : ℂ) 1`. -/
theorem reproducingKernel_apply_of_mem (β : ℕ → ℝ) [IsDiscWeight β] {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    reproducingKernel β hz w = ∑' n : ℕ, (starRingEnd ℂ z * w) ^ n / (β n : ℂ) := by
  rw [(reproducingKernel β hz).apply_of_mem hw]
  exact tsum_congr fun n ↦ by rw [coeff_reproducingKernel, mul_pow, div_mul_eq_mul_div]

@[simp, grind =] theorem inner_reproducingKernel_left (β : ℕ → ℝ) [IsDiscWeight β] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (f : WeightedHardySpace β) :
    ⟪reproducingKernel β hz, f⟫_ℂ = f z := by
  rw [inner_def, f.apply_of_mem hz]
  refine tsum_congr fun n ↦ ?_
  have hβ : (β n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero n)
  rw [coeff_reproducingKernel, map_div₀, map_pow, Complex.conj_conj, Complex.conj_ofReal]
  field_simp [hβ]

@[simp, grind =] theorem inner_reproducingKernel_right (β : ℕ → ℝ) [IsDiscWeight β] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (f : WeightedHardySpace β) :
    ⟪f, reproducingKernel β hz⟫_ℂ = starRingEnd ℂ (f z) := by
  rw [← inner_conj_symm, inner_reproducingKernel_left]

/-- Uniqueness characterization of `reproducingKernel β hz` by `∀ f, ⟪k, f⟫_ℂ = f z`. -/
theorem eq_reproducingKernel_iff (β : ℕ → ℝ) [IsDiscWeight β] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (k : WeightedHardySpace β) :
    k = reproducingKernel β hz ↔ ∀ f : WeightedHardySpace β, ⟪k, f⟫_ℂ = f z :=
  ⟨fun h f ↦ h ▸ inner_reproducingKernel_left β hz f,
   fun h ↦ ext_inner_right ℂ fun f ↦ (h f).trans (inner_reproducingKernel_left β hz f).symm⟩

/-- Squared norm formula `‖reproducingKernel β hz‖ ^ 2 = ∑' n, ‖z‖ ^ (2 * n) / β n`. -/
theorem norm_reproducingKernel_sq (β : ℕ → ℝ) [IsDiscWeight β] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖reproducingKernel β hz‖ ^ 2 = ∑' n : ℕ, ‖z‖ ^ (2 * n) / β n := by
  rw [norm_sq_eq_tsum]; refine tsum_congr fun n ↦ ?_
  have hpos : 0 < β n := IsDiscWeight.pos n
  rw [coeff_reproducingKernel, norm_div, norm_pow, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg hpos.le, div_pow]
  field_simp [hpos.ne']; rw [← pow_mul, mul_comm 2 n]

/-- Norm formula `‖reproducingKernel β hz‖ = Real.sqrt (∑' n, ‖z‖ ^ (2 * n) / β n)`. -/
theorem norm_reproducingKernel (β : ℕ → ℝ) [IsDiscWeight β] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖reproducingKernel β hz‖ = Real.sqrt (∑' n : ℕ, ‖z‖ ^ (2 * n) / β n) := by
  rw [← Real.sqrt_sq (norm_nonneg (reproducingKernel β hz)), norm_reproducingKernel_sq]

@[simp] theorem reproducingKernel_ne_zero (β : ℕ → ℝ) [IsDiscWeight β] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : reproducingKernel β hz ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun g ↦ g.coeff 0) h
  have hβ0 : (β 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero 0)
  simp [hβ0] at h0

/-- Sharp interior pointwise estimate `‖f z‖ ≤ Real.sqrt (∑' n, ‖z‖ ^ (2 * n) / β n) * ‖f‖`. -/
theorem norm_apply_le {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ Real.sqrt (∑' n : ℕ, ‖z‖ ^ (2 * n) / β n) * ‖f‖ := by
  rw [← inner_reproducingKernel_left β hz f, ← norm_reproducingKernel β hz]
  exact norm_inner_le_norm _ _

/-- Continuous point-evaluation functional `f ↦ f z` at `z ∈ Metric.ball (0 : ℂ) 1`. -/
def evalCLM (β : ℕ → ℝ) [IsDiscWeight β] {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    WeightedHardySpace β →L[ℂ] ℂ :=
  InnerProductSpace.toDual ℂ (WeightedHardySpace β) (reproducingKernel β hz)

theorem evalCLM_def (β : ℕ → ℝ) [IsDiscWeight β] {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    evalCLM β hz = InnerProductSpace.toDual ℂ (WeightedHardySpace β) (reproducingKernel β hz) := rfl

@[simp, grind =] theorem evalCLM_apply (β : ℕ → ℝ) [IsDiscWeight β] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (f : WeightedHardySpace β) : evalCLM β hz f = f z :=
  inner_reproducingKernel_left β hz f

@[simp, grind =] theorem norm_evalCLM (β : ℕ → ℝ) [IsDiscWeight β] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖evalCLM β hz‖ = ‖reproducingKernel β hz‖ :=
  (InnerProductSpace.toDual ℂ (WeightedHardySpace β)).norm_map (reproducingKernel β hz)

private lemma cauchy_iteratedDeriv_bound {β : ℕ → ℝ} [IsDiscWeight β] (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (f : WeightedHardySpace β) :
    let r := (1 - ‖z‖) / 2
    let R := (1 + ‖z‖) / 2
    ‖iteratedDeriv k f z‖ ≤
      (k.factorial : ℝ) * Real.sqrt (∑' n : ℕ, R ^ (2 * n) / β n) / r ^ k * ‖f‖ := by
  intro r R
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hR_mem : R ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> dsimp [R] <;> linarith [norm_nonneg z]
  have hsub : Metric.closedBall z r ⊆ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm] at hw
    have hnw : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
    rw [mem_ball_zero_iff]; dsimp [r] at hw; linarith
  have hdiff : DiffContOnCl ℂ f (Metric.ball z r) :=
    (f.differentiableOn.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  have hbound : ∀ w ∈ Metric.sphere z r,
      ‖f w‖ ≤ Real.sqrt (∑' n : ℕ, R ^ (2 * n) / β n) * ‖f‖ := fun w hw ↦ by
    have hwb : w ∈ Metric.ball (0 : ℂ) 1 := hsub (sphere_subset_closedBall hw)
    have hnw_le : ‖w‖ ≤ R := by
      have h1 : ‖w - z‖ = r := mem_sphere_iff_norm.mp hw
      have h2 : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
      rw [h1] at h2; dsimp [r, R] at h2 ⊢; linarith
    have hw_mem : ‖w‖ ∈ Set.Ico (0 : ℝ) 1 := ⟨norm_nonneg w, mem_ball_zero_iff.mp hwb⟩
    have hker_le : ∑' n : ℕ, ‖w‖ ^ (2 * n) / β n ≤ ∑' n : ℕ, R ^ (2 * n) / β n :=
      (IsDiscWeight.summable_pow_two_mul_div hw_mem).tsum_le_tsum
        (fun n ↦ div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg w) hnw_le _) (IsDiscWeight.nonneg n))
        (IsDiscWeight.summable_pow_two_mul_div hR_mem)
    exact (f.norm_apply_le hwb).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hker_le) (norm_nonneg f))
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr_pos hdiff hbound
  linarith [show (k.factorial : ℝ) * (Real.sqrt (∑' n : ℕ, R ^ (2 * n) / β n) * ‖f‖) / r ^ k =
    (k.factorial : ℝ) * Real.sqrt (∑' n : ℕ, R ^ (2 * n) / β n) / r ^ k * ‖f‖ by ring]

/-- Continuous `k`-th derivative evaluation functional `f ↦ iteratedDeriv k f z` at an interior
point `z ∈ Metric.ball (0 : ℂ) 1`. -/
def iteratedDerivCLM (β : ℕ → ℝ) [IsDiscWeight β] (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : WeightedHardySpace β →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun (f : WeightedHardySpace β) ↦ iteratedDeriv k f z
      map_add' := fun (f g : WeightedHardySpace β) ↦ iteratedDeriv_add
        ((f.analyticOnNhd z hz).contDiffAt.of_le le_top)
        ((g.analyticOnNhd z hz).contDiffAt.of_le le_top)
      map_smul' := fun (c : ℂ) (f : WeightedHardySpace β) ↦ by
        change iteratedDeriv k (c • (f : ℂ → ℂ)) z = c * iteratedDeriv k (f : ℂ → ℂ) z
        simpa only [smul_eq_mul] using
          iteratedDeriv_const_smul_field (x := z) (n := k) c (f : ℂ → ℂ) }
    ((k.factorial : ℝ) * Real.sqrt (∑' n : ℕ, ((1 + ‖z‖) / 2) ^ (2 * n) / β n) /
      ((1 - ‖z‖) / 2) ^ k)
    (fun f ↦ by exact cauchy_iteratedDeriv_bound k hz f)

theorem iteratedDerivCLM_def (β : ℕ → ℝ) [IsDiscWeight β] (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (iteratedDerivCLM β k hz : WeightedHardySpace β → ℂ) =
      fun f : WeightedHardySpace β ↦ iteratedDeriv k f z := rfl

@[simp, grind =] theorem iteratedDerivCLM_apply (β : ℕ → ℝ) [IsDiscWeight β] (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (f : WeightedHardySpace β) :
    iteratedDerivCLM β k hz f = iteratedDeriv k f z := rfl

/-- Iterated derivative of `monomial β n` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =] theorem iteratedDeriv_monomial_of_mem (β : ℕ → ℝ) [IsDiscWeight β] (k n : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv k (monomial β n) z = (n.descFactorial k : ℂ) * z ^ (n - k) := by
  have heq : Set.EqOn (monomial β n : ℂ → ℂ) (fun w : ℂ ↦ w ^ n) (Metric.ball (0 : ℂ) 1) :=
    fun _ hw ↦ monomial_apply_of_mem β n hw
  rw [heq.iteratedDeriv_of_isOpen isOpen_ball k hz, iteratedDeriv_pow]

/-- Term-by-term differentiation of Taylor series in `WeightedHardySpace β` on `Metric.ball 0 1`. -/
theorem hasSum_iteratedDeriv {β : ℕ → ℝ} [IsDiscWeight β] (f : WeightedHardySpace β) (k : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (n.descFactorial k : ℂ) * f.coeff n * z ^ (n - k))
      (iteratedDeriv k f z) := by
  refine ((iteratedDerivCLM β k hz).hasSum (hasSum_coeff_smul_monomial f)).congr_fun fun n ↦ ?_
  rw [map_smul, iteratedDerivCLM_apply, iteratedDeriv_monomial_of_mem β k n hz, smul_eq_mul]; ring

/-- The `k`-th derivative reproducing kernel `K_z^{(k)}` in `WeightedHardySpace β` representing
`f ↦ iteratedDeriv k f z` via `⟪derivReproducingKernel β k hz, f⟫_ℂ = iteratedDeriv k f z`. -/
def derivReproducingKernel (β : ℕ → ℝ) [IsDiscWeight β] (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : WeightedHardySpace β :=
  (InnerProductSpace.toDual ℂ (WeightedHardySpace β)).symm (iteratedDerivCLM β k hz)

theorem derivReproducingKernel_def (β : ℕ → ℝ) [IsDiscWeight β] (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    derivReproducingKernel β k hz =
      (InnerProductSpace.toDual ℂ (WeightedHardySpace β)).symm (iteratedDerivCLM β k hz) := rfl

@[simp, grind =] theorem inner_derivReproducingKernel_left (β : ℕ → ℝ) [IsDiscWeight β] (k : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (f : WeightedHardySpace β) :
    ⟪derivReproducingKernel β k hz, f⟫_ℂ = iteratedDeriv k f z := by simp [derivReproducingKernel]

@[simp, grind =] theorem inner_derivReproducingKernel_right (β : ℕ → ℝ) [IsDiscWeight β] (k : ℕ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (f : WeightedHardySpace β) :
    ⟪f, derivReproducingKernel β k hz⟫_ℂ = starRingEnd ℂ (iteratedDeriv k f z) := by
  rw [← inner_conj_symm, inner_derivReproducingKernel_left]

@[simp, grind =] theorem norm_iteratedDerivCLM (β : ℕ → ℝ) [IsDiscWeight β] (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖iteratedDerivCLM β k hz‖ = ‖derivReproducingKernel β k hz‖ :=
  ((InnerProductSpace.toDual ℂ (WeightedHardySpace β)).symm.norm_map
    (iteratedDerivCLM β k hz)).symm

@[simp, grind =] theorem coeff_derivReproducingKernel (β : ℕ → ℝ) [IsDiscWeight β] (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    (derivReproducingKernel β k hz).coeff n =
      if k ≤ n then ((n.descFactorial k : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (n - k) / (β n : ℂ)
      else 0 := by
  have hin := inner_derivReproducingKernel_left β k hz (monomial β n)
  rw [iteratedDeriv_monomial_of_mem β k n hz, inner_def,
    tsum_eq_single n fun m hm ↦ by simp [coeff_monomial, hm]] at hin
  simp only [coeff_monomial, ↓reduceIte, mul_one] at hin
  have hconj := congrArg (starRingEnd ℂ) hin
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal, map_natCast, map_pow] at hconj
  have hβ : (β n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero n)
  have hcoeff : (derivReproducingKernel β k hz).coeff n =
      ((n.descFactorial k : ℝ) : ℂ) * (starRingEnd ℂ z) ^ (n - k) / (β n : ℂ) := by
    rw [eq_div_iff hβ]; simpa [Complex.ofReal_natCast] using hconj
  rw [hcoeff]; split_ifs with hkn
  · rfl
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hkn)]

@[simp] theorem derivReproducingKernel_zero (β : ℕ → ℝ) [IsDiscWeight β] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    derivReproducingKernel β 0 hz = reproducingKernel β hz :=
  ext_coeff fun n ↦ by simp [coeff_derivReproducingKernel, coeff_reproducingKernel]

private lemma derivReproducingKernel_shifted_term {β : ℕ → ℝ} [IsDiscWeight β] (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    ‖(derivReproducingKernel β k hz).coeff (n + k)‖ ^ 2 * β (n + k) =
      ((n + k).descFactorial k : ℝ) ^ 2 * ‖z‖ ^ (2 * n) / β (n + k) := by
  have hpos : 0 < β (n + k) := IsDiscWeight.pos (n + k)
  have hkn : k ≤ n + k := Nat.le_add_left k n
  simp only [coeff_derivReproducingKernel, hkn, ↓reduceIte, Nat.add_sub_cancel, norm_div, norm_mul,
    norm_pow, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg hpos.le]
  field_simp [hpos.ne']; rw [← pow_mul, mul_comm 2 n]

/-- For every disc weight `β`, `k : ℕ`, and `r ∈ [0, 1)`, the `k`-th derivative kernel series
`∑' n, ((n + k).descFactorial k : ℝ) ^ 2 * r ^ (2 * n) / β (n + k)` is summable. -/
theorem summable_descFactorial_sq_mul_pow_div (β : ℕ → ℝ) [IsDiscWeight β] (k : ℕ) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ ((n + k).descFactorial k : ℝ) ^ 2 * r ^ (2 * n) / β (n + k)) := by
  have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1]; exact hr.2
  refine ((summable_nat_add_iff k).mpr (derivReproducingKernel β k hz).summable_norm_sq_mul).congr
    fun n ↦ ?_
  rw [derivReproducingKernel_shifted_term k hz n, Complex.norm_real, Real.norm_of_nonneg hr.1]

/-- Squared norm formula for `derivReproducingKernel β k hz`:
`∑' n, ((n + k).descFactorial k : ℝ) ^ 2 * ‖z‖ ^ (2 * n) / β (n + k)`. -/
theorem norm_derivReproducingKernel_sq (β : ℕ → ℝ) [IsDiscWeight β] (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖derivReproducingKernel β k hz‖ ^ 2 =
      ∑' n : ℕ, ((n + k).descFactorial k : ℝ) ^ 2 * ‖z‖ ^ (2 * n) / β (n + k) := by
  rw [norm_sq_eq_tsum,
    ← (derivReproducingKernel β k hz).summable_norm_sq_mul.sum_add_tsum_nat_add k]
  have hfin : ∑ i ∈ Finset.range k,
      ‖(derivReproducingKernel β k hz).coeff i‖ ^ 2 * β i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [coeff_derivReproducingKernel, not_le.mpr (Finset.mem_range.mp hi)]
  rw [hfin, zero_add]; exact tsum_congr (derivReproducingKernel_shifted_term k hz)

/-- Norm formula for `derivReproducingKernel β k hz`. -/
theorem norm_derivReproducingKernel (β : ℕ → ℝ) [IsDiscWeight β] (k : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖derivReproducingKernel β k hz‖ =
      Real.sqrt (∑' n : ℕ, ((n + k).descFactorial k : ℝ) ^ 2 * ‖z‖ ^ (2 * n) / β (n + k)) := by
  rw [← Real.sqrt_sq (norm_nonneg (derivReproducingKernel β k hz)), norm_derivReproducingKernel_sq]

/-- The boundary approach filter `‖z‖ → 1⁻` on `Metric.ball (0 : ℂ) 1` is nontrivial (`NeBot`). -/
theorem neBot_comap_norm_nhdsLT :
    Filter.NeBot (Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖(z : ℂ)‖) (𝓝[<] (1 : ℝ))) := by
  rw [Filter.comap_neBot_iff]; intro s hs
  obtain ⟨r, hr_s, hr_ico⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem hs (Ico_mem_nhdsLT zero_lt_one))
  have hzb : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_ico.1]; exact hr_ico.2
  exact ⟨⟨(r : ℂ), hzb⟩, by simpa [Complex.norm_real, Real.norm_of_nonneg hr_ico.1] using hr_s⟩

/-- On the unweighted Hardy space `β = 1`, the boundary derivative-kernel series diverges for
every `k : ℕ` (witnessing that `tendsto_norm_derivReproducingKernel_atTop` and
`tendsto_inner_normalized_derivReproducingKernel_zero` apply non-vacuously for all `k`). -/
theorem not_summable_descFactorial_sq_div_const_one (k : ℕ) :
    ¬ Summable (fun n : ℕ ↦ ((n + k).descFactorial k : ℝ) ^ 2 / (1 : ℝ)) := by
  intro hsum
  have hlim := hsum.tendsto_atTop_zero
  have hge : ∀ n : ℕ, (1 : ℝ) ≤ ((n + k).descFactorial k : ℝ) ^ 2 / (1 : ℝ) := fun n ↦ by
    have hpos : 1 ≤ (n + k).descFactorial k :=
      Nat.descFactorial_pos.mpr (Nat.le_add_left k n)
    have h1 : (1 : ℝ) ≤ ((n + k).descFactorial k : ℝ) := by exact_mod_cast hpos
    rw [div_one]; nlinarith
  have hlt := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  rcases hlt with ⟨n, hn⟩; linarith [hge n]

private lemma tendsto_radial_derivKernel_tsum_atTop {β : ℕ → ℝ} [IsDiscWeight β] {k : ℕ}
    (hnsum : ¬ Summable (fun n : ℕ ↦ ((n + k).descFactorial k : ℝ) ^ 2 / β (n + k))) :
    Tendsto (fun r : ℝ ↦
        ∑' n : ℕ, ((n + k).descFactorial k : ℝ) ^ 2 * r ^ (2 * n) / β (n + k))
      (𝓝[<] (1 : ℝ)) atTop := by
  let c : ℕ → ℝ := fun n ↦ ((n + k).descFactorial k : ℝ) ^ 2 / β (n + k)
  have hc_nn : ∀ n : ℕ, 0 ≤ c n := fun _ ↦ div_nonneg (sq_nonneg _) (IsDiscWeight.nonneg _)
  have hpart := (not_summable_iff_tendsto_nat_atTop_of_nonneg hc_nn).mp hnsum
  rw [Filter.tendsto_atTop]; intro M
  obtain ⟨N, hN⟩ := (hpart.eventually_ge_atTop (M + 1)).exists
  have hcont : Continuous (fun r : ℝ ↦ ∑ n ∈ Finset.range N, c n * r ^ (2 * n)) := by fun_prop
  have hlim1 : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, c n * r ^ (2 * n))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ n ∈ Finset.range N, c n)) := by
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  filter_upwards [Ico_mem_nhdsLT zero_lt_one,
    hlim1.eventually (lt_mem_nhds (by linarith : M < ∑ n ∈ Finset.range N, c n))] with r hr hsumN
  have hs := summable_descFactorial_sq_mul_pow_div β k hr
  have hle : ∑ n ∈ Finset.range N, c n * r ^ (2 * n) ≤
      ∑' n : ℕ, ((n + k).descFactorial k : ℝ) ^ 2 * r ^ (2 * n) / β (n + k) := by
    simp_rw [show ∀ n : ℕ, c n * r ^ (2 * n) =
      ((n + k).descFactorial k : ℝ) ^ 2 * r ^ (2 * n) / β (n + k) from fun n ↦ by dsimp [c]; ring]
    exact hs.sum_le_tsum (Finset.range N) fun n _ ↦
      div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _)) (IsDiscWeight.nonneg _)
  linarith

/-- If `∑' n, ((n + k).descFactorial k) ^ 2 / β (n + k)` diverges, then
`‖derivReproducingKernel β k z.2‖ → ∞` as `‖z‖ → 1⁻` on `Metric.ball (0 : ℂ) 1`. -/
theorem tendsto_norm_derivReproducingKernel_atTop (β : ℕ → ℝ) [IsDiscWeight β] (k : ℕ)
    (hnsum : ¬ Summable (fun n : ℕ ↦ ((n + k).descFactorial k : ℝ) ^ 2 / β (n + k))) :
    Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖derivReproducingKernel β k z.property‖)
      (Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖(z : ℂ)‖) (𝓝[<] (1 : ℝ))) atTop :=
  (Real.tendsto_sqrt_atTop.comp (tendsto_radial_derivKernel_tsum_atTop hnsum) |>.comp
    (tendsto_comap (f := fun z : Metric.ball (0 : ℂ) 1 ↦ ‖(z : ℂ)‖))).congr
    fun z ↦ (norm_derivReproducingKernel β k z.property).symm

/-- If `∑' n, ((n + k).descFactorial k) ^ 2 / β (n + k)` diverges, the normalized derivative
reproducing kernels `(‖K_z^{(k)}‖⁻¹ : ℂ) • K_z^{(k)}` converge weakly to `0` as `‖z‖ → 1⁻`. -/
theorem tendsto_inner_normalized_derivReproducingKernel_zero (β : ℕ → ℝ) [IsDiscWeight β] (k : ℕ)
    (hnsum : ¬ Summable (fun n : ℕ ↦ ((n + k).descFactorial k : ℝ) ^ 2 / β (n + k)))
    (f : WeightedHardySpace β) :
    Tendsto
      (fun z : Metric.ball (0 : ℂ) 1 ↦
        ⟪(‖derivReproducingKernel β k z.property‖⁻¹ : ℂ) • derivReproducingKernel β k z.property,
            f⟫_ℂ)
      (Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖(z : ℂ)‖) (𝓝[<] (1 : ℝ))) (𝓝 0) := by
  let L := Filter.comap (fun z : Metric.ball (0 : ℂ) 1 ↦ ‖(z : ℂ)‖) (𝓝[<] (1 : ℝ))
  let u : Metric.ball (0 : ℂ) 1 → WeightedHardySpace β := fun z ↦
    (‖derivReproducingKernel β k z.property‖⁻¹ : ℂ) • derivReproducingKernel β k z.property
  have hu_le : ∀ z : Metric.ball (0 : ℂ) 1, ‖u z‖ ≤ 1 := fun z ↦ by
    dsimp [u]; rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    by_cases h0 : ‖derivReproducingKernel β k z.property‖ = 0
    · simp [h0]
    · rw [inv_mul_cancel₀ h0]
  have hinv_zero : Tendsto (fun z : Metric.ball
      (0 : ℂ) 1 ↦ ‖derivReproducingKernel β k z.property‖⁻¹)
      L (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_norm_derivReproducingKernel_atTop β k hnsum)
  have hmono : ∀ m : ℕ, Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦ ⟪u z, monomial β m⟫_ℂ)
      L (𝓝 0) := fun m ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmaj : Tendsto
        (fun z : Metric.ball (0 : ℂ) 1 ↦
          ‖derivReproducingKernel β k z.property‖⁻¹ * (m.descFactorial k : ℝ)) L (𝓝 0) := by
      simpa using hinv_zero.mul_const (m.descFactorial k : ℝ)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun z ↦ ?_) hmaj
    dsimp [u]
    rw [inner_smul_left, map_inv₀, Complex.conj_ofReal, inner_derivReproducingKernel_left,
      iteratedDeriv_monomial_of_mem β k m z.property, norm_mul, norm_inv, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Complex.norm_natCast]
    have hpow : ‖(z : ℂ)‖ ^ (m - k) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp z.property).le
    calc
      ‖derivReproducingKernel β k z.property‖⁻¹ * ((m.descFactorial k : ℝ) * ‖(z : ℂ)‖ ^ (m - k))
          ≤ ‖derivReproducingKernel β k z.property‖⁻¹ * ((m.descFactorial k : ℝ) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
              (inv_nonneg.mpr (norm_nonneg _))
      _ = ‖derivReproducingKernel β k z.property‖⁻¹ * (m.descFactorial k : ℝ) := by ring
  have hspan : ∀ p ∈ Submodule.span ℂ (Set.range (monomial β)),
      Tendsto (fun z : Metric.ball (0 : ℂ) 1 ↦ ⟪u z, p⟫_ℂ) L (𝓝 0) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem _ hx => obtain ⟨m, rfl⟩ := hx; exact hmono m
    | zero => simp only [inner_zero_right]; exact tendsto_const_nhds
    | add x y _ _ hx hy => simp_rw [inner_add_right]; simpa using hx.add hy
    | smul c x _ hx => simp_rw [inner_smul_right]; simpa using hx.const_mul c
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨p, hp_mem, hp_dist⟩ :=
    Metric.mem_closure_iff.mp (dense_span_monomial β f) (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hp_dist
  filter_upwards [(Metric.tendsto_nhds.mp (hspan p hp_mem)) (ε / 2) (half_pos hε)] with z hz_p
  rw [dist_zero_right] at hz_p ⊢
  have hsplit : ⟪u z, f⟫_ℂ = ⟪u z, p⟫_ℂ + ⟪u z, f - p⟫_ℂ := by
    rw [← inner_add_right, add_sub_cancel]
  have hcs : ‖⟪u z, f - p⟫_ℂ‖ ≤ ‖f - p‖ :=
    (norm_inner_le_norm (u z) (f - p)).trans
      (by simpa using mul_le_mul_of_nonneg_right (hu_le z) (norm_nonneg (f - p)))
  calc
    ‖⟪u z, f⟫_ℂ‖ ≤ ‖⟪u z, p⟫_ℂ‖ + ‖⟪u z, f - p⟫_ℂ‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖⟪u z, p⟫_ℂ‖ + ‖f - p‖ := add_le_add le_rfl hcs
    _ < ε / 2 + ε / 2 := add_lt_add hz_p hp_dist
    _ = ε := add_halves ε

/-! ### Section 4: Circle Rotation Isometry and Classical `TauCeti.HardySpace` Identification -/

private def rotateRaw {β : ℕ → ℝ} (u : Circle) (f : WeightedHardySpace β) :
    WeightedHardySpace β where
  toFun z := f.toFun ((u : ℂ) * z)
  coeff n := (u : ℂ) ^ n * f.coeff n
  summable_norm_sq_mul := f.summable_norm_sq_mul.congr fun n ↦ by
    rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
  toFun_eq' z := by
    have hmem : (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 ↔ z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    rw [f.toFun_eq' ((u : ℂ) * z)]
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [indicator_of_mem (hmem.mpr hz), indicator_of_mem hz]
      exact tsum_congr fun n ↦ by rw [mul_pow]; ring
    · rw [indicator_of_notMem (mt hmem.mp hz), indicator_of_notMem hz]

/-- Unitary circle rotation operator `f ↦ (z ↦ f (u * z))` on `WeightedHardySpace β`. -/
def rotationIso (β : ℕ → ℝ) [IsDiscWeight β] (u : Circle) :
    WeightedHardySpace β ≃ₗᵢ[ℂ] WeightedHardySpace β where
  toFun f :=
    ⟨fun z ↦ f ((u : ℂ) * z), fun n ↦ (u : ℂ) ^ n * f.coeff n,
     by exact (rotateRaw u f).summable_norm_sq_mul, by exact (rotateRaw u f).toFun_eq'⟩
  map_add' f g := ext_coeff fun n ↦ by simp [coeff_add, mul_add]
  map_smul' c f := ext_coeff fun n ↦ by simp [coeff_smul, mul_left_comm]
  invFun f :=
    ⟨fun z ↦ f (((u⁻¹ : Circle) : ℂ) * z), fun n ↦ ((u⁻¹ : Circle) : ℂ) ^ n * f.coeff n,
     by exact (rotateRaw u⁻¹ f).summable_norm_sq_mul, by exact (rotateRaw u⁻¹ f).toFun_eq'⟩
  left_inv f := ext_coeff fun n ↦ by
    have hpow : ((u : ℂ) ^ n)⁻¹ * (u : ℂ) ^ n = 1 :=
      inv_mul_cancel₀ (pow_ne_zero n (Circle.coe_ne_zero u))
    change (((u⁻¹ : Circle) : ℂ) ^ n) * ((u : ℂ) ^ n * f.coeff n) = f.coeff n
    rw [Circle.coe_inv, inv_pow, ← mul_assoc, hpow, one_mul]
  right_inv f := ext_coeff fun n ↦ by
    have hpow : (u : ℂ) ^ n * ((u : ℂ) ^ n)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero n (Circle.coe_ne_zero u))
    change (u : ℂ) ^ n * ((((u⁻¹ : Circle) : ℂ) ^ n) * f.coeff n) = f.coeff n
    rw [Circle.coe_inv, inv_pow, ← mul_assoc, hpow, one_mul]
  norm_map' f := by
    rw [norm_eq_sqrt_tsum, norm_eq_sqrt_tsum]; congr 1
    refine tsum_congr fun n ↦ ?_
    change ‖(u : ℂ) ^ n * f.coeff n‖ ^ 2 * β n = ‖f.coeff n‖ ^ 2 * β n
    rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]

theorem rotationIso_def (β : ℕ → ℝ) [IsDiscWeight β] (u : Circle)
    (f : WeightedHardySpace β) : (rotationIso β u f : ℂ → ℂ) = fun z ↦ f ((u : ℂ) * z) := rfl

@[simp, grind =] theorem rotationIso_apply (β : ℕ → ℝ) [IsDiscWeight β] (u : Circle)
    (f : WeightedHardySpace β) (z : ℂ) : rotationIso β u f z = f ((u : ℂ) * z) := rfl

@[simp, grind =] theorem coeff_rotationIso (β : ℕ → ℝ) [IsDiscWeight β] (u : Circle)
    (f : WeightedHardySpace β) (n : ℕ) :
    (rotationIso β u f).coeff n = (u : ℂ) ^ n * f.coeff n := rfl

@[simp] theorem rotationIso_symm (β : ℕ → ℝ) [IsDiscWeight β] (u : Circle) :
    (rotationIso β u).symm = rotationIso β u⁻¹ := by
  ext f z hz; change f (((u⁻¹ : Circle) : ℂ) * z) = f (((u⁻¹ : Circle) : ℂ) * z); rfl

@[simp] theorem rotationIso_one (β : ℕ → ℝ) [IsDiscWeight β] :
    rotationIso β 1 = LinearIsometryEquiv.refl ℂ (WeightedHardySpace β) := by ext f z hz; simp

/-- Circle rotations compose as
`rotationIso β (u * v) = (rotationIso β v).trans (rotationIso β u)`. -/
theorem rotationIso_mul (β : ℕ → ℝ) [IsDiscWeight β] (u v : Circle) :
    rotationIso β (u * v) = (rotationIso β v).trans (rotationIso β u) := by
  ext f z hz; simp [mul_assoc, mul_left_comm (v : ℂ) (u : ℂ) z]

/-- Canonical linear isometric equivalence identifying the unweighted space
`WeightedHardySpace (fun _ ↦ 1)` with the boundary Hardy space `TauCeti.HardySpace`. -/
def hardySpaceIso : WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)) ≃ₗᵢ[ℂ] TauCeti.HardySpace :=
  (weightedEll2Iso (fun _ : ℕ ↦ (1 : ℝ))).trans TauCeti.hardyBasis.repr.symm

theorem hardySpaceIso_def :
    hardySpaceIso =
      (weightedEll2Iso (fun _ : ℕ ↦ (1 : ℝ))).trans TauCeti.hardyBasis.repr.symm := rfl

@[simp, grind =] theorem hardyBasis_repr_hardySpaceIso
    (f : WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))) (n : ℕ) :
    TauCeti.hardyBasis.repr (hardySpaceIso f) n = f.coeff n := by simp [hardySpaceIso]

@[simp, grind =] theorem fourierCoeff_hardySpaceIso
    (f : WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))) (n : ℕ) :
    AddCircle.fourierCoeff
      (hardySpaceIso f : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n =
        f.coeff n := by rw [← TauCeti.hardyBasis_repr, hardyBasis_repr_hardySpaceIso]

@[simp, grind =] theorem coeff_hardySpaceIso_symm (x : TauCeti.HardySpace) (n : ℕ) :
    (hardySpaceIso.symm x).coeff n =
      AddCircle.fourierCoeff (x : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n := by
  simp [hardySpaceIso, TauCeti.hardyBasis_repr]

@[simp, grind =] theorem diskFunction_hardySpaceIso_of_mem
    (f : WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (hardySpaceIso f).diskFunction z = f z := by
  rw [TauCeti.HardySpace.diskFunction_def, f.apply_of_mem hz]
  exact tsum_congr fun n ↦ by rw [fourierCoeff_hardySpaceIso]

@[simp, grind =] theorem hardySpaceIso_symm_apply_of_mem (x : TauCeti.HardySpace) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : hardySpaceIso.symm x z = x.diskFunction z := by
  rw [(hardySpaceIso.symm x).apply_of_mem hz, TauCeti.HardySpace.diskFunction_def]
  exact tsum_congr fun n ↦ by rw [coeff_hardySpaceIso_symm]

@[simp] theorem hardySpaceIso_monomial (n : ℕ) :
    hardySpaceIso (monomial (fun _ : ℕ ↦ (1 : ℝ)) n) = TauCeti.hardyBasis n := by
  apply TauCeti.hardyBasis.repr.injective; ext m
  rw [hardyBasis_repr_hardySpaceIso, TauCeti.hardyBasis.repr_self, lp.single_apply, coeff_monomial]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn]

end WeightedHardySpace

/-! ### Section 5: Reproducing-Kernel Growth Characterizations -/

/-- A disc weight `β` has polynomial decay iff `‖reproducingKernel β hz‖` grows at most
polynomially in `(1 - ‖z‖)⁻¹` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasPolynomialDecay_iff_norm_reproducingKernel_le {β : ℕ → ℝ} [IsDiscWeight β] :
    HasPolynomialDecay β ↔
      ∃ C > (0 : ℝ), ∃ s > (0 : ℝ), ∀ (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1),
        ‖WeightedHardySpace.reproducingKernel β hz‖ ≤ C / (1 - ‖z‖) ^ s := by
  rw [hasPolynomialDecay_iff_kernel_tsum_le]
  refine ⟨fun ⟨C, hC, s, hs, h⟩ ↦ ⟨C, hC, s, hs, fun z hz ↦ ?_⟩,
    fun ⟨C, hC, s, hs, h⟩ ↦ ⟨C, hC, s, hs, fun r hr ↦ ?_⟩⟩
  · rw [WeightedHardySpace.norm_reproducingKernel]
    exact h ‖z‖ ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
  · have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1]; exact hr.2
    have hbound := h (r : ℂ) hz
    rwa [WeightedHardySpace.norm_reproducingKernel, Complex.norm_real,
      Real.norm_of_nonneg hr.1] at hbound

/-- For any slowly oscillating disc weight `β`, there exists a monotone nonnegative `h : ℝ → ℝ`
such that `‖reproducingKernel β hz‖ / ‖reproducingKernel β hw‖ ≤ h ((1 - ‖w‖) / (1 - ‖z‖))` for all
`z, w ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsSlowlyOscillating.exists_monotone_norm_reproducingKernel_div_le {β : ℕ → ℝ}
    [IsDiscWeight β] (hβ : IsSlowlyOscillating β) :
    ∃ h : ℝ → ℝ, Monotone h ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ h t) ∧
      ∀ (z w : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1),
        ‖WeightedHardySpace.reproducingKernel β hz‖ /
          ‖WeightedHardySpace.reproducingKernel β hw‖ ≤ h ((1 - ‖w‖) / (1 - ‖z‖)) := by
  obtain ⟨h, hmono, hnn, hbound⟩ := hβ.exists_monotone_kernel_ratio_bound
  refine ⟨h, hmono, hnn, fun z w hz hw ↦ ?_⟩
  rw [WeightedHardySpace.norm_reproducingKernel β hz,
    WeightedHardySpace.norm_reproducingKernel β hw]
  exact hbound ‖z‖ ‖w‖ ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
    ⟨norm_nonneg w, mem_ball_zero_iff.mp hw⟩

end Complex
