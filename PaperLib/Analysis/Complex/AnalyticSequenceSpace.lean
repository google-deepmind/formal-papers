/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.LpOrthogonality
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Analytic Sequence Spaces on the Unit Disc

This module develops the theory of analytic sequence spaces $\ell^p_A$
(`Complex.AnalyticEllpSpace p` for `p : ℝ≥0∞`) on the open unit disc `Metric.ball (0 : ℂ) 1`.
Elements are represented simultaneously as holomorphic functions `z ↦ ∑' n, coeff n * z ^ n` on
`Metric.ball (0 : ℂ) 1` (normalized to `0` outside) and via Taylor coefficient sequences
`coeff : ℕ → ℂ` satisfying `Memℓp coeff p`.

## Main declarations

* `Complex.AnalyticEllpSpace`: the analytic sequence space $\ell^p_A$ with `FunLike` coercion,
  extensionality (`ext`, `ext_coeff`), constructors (`ofCoeff`, `ofHolomorphicOn`), and
  holomorphy (`hasFPowerSeriesOnBall`, `analyticOnNhd`, `differentiableOn`, `continuousOn`).
* `Complex.AnalyticEllpSpace.toLp`, `Complex.AnalyticEllpSpace.monomial`,
  `Complex.AnalyticEllpSpace.hasSum_coeff_smul_monomial`,
  `Complex.AnalyticEllpSpace.dense_span_monomial`: Banach-space structure under `[Fact (1 ≤ p)]`,
  isometric equivalence with `lp (fun _ : ℕ ↦ ℂ) p`, monomials, and span density for `p ≠ ∞`.
* `Complex.AnalyticEllpSpace.coeffCLM`, `Complex.AnalyticEllpSpace.evalCLM`,
  `Complex.AnalyticEllpSpace.norm_apply_le_holder`: bounded coefficient and point-evaluation
  functionals together with the sharp Hölder pointwise bound.
* `Complex.AnalyticEllpSpace.inclusionCLM`,
  `Complex.AnalyticEllpSpace.norm_lt_norm_of_exponent_lt`,
  `Complex.AnalyticEllpSpace.norm_eq_norm_of_exponent_lt_iff_monomial`,
  `Complex.AnalyticEllpSpace.conjPowMap`, `Complex.AnalyticEllpSpace.isBirkhoffOrthogonal_iff`,
  `Complex.AnalyticEllpSpace.dualEquiv`: exponent inclusions, strict decay, Birkhoff--James
  orthogonality criterion, isometric duality, and sharpness/asymmetry witnesses.

## References

* Raymond Cheng, Christopher Felder, *On the geometry of the multiplier space of $\ell_A^p$*,
  arXiv:2111.02558 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### Section 1: Analytic Sequence Space, Holomorphy, and Constructors -/

/-- The analytic sequence space $\ell^p_A$ on `Metric.ball (0 : ℂ) 1`, consisting of
holomorphic functions `z ↦ ∑' n, coeff n * z ^ n` on the open unit disc (normalized to `0`
outside `Metric.ball (0 : ℂ) 1`) whose Taylor coefficients satisfy `Memℓp coeff p`. -/
structure AnalyticEllpSpace (p : ℝ≥0∞) where
  /-- The underlying function `ℂ → ℂ`, normalized to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → ℂ
  /-- The Taylor coefficient sequence `(a_n)_{n ≥ 0}` on `Metric.ball (0 : ℂ) 1`. -/
  coeff : ℕ → ℂ
  /-- Membership of Taylor coefficients in $\ell^p(\mathbb{N}, \mathbb{C})$. -/
  memℓp_coeff : Memℓp coeff p
  /-- Pointwise Taylor-series evaluation on `Metric.ball (0 : ℂ) 1` and `0` outside. -/
  toFun_eq' : ∀ z : ℂ,
    toFun z = (Metric.ball (0 : ℂ) 1).indicator (fun w ↦ ∑' n : ℕ, coeff n * w ^ n) z

namespace AnalyticEllpSpace

/-- Two elements of `AnalyticEllpSpace p` are equal if their Taylor coefficients agree. -/
theorem ext_coeff {p : ℝ≥0∞} {f g : AnalyticEllpSpace p}
    (h : ∀ n : ℕ, f.coeff n = g.coeff n) : f = g := by
  cases f with | mk tf cf hmf htf =>
  cases g with | mk tg cg hmg htg =>
  have hc : cf = cg := funext h
  subst hc
  have ht : tf = tg := funext fun z ↦ (htf z).trans (htg z).symm
  subst ht
  rfl

private lemma coeff_injective (p : ℝ≥0∞) :
    Function.Injective (coeff (p := p)) := fun _ _ h ↦ ext_coeff (congrFun h)

private lemma summable_norm_mul_pow_of_memℓp {p : ℝ≥0∞} {a : ℕ → ℂ} (ha : Memℓp a p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) := by
  obtain ⟨C, hC⟩ := (ha.of_exponent_ge le_top).bddAbove
  have hgeom : Summable (fun n : ℕ ↦ C * ‖z‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg z) (mem_ball_zero_iff.mp hz)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC ⟨n, rfl⟩) (pow_nonneg (norm_nonneg z) n)

private lemma summable_mul_pow_of_memℓp {p : ℝ≥0∞} {a : ℕ → ℂ} (ha : Memℓp a p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ a n * z ^ n) :=
  (summable_norm_mul_pow_of_memℓp ha hz).of_norm

private lemma one_le_radius_ofScalars {p : ℝ≥0∞} {a : ℕ → ℂ} (ha : Memℓp a p) :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hz : ((r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
    exact_mod_cast hr
  refine FormalMultilinearSeries.le_radius_of_summable_norm _
    ((summable_norm_mul_pow_of_memℓp ha hz).congr fun n ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg,
    FormalMultilinearSeries.ofScalars_norm]

private lemma hasFPowerSeriesOnBall_toFun {p : ℝ≥0∞} (f : AnalyticEllpSpace p) :
    HasFPowerSeriesOnBall f.toFun (FormalMultilinearSeries.ofScalars ℂ f.coeff) 0 1 := by
  have hrad := one_le_radius_ofScalars f.memℓp_coeff
  refine (((FormalMultilinearSeries.ofScalars ℂ f.coeff).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr fun z hz ↦ ?_
  have hzb : z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [← ENNReal.coe_one, Metric.eball_coe] using hz
  rw [f.toFun_eq' z, indicator_of_mem hzb, FormalMultilinearSeries.sum]
  exact tsum_congr fun n ↦ by simp; ring

private lemma coeff_eq_iteratedDeriv_toFun {p : ℝ≥0∞} (f : AnalyticEllpSpace p) (n : ℕ) :
    f.coeff n = iteratedDeriv n f.toFun 0 / (n.factorial : ℂ) := by
  have hfact := (hasFPowerSeriesOnBall_toFun f).factorial_smul (1 : ℂ) n
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hfact
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_comm, hfact]

/-- `FunLike` coercion of `AnalyticEllpSpace p` to functions `ℂ → ℂ`. -/
instance instFunLike {p : ℝ≥0∞} : FunLike (AnalyticEllpSpace p) ℂ ℂ where
  coe f := f.toFun
  coe_injective f g h := ext_coeff fun n ↦ by
    rw [coeff_eq_iteratedDeriv_toFun f n, coeff_eq_iteratedDeriv_toFun g n,
      show f.toFun = g.toFun from h]

theorem coe_def {p : ℝ≥0∞} (f : AnalyticEllpSpace p) (z : ℂ) :
    f z = (Metric.ball (0 : ℂ) 1).indicator (fun w ↦ ∑' n : ℕ, f.coeff n * w ^ n) z :=
  f.toFun_eq' z

theorem apply_of_mem {p : ℝ≥0∞} (f : AnalyticEllpSpace p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : f z = ∑' n : ℕ, f.coeff n * z ^ n := by
  rw [f.coe_def z, indicator_of_mem hz]

theorem eq_zero_of_notMem {p : ℝ≥0∞} (f : AnalyticEllpSpace p) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : f z = 0 := by
  rw [f.coe_def z, indicator_of_notMem hz]

/-- Pointwise power series summability on the open unit disc for `f : AnalyticEllpSpace p`. -/
theorem hasSum_coeff_mul_pow {p : ℝ≥0∞} (f : AnalyticEllpSpace p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : HasSum (fun n : ℕ ↦ f.coeff n * z ^ n) (f z) := by
  rw [f.apply_of_mem hz]; exact (summable_mul_pow_of_memℓp f.memℓp_coeff hz).hasSum

@[ext] theorem ext {p : ℝ≥0∞} {f g : AnalyticEllpSpace p}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = g z) : f = g :=
  DFunLike.ext f g fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · exact h z hz
    · rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

/-- Every element of `AnalyticEllpSpace p` has a convergent Taylor series at `0` of radius `1`. -/
theorem hasFPowerSeriesOnBall {p : ℝ≥0∞} (f : AnalyticEllpSpace p) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ f.coeff) 0 1 :=
  hasFPowerSeriesOnBall_toFun f

/-- Every element of `AnalyticEllpSpace p` is analytic on the open unit disc. -/
theorem analyticOnNhd {p : ℝ≥0∞} (f : AnalyticEllpSpace p) :
    AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
  simpa using f.hasFPowerSeriesOnBall.analyticAt_of_mem
    (y := z) (by simpa [← ENNReal.coe_one, Metric.eball_coe] using hz)

/-- Every element of `AnalyticEllpSpace p` is complex-differentiable on the open unit disc. -/
theorem differentiableOn {p : ℝ≥0∞} (f : AnalyticEllpSpace p) :
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := f.analyticOnNhd.differentiableOn

/-- Every element of `AnalyticEllpSpace p` is continuous on the open unit disc. -/
theorem continuousOn {p : ℝ≥0∞} (f : AnalyticEllpSpace p) :
    ContinuousOn f (Metric.ball (0 : ℂ) 1) := f.differentiableOn.continuousOn

/-- Taylor coefficient recovery via iterated complex derivatives at `0`. -/
theorem coeff_eq_iteratedDeriv {p : ℝ≥0∞} (f : AnalyticEllpSpace p) (n : ℕ) :
    f.coeff n = iteratedDeriv n f 0 / (n.factorial : ℂ) := coeff_eq_iteratedDeriv_toFun f n

@[simp, grind =] theorem apply_zero {p : ℝ≥0∞} (f : AnalyticEllpSpace p) : f 0 = f.coeff 0 := by
  rw [f.apply_of_mem (mem_ball_self zero_lt_one),
    tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn], pow_zero, mul_one]

/-- Construct an element of `AnalyticEllpSpace p` from a Taylor coefficient sequence `a`
satisfying `Memℓp a p`. -/
def ofCoeff {p : ℝ≥0∞} (a : ℕ → ℂ) (ha : Memℓp a p) : AnalyticEllpSpace p :=
  ⟨(Metric.ball (0 : ℂ) 1).indicator (fun w ↦ ∑' n : ℕ, a n * w ^ n), a, ha, fun _ ↦ rfl⟩

theorem ofCoeff_def {p : ℝ≥0∞} (a : ℕ → ℂ) (ha : Memℓp a p) (z : ℂ) :
    ofCoeff a ha z = (Metric.ball (0 : ℂ) 1).indicator (fun w ↦ ∑' n : ℕ, a n * w ^ n) z := by
  rfl

@[simp, grind =] theorem coeff_ofCoeff {p : ℝ≥0∞} (a : ℕ → ℂ) (ha : Memℓp a p) (n : ℕ) :
    (ofCoeff a ha).coeff n = a n := by rfl

@[simp, grind =] theorem ofCoeff_apply_of_mem {p : ℝ≥0∞} (a : ℕ → ℂ) (ha : Memℓp a p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ofCoeff a ha z = ∑' n : ℕ, a n * z ^ n := by
  rw [ofCoeff_def, indicator_of_mem hz]

@[simp, grind =] theorem ofCoeff_apply_of_notMem {p : ℝ≥0∞} (a : ℕ → ℂ) (ha : Memℓp a p)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) : ofCoeff a ha z = 0 := by
  rw [ofCoeff_def, indicator_of_notMem hz]

/-- Construct an element of `AnalyticEllpSpace p` from a holomorphic function `g` on
`Metric.ball (0 : ℂ) 1` whose Taylor coefficients at `0` satisfy `Memℓp _ p`. -/
def ofHolomorphicOn {p : ℝ≥0∞} (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hmem : Memℓp (fun n : ℕ ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)) p) :
    AnalyticEllpSpace p where
  toFun := (Metric.ball (0 : ℂ) 1).indicator g
  coeff n := iteratedDeriv n g 0 / (n.factorial : ℂ)
  memℓp_coeff := hmem
  toFun_eq' z := by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [indicator_of_mem hz, indicator_of_mem hz,
        ← Complex.taylorSeries_eq_on_ball' (c := 0) (r := 1) hz hg]
      exact tsum_congr fun n ↦ by rw [sub_zero, div_eq_inv_mul]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]

theorem ofHolomorphicOn_def {p : ℝ≥0∞} (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hmem : Memℓp (fun n : ℕ ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)) p) (z : ℂ) :
    ofHolomorphicOn g hg hmem z = (Metric.ball (0 : ℂ) 1).indicator g z := by rfl

@[simp, grind =] theorem coeff_ofHolomorphicOn {p : ℝ≥0∞} (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hmem : Memℓp (fun n : ℕ ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)) p) (n : ℕ) :
    (ofHolomorphicOn g hg hmem).coeff n = iteratedDeriv n g 0 / (n.factorial : ℂ) := by rfl

@[simp, grind =] theorem ofHolomorphicOn_apply_of_mem {p : ℝ≥0∞} (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hmem : Memℓp (fun n : ℕ ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)) p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ofHolomorphicOn g hg hmem z = g z := by rw [ofHolomorphicOn_def, indicator_of_mem hz]

@[simp, grind =] theorem ofHolomorphicOn_apply_of_notMem {p : ℝ≥0∞} (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hmem : Memℓp (fun n : ℕ ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)) p)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    ofHolomorphicOn g hg hmem z = 0 := by rw [ofHolomorphicOn_def, indicator_of_notMem hz]

/-! ### Section 2: Algebraic Structure, Banach Space Structure, and `lp` Isometry -/

/-- Zero element of `AnalyticEllpSpace p`. -/
instance instZero {p : ℝ≥0∞} : Zero (AnalyticEllpSpace p) where
  zero := ⟨0, 0, zero_memℓp, fun z ↦ by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1 <;>
      simp [hz, indicator_of_mem, indicator_of_notMem]⟩

/-- Pointwise addition on `AnalyticEllpSpace p`. -/
instance instAdd {p : ℝ≥0∞} : Add (AnalyticEllpSpace p) where
  add f g := ⟨f.toFun + g.toFun, f.coeff + g.coeff, f.memℓp_coeff.add g.memℓp_coeff,
    fun z ↦ by
      simp only [Pi.add_apply, f.toFun_eq' z, g.toFun_eq' z]
      by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
      · rw [indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem hz,
          ← (summable_mul_pow_of_memℓp f.memℓp_coeff hz).tsum_add
            (summable_mul_pow_of_memℓp g.memℓp_coeff hz)]
        exact tsum_congr fun n ↦ (add_mul _ _ _).symm
      · simp [indicator_of_notMem hz]⟩

/-- Pointwise negation on `AnalyticEllpSpace p`. -/
instance instNeg {p : ℝ≥0∞} : Neg (AnalyticEllpSpace p) where
  neg f := ⟨-f.toFun, -f.coeff, f.memℓp_coeff.neg, fun z ↦ by
    simp only [Pi.neg_apply, f.toFun_eq' z]
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · simp [indicator_of_mem hz, neg_mul, tsum_neg]
    · simp [indicator_of_notMem hz]⟩

/-- Pointwise subtraction on `AnalyticEllpSpace p`. -/
instance instSub {p : ℝ≥0∞} : Sub (AnalyticEllpSpace p) where
  sub f g := ⟨f.toFun - g.toFun, f.coeff - g.coeff, f.memℓp_coeff.sub g.memℓp_coeff,
    fun z ↦ by
      simp only [Pi.sub_apply, f.toFun_eq' z, g.toFun_eq' z]
      by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
      · rw [indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem hz,
          ← (summable_mul_pow_of_memℓp f.memℓp_coeff hz).tsum_sub
            (summable_mul_pow_of_memℓp g.memℓp_coeff hz)]
        exact tsum_congr fun n ↦ (sub_mul _ _ _).symm
      · simp [indicator_of_notMem hz]⟩

/-- Scalar multiplication by `ℂ` on `AnalyticEllpSpace p`. -/
instance instSMulComplex {p : ℝ≥0∞} : SMul ℂ (AnalyticEllpSpace p) where
  smul c f := ⟨c • f.toFun, c • f.coeff, f.memℓp_coeff.const_smul c, fun z ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, f.toFun_eq' z]
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [indicator_of_mem hz, indicator_of_mem hz, ← tsum_mul_left]
      exact tsum_congr fun n ↦ (mul_assoc c (f.coeff n) (z ^ n)).symm
    · simp [indicator_of_notMem hz]⟩

/-- Scalar multiplication by `ℝ` on `AnalyticEllpSpace p`. -/
instance instSMulReal {p : ℝ≥0∞} : SMul ℝ (AnalyticEllpSpace p) where smul r f := (r : ℂ) • f

/-- Scalar multiplication by `ℕ` on `AnalyticEllpSpace p`. -/
instance instSMulNat {p : ℝ≥0∞} : SMul ℕ (AnalyticEllpSpace p) where smul n f := (n : ℂ) • f

/-- Scalar multiplication by `ℤ` on `AnalyticEllpSpace p`. -/
instance instSMulInt {p : ℝ≥0∞} : SMul ℤ (AnalyticEllpSpace p) where smul k f := (k : ℂ) • f

@[simp, grind =] theorem zero_apply {p : ℝ≥0∞} (z : ℂ) : (0 : AnalyticEllpSpace p) z = 0 := by rfl

@[simp, grind =] theorem add_apply {p : ℝ≥0∞} (f g : AnalyticEllpSpace p) (z : ℂ) :
    (f + g) z = f z + g z := by rfl

@[simp, grind =] theorem neg_apply {p : ℝ≥0∞} (f : AnalyticEllpSpace p) (z : ℂ) :
    (-f) z = -f z := by rfl

@[simp, grind =] theorem sub_apply {p : ℝ≥0∞} (f g : AnalyticEllpSpace p) (z : ℂ) :
    (f - g) z = f z - g z := by rfl

@[simp, grind =] theorem smul_apply {p : ℝ≥0∞} (c : ℂ) (f : AnalyticEllpSpace p) (z : ℂ) :
    (c • f) z = c * f z := by rfl

@[simp, grind =] theorem real_smul_apply {p : ℝ≥0∞} (r : ℝ) (f : AnalyticEllpSpace p) (z : ℂ) :
    (r • f) z = (r : ℂ) * f z := by rfl

@[simp, grind =] theorem coeff_zero {p : ℝ≥0∞} (n : ℕ) :
    (0 : AnalyticEllpSpace p).coeff n = 0 := by rfl

@[simp, grind =] theorem coeff_add {p : ℝ≥0∞} (f g : AnalyticEllpSpace p) (n : ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n := by rfl

@[simp, grind =] theorem coeff_neg {p : ℝ≥0∞} (f : AnalyticEllpSpace p) (n : ℕ) :
    (-f).coeff n = -f.coeff n := by rfl

@[simp, grind =] theorem coeff_sub {p : ℝ≥0∞} (f g : AnalyticEllpSpace p) (n : ℕ) :
    (f - g).coeff n = f.coeff n - g.coeff n := by rfl

@[simp, grind =] theorem coeff_smul {p : ℝ≥0∞} (c : ℂ) (f : AnalyticEllpSpace p) (n : ℕ) :
    (c • f).coeff n = c * f.coeff n := by rfl

@[simp, grind =] theorem coeff_real_smul {p : ℝ≥0∞} (r : ℝ) (f : AnalyticEllpSpace p) (n : ℕ) :
    (r • f).coeff n = (r : ℂ) * f.coeff n := by rfl

/-- Additive commutative group structure on `AnalyticEllpSpace p`. -/
instance instAddCommGroup {p : ℝ≥0∞} : AddCommGroup (AnalyticEllpSpace p) :=
  Function.Injective.addCommGroup coeff (by exact coeff_injective p)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f n ↦ funext fun m ↦ (nsmul_eq_mul n (f.coeff m)).symm)
    (fun f k ↦ funext fun m ↦ (zsmul_eq_mul (f.coeff m) k).symm)

/-- Complex vector space structure on `AnalyticEllpSpace p`. -/
instance instModule {p : ℝ≥0∞} : Module ℂ (AnalyticEllpSpace p) :=
  Function.Injective.module ℂ ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩
    (by exact coeff_injective p) (fun _ _ ↦ rfl)

/-- Real vector space structure on `AnalyticEllpSpace p`. -/
instance instModuleReal {p : ℝ≥0∞} : Module ℝ (AnalyticEllpSpace p) :=
  Function.Injective.module ℝ ⟨⟨coeff, rfl⟩, fun _ _ ↦ rfl⟩
    (by exact coeff_injective p) (fun _ _ ↦ funext fun _ ↦ by simp [Complex.real_smul])

/-- Scalar tower `ℝ → ℂ → AnalyticEllpSpace p`. -/
instance instIsScalarTower {p : ℝ≥0∞} : IsScalarTower ℝ ℂ (AnalyticEllpSpace p) where
  smul_assoc r c f := ext_coeff fun n ↦ by simp [coeff_smul, coeff_real_smul, mul_assoc]

/-- Norm `‖f‖ = ‖(⟨f.coeff, f.memℓp_coeff⟩ : lp (fun _ : ℕ ↦ ℂ) p)‖`. -/
instance instNorm {p : ℝ≥0∞} : Norm (AnalyticEllpSpace p) where
  norm f := ‖(⟨f.coeff, f.memℓp_coeff⟩ : lp (fun _ : ℕ ↦ ℂ) p)‖

theorem norm_def {p : ℝ≥0∞} (f : AnalyticEllpSpace p) :
    ‖f‖ = ‖(⟨f.coeff, f.memℓp_coeff⟩ : lp (fun _ : ℕ ↦ ℂ) p)‖ := by rfl

section Banach

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Diamond-free `NormedAddCommGroup` on `AnalyticEllpSpace p` for `1 ≤ p`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (AnalyticEllpSpace p) where
  toAddCommGroup := instAddCommGroup
  toNorm := instNorm
  dist f g := dist (⟨f.coeff, f.memℓp_coeff⟩ : lp (fun _ : ℕ ↦ ℂ) p) ⟨g.coeff, g.memℓp_coeff⟩
  edist f g := edist (⟨f.coeff, f.memℓp_coeff⟩ : lp (fun _ : ℕ ↦ ℂ) p) ⟨g.coeff, g.memℓp_coeff⟩
  dist_self f := dist_self _
  dist_comm f g := dist_comm _ _
  dist_triangle f g h := dist_triangle _ _ _
  edist_dist f g := edist_dist _ _
  eq_of_dist_eq_zero h := ext_coeff fun n ↦
    congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) p ↦ x n) (eq_of_dist_eq_zero h)
  dist_eq f g := by
    change dist (⟨f.coeff, f.memℓp_coeff⟩ : lp (fun _ : ℕ ↦ ℂ) p) ⟨g.coeff, g.memℓp_coeff⟩ =
      ‖(⟨(-f + g).coeff, (-f + g).memℓp_coeff⟩ : lp (fun _ : ℕ ↦ ℂ) p)‖
    exact dist_eq_norm_neg_add (⟨f.coeff, f.memℓp_coeff⟩ : lp (fun _ : ℕ ↦ ℂ) p)
      ⟨g.coeff, g.memℓp_coeff⟩

/-- Diamond-free `NormedSpace ℂ` on `AnalyticEllpSpace p` for `1 ≤ p`. -/
instance instNormedSpace : NormedSpace ℂ (AnalyticEllpSpace p) where
  toModule := instModule
  norm_smul_le c f := by
    change ‖c • (⟨f.coeff, f.memℓp_coeff⟩ : lp (fun _ : ℕ ↦ ℂ) p)‖ ≤
      ‖c‖ * ‖(⟨f.coeff, f.memℓp_coeff⟩ : lp (fun _ : ℕ ↦ ℂ) p)‖
    exact norm_smul_le c (⟨f.coeff, f.memℓp_coeff⟩ : lp (fun _ : ℕ ↦ ℂ) p)

/-- Normed real vector space structure on `AnalyticEllpSpace p` for `1 ≤ p`. -/
instance instNormedSpaceReal : NormedSpace ℝ (AnalyticEllpSpace p) :=
  NormedSpace.restrictScalars ℝ ℂ (AnalyticEllpSpace p)

/-- Canonical linear isometric equivalence `AnalyticEllpSpace p ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) p`.
-/
def toLp : AnalyticEllpSpace p ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) p where
  toFun f := ⟨f.coeff, f.memℓp_coeff⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ofCoeff x (lp.memℓp x)
  left_inv _ := ext_coeff fun _ ↦ rfl
  right_inv _ := rfl
  norm_map' _ := rfl

theorem toLp_def (f : AnalyticEllpSpace p) : (toLp (p := p) f : ℕ → ℂ) = f.coeff := by rfl

@[simp, grind =] theorem toLp_apply (f : AnalyticEllpSpace p) (n : ℕ) :
    toLp f n = f.coeff n := by rfl

@[simp, grind =] theorem coeff_toLp_symm (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    ((toLp (p := p)).symm x).coeff n = x n := by rfl

theorem toLp_symm_apply_of_mem (x : lp (fun _ : ℕ ↦ ℂ) p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (toLp (p := p)).symm x z = ∑' n : ℕ, x n * z ^ n := by
  rw [((toLp (p := p)).symm x).apply_of_mem hz]
  exact tsum_congr fun n ↦ by rw [coeff_toLp_symm]

/-- `AnalyticEllpSpace p` is a Banach space for `1 ≤ p`. -/
instance instCompleteSpace : CompleteSpace (AnalyticEllpSpace p) :=
  (toLp (p := p)).toIsometryEquiv.completeSpace

private lemma toReal_pos_of_ne_top (hp : p ≠ ∞) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp

/-- `p`-th power of the norm equals the `tsum` of `‖f.coeff n‖ ^ p.toReal` when `p ≠ ∞`. -/
theorem norm_rpow_eq_tsum (hp : p ≠ ∞) (f : AnalyticEllpSpace p) :
    ‖f‖ ^ p.toReal = ∑' n : ℕ, ‖f.coeff n‖ ^ p.toReal := by
  rw [← (toLp (p := p)).norm_map f, lp.norm_rpow_eq_tsum (toReal_pos_of_ne_top hp)]
  simp_rw [toLp_apply]

/-- Norm formula in terms of Taylor coefficients for `1 ≤ p < ∞`. -/
theorem norm_eq_rpow_tsum (hp : p ≠ ∞) (f : AnalyticEllpSpace p) :
    ‖f‖ = (∑' n : ℕ, ‖f.coeff n‖ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [← (toLp (p := p)).norm_map f, lp.norm_eq_tsum_rpow (toReal_pos_of_ne_top hp)]
  simp_rw [toLp_apply]

/-- `HasSum` norm identity for Taylor coefficients when `1 ≤ p < ∞`. -/
theorem hasSum_norm (hp : p ≠ ∞) (f : AnalyticEllpSpace p) :
    HasSum (fun n : ℕ ↦ ‖f.coeff n‖ ^ p.toReal) (‖f‖ ^ p.toReal) := by
  rw [← (toLp (p := p)).norm_map f]
  exact (lp.hasSum_norm (toReal_pos_of_ne_top hp) (toLp f)).congr_fun fun n ↦ by rw [toLp_apply]

/-- Every Taylor coefficient norm is bounded by `‖f‖`. -/
theorem norm_coeff_le (f : AnalyticEllpSpace p) (n : ℕ) : ‖f.coeff n‖ ≤ ‖f‖ := by
  rw [← (toLp (p := p)).norm_map f, ← toLp_apply f n]
  exact lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' (toLp f) n

/-- Norm on `AnalyticEllpSpace ∞` equals the supremum of coefficient norms. -/
theorem norm_eq_ciSup_coeff (f : AnalyticEllpSpace ∞) : ‖f‖ = ⨆ n : ℕ, ‖f.coeff n‖ := by
  rw [← (toLp (p := ∞)).norm_map f, lp.norm_eq_ciSup]
  simp_rw [toLp_apply]

end Banach

/-! ### Section 3: Monomials and Bounded Linear Functionals -/

section MonomialsAndFunctionals

/-- The analytic monomial `z ↦ z ^ n` in `AnalyticEllpSpace p`. -/
def monomial (p : ℝ≥0∞) (n : ℕ) : AnalyticEllpSpace p where
  toFun := (Metric.ball (0 : ℂ) 1).indicator (fun z ↦ z ^ n)
  coeff m := if m = n then 1 else 0
  memℓp_coeff := by
    refine (memℓp_zero ((Set.finite_singleton n).subset fun m hm ↦ ?_)).of_exponent_ge zero_le
    simp only [Set.mem_singleton_iff, Ne, Set.mem_ofPred_eq] at hm ⊢
    by_contra hmn
    exact hm (ite_eq_right_iff.mpr fun h ↦ absurd h hmn)
  toFun_eq' z := by
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [indicator_of_mem hz, indicator_of_mem hz, tsum_eq_single n fun m hm ↦ by simp [hm]]
      simp
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]

theorem monomial_def (p : ℝ≥0∞) (n : ℕ) (z : ℂ) :
    monomial p n z = (Metric.ball (0 : ℂ) 1).indicator (fun w ↦ w ^ n) z := by rfl

@[simp, grind =] theorem coeff_monomial (p : ℝ≥0∞) (n m : ℕ) :
    (monomial p n).coeff m = if m = n then 1 else 0 := by rfl

@[simp, grind =] theorem monomial_apply_of_mem (p : ℝ≥0∞) (n : ℕ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : monomial p n z = z ^ n := by
  rw [monomial_def, indicator_of_mem hz]

@[simp, grind =] theorem monomial_apply_of_notMem (p : ℝ≥0∞) (n : ℕ) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : monomial p n z = 0 := by
  rw [monomial_def, indicator_of_notMem hz]

section MonomialNormed

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

@[simp, grind =] theorem toLp_monomial (n : ℕ) :
    toLp (monomial p n) = lp.single p n (1 : ℂ) := by
  ext m; simp [lp.single_apply, Pi.single_apply]

@[simp, grind =] theorem norm_monomial (n : ℕ) : ‖monomial p n‖ = 1 := by
  rw [← (toLp (p := p)).norm_map, toLp_monomial,
    lp.norm_single (zero_lt_one.trans_le Fact.out), norm_one]

@[simp] theorem monomial_ne_zero (n : ℕ) : monomial p n ≠ 0 := by
  rw [← norm_pos_iff, norm_monomial]; exact zero_lt_one

/-- `AnalyticEllpSpace p` is nontrivial for `1 ≤ p`. -/
instance instNontrivial : Nontrivial (AnalyticEllpSpace p) :=
  ⟨⟨monomial p 0, 0, monomial_ne_zero 0⟩⟩

/-- For `1 ≤ p < ∞`, every `f` equals `∑' n, f.coeff n • monomial p n` in norm. -/
theorem hasSum_coeff_smul_monomial (hp : p ≠ ∞) (f : AnalyticEllpSpace p) :
    HasSum (fun n : ℕ ↦ f.coeff n • monomial p n) f := by
  have h := (lp.hasSum_single hp (toLp f)).map (toLp (p := p)).symm
    (toLp (p := p)).symm.continuous
  rw [(toLp (p := p)).symm_apply_apply f] at h
  refine h.congr_fun fun n ↦ (toLp (p := p)).injective ?_
  ext m
  simp [Function.comp_apply, lp.single_apply, Pi.single_apply]

end MonomialNormed

/-- For `1 ≤ p < ∞`, the complex span of `monomial p` is dense in `AnalyticEllpSpace p`. -/
theorem dense_span_monomial (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dense (Submodule.span ℂ (Set.range (monomial p)) : Set (AnalyticEllpSpace p)) :=
  fun f ↦ mem_closure_of_tendsto (hasSum_coeff_smul_monomial hp f)
    (Filter.Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n)))

/-- Continuous linear functional `f ↦ f.coeff n` extracting the `n`-th Taylor coefficient. -/
def coeffCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : AnalyticEllpSpace p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.coeff n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by change ‖f.coeff n‖ ≤ 1 * ‖f‖; rw [one_mul]; exact norm_coeff_le f n)

theorem coeffCLM_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    (coeffCLM p n : AnalyticEllpSpace p → ℂ) = fun f ↦ f.coeff n := by rfl

@[simp, grind =] theorem coeffCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ)
    (f : AnalyticEllpSpace p) : coeffCLM p n f = f.coeff n := by rfl

@[simp, grind =] theorem norm_coeffCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    ‖coeffCLM p n‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have hle := (coeffCLM p n).le_opNorm (monomial p n)
  simpa using hle

/-- Continuous point-evaluation functional `f ↦ f z` at `z ∈ Metric.ball (0 : ℂ) 1`. -/
def evalCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticEllpSpace p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f z
      map_add' := fun f g ↦ add_apply f g z
      map_smul' := fun c f ↦ smul_apply c f z }
    (1 - ‖z‖)⁻¹
    fun f ↦ by
      have hgeom : Summable (fun n : ℕ ↦ ‖f‖ * ‖z‖ ^ n) :=
        (summable_geometric_of_lt_one (norm_nonneg z) (mem_ball_zero_iff.mp hz)).mul_left ‖f‖
      have hnorm : Summable (fun n : ℕ ↦ ‖f.coeff n * z ^ n‖) :=
        summable_norm_mul_pow_of_memℓp f.memℓp_coeff hz
      calc
        ‖f z‖ = ‖∑' n : ℕ, f.coeff n * z ^ n‖ := by rw [f.apply_of_mem hz]
        _ ≤ ∑' n : ℕ, ‖f.coeff n * z ^ n‖ := norm_tsum_le_tsum_norm hnorm
        _ ≤ ∑' n : ℕ, ‖f‖ * ‖z‖ ^ n := hnorm.tsum_le_tsum (fun n ↦ by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right (norm_coeff_le f n)
            (pow_nonneg (norm_nonneg z) n)) hgeom
        _ = (1 - ‖z‖)⁻¹ * ‖f‖ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg z) (mem_ball_zero_iff.mp hz),
            mul_comm]

theorem evalCLM_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (evalCLM p hz : AnalyticEllpSpace p → ℂ) = fun f ↦ f z := by rfl

@[simp, grind =] theorem evalCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (f : AnalyticEllpSpace p) : evalCLM p hz f = f z := by rfl

/-- Operator norm bound `‖evalCLM p hz‖ ≤ (1 - ‖z‖)⁻¹`. -/
theorem norm_evalCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖evalCLM p hz‖ ≤ (1 - ‖z‖)⁻¹ :=
  LinearMap.mkContinuous_norm_le _
    (inv_nonneg.mpr (sub_nonneg.mpr (mem_ball_zero_iff.mp hz).le)) _

/-- Sharp Hölder pointwise bound for `1 < p < ∞` with conjugate exponent `q`:
`‖f z‖ ≤ ‖f‖ / (1 - ‖z‖ ^ q.toReal) ^ (1 / q.toReal)` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_apply_le_holder {p q : ℝ≥0∞} [Fact (1 ≤ p)] [q.HolderConjugate p]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (f : AnalyticEllpSpace p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ‖f‖ / (1 - ‖z‖ ^ q.toReal) ^ (1 / q.toReal) := by
  have hp1' : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hpq : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal (p := p) hp1'
  have hq_pos : 0 < q.toReal := hpq.symm.pos
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hzq_lt : ‖z‖ ^ q.toReal < 1 := by
    rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hz_pos
    · rw [← hz0, Real.zero_rpow hq_pos.ne']; exact zero_lt_one
    · exact Real.rpow_lt_one hz_pos.le hz_lt hq_pos
  have hpow_mem : Memℓp (fun n : ℕ ↦ z ^ n) q :=
    Memℓp.of_norm_le_geometric (C := 1) (norm_nonneg z) hz_lt
      (fun n ↦ by rw [norm_pow, one_mul]) (ENNReal.HolderConjugate.ne_zero q p)
  let g : lp (fun _ : ℕ ↦ ℂ) q := ⟨fun n : ℕ ↦ z ^ n, hpow_mem⟩
  have hg_rpow : ‖g‖ ^ q.toReal = (1 - ‖z‖ ^ q.toReal)⁻¹ := by
    rw [lp.norm_rpow_eq_tsum hq_pos g]
    have hcongr : (fun n : ℕ ↦ ‖g n‖ ^ q.toReal) = fun n : ℕ ↦ (‖z‖ ^ q.toReal) ^ n := by
      ext n; change ‖z ^ n‖ ^ q.toReal = _
      rw [norm_pow, ← Real.rpow_natCast ‖z‖ n, ← Real.rpow_mul (norm_nonneg z), mul_comm,
        Real.rpow_mul (norm_nonneg z), Real.rpow_natCast]
    rw [hcongr, tsum_geometric_of_lt_one (Real.rpow_nonneg (norm_nonneg z) _) hzq_lt]
  have hg_norm : ‖g‖ = ((1 - ‖z‖ ^ q.toReal) ^ (1 / q.toReal))⁻¹ := by
    calc
      ‖g‖ = (‖g‖ ^ q.toReal) ^ (1 / q.toReal) := by
        rw [← Real.rpow_mul (lp.norm_nonneg' g), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      _ = ((1 - ‖z‖ ^ q.toReal)⁻¹) ^ (1 / q.toReal) := by rw [hg_rpow]
      _ = ((1 - ‖z‖ ^ q.toReal) ^ (1 / q.toReal))⁻¹ :=
        Real.inv_rpow (sub_nonneg.mpr hzq_lt.le) _
  have hnorm : Summable (fun n : ℕ ↦ ‖f.coeff n * z ^ n‖) :=
    summable_norm_mul_pow_of_memℓp f.memℓp_coeff hz
  have hrew : (fun n : ℕ ↦ ‖f.coeff n * z ^ n‖) = fun n : ℕ ↦ ‖toLp f n‖ * ‖g n‖ := by
    ext n; rw [norm_mul, toLp_apply]; rfl
  calc
    ‖f z‖ = ‖∑' n : ℕ, f.coeff n * z ^ n‖ := by rw [f.apply_of_mem hz]
    _ ≤ ∑' n : ℕ, ‖f.coeff n * z ^ n‖ := norm_tsum_le_tsum_norm hnorm
    _ = ∑' n : ℕ, ‖toLp f n‖ * ‖g n‖ := by rw [hrew]
    _ ≤ ‖toLp f‖ * ‖g‖ := lp.tsum_mul_le_mul_norm' hpq (toLp f) g
    _ = ‖f‖ / (1 - ‖z‖ ^ q.toReal) ^ (1 / q.toReal) := by
      rw [(toLp (p := p)).norm_map f, hg_norm, ← div_eq_mul_inv]

end MonomialsAndFunctionals

/-! ### Section 4: Exponent Inclusions, Duality, and Birkhoff--James Orthogonality -/

section InclusionAndDuality

/-- Continuous inclusion `AnalyticEllpSpace p₁ →L[ℂ] AnalyticEllpSpace p₂` for `1 ≤ p₁ ≤ p₂`. -/
def inclusionCLM {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp : p₁ ≤ p₂) :
    AnalyticEllpSpace p₁ →L[ℂ] AnalyticEllpSpace p₂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f.toFun, f.coeff, f.memℓp_coeff.of_exponent_ge hp, f.toFun_eq'⟩
      map_add' := fun _ _ ↦ ext_coeff fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext_coeff fun _ ↦ rfl }
    1 fun f ↦ by
      rw [one_mul, norm_def]
      exact lp.norm_le_norm_of_exponent_le (zero_lt_one.trans_le Fact.out).ne' hp
        (f := toLp f) (g := ⟨f.coeff, f.memℓp_coeff.of_exponent_ge hp⟩) (fun _ ↦ by simp)

theorem inclusionCLM_def {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp : p₁ ≤ p₂)
    (f : AnalyticEllpSpace p₁) : (inclusionCLM hp f).coeff = f.coeff := by rfl

@[simp, grind =] theorem inclusionCLM_apply {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp : p₁ ≤ p₂) (f : AnalyticEllpSpace p₁) (z : ℂ) : inclusionCLM hp f z = f z := by rfl

@[simp, grind =] theorem coeff_inclusionCLM {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp : p₁ ≤ p₂) (f : AnalyticEllpSpace p₁) (n : ℕ) :
    (inclusionCLM hp f).coeff n = f.coeff n := by rfl

/-- The inclusion `AnalyticEllpSpace p₁ →L[ℂ] AnalyticEllpSpace p₂` has norm at most `1`. -/
theorem norm_inclusionCLM_le {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp : p₁ ≤ p₂) :
    ‖inclusionCLM hp‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Strict exponent norm decay when `f` has at least two nonzero Taylor coefficients. -/
theorem norm_lt_norm_of_exponent_lt {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp : p₁ < p₂) {f : AnalyticEllpSpace p₁}
    (hf : ¬ {n : ℕ | f.coeff n ≠ 0}.Subsingleton) :
    ‖inclusionCLM hp.le f‖ < ‖f‖ :=
  lp.norm_lt_norm_of_exponent_lt (zero_lt_one.trans_le Fact.out) hp
    (f := toLp f) (g := toLp (inclusionCLM hp.le f)) (fun _ ↦ by simp)
    (by simpa [toLp_apply] using hf)

/-- For `1 ≤ p₁ < p₂ ≤ ∞`, `‖inclusionCLM hp.le f‖ = ‖f‖` iff `f` is a scalar multiple of a
single monomial. -/
theorem norm_eq_norm_of_exponent_lt_iff_monomial {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp : p₁ < p₂) (f : AnalyticEllpSpace p₁) :
    ‖inclusionCLM hp.le f‖ = ‖f‖ ↔ ∃ (γ : ℂ) (k : ℕ), f = γ • monomial p₁ k := by
  rw [← (toLp (p := p₂)).norm_map (inclusionCLM hp.le f), ← (toLp (p := p₁)).norm_map f,
    lp.norm_eq_norm_of_exponent_lt_iff_single (zero_lt_one.trans_le Fact.out) hp
      (fun _ ↦ by simp)]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨f.coeff k, k, ext_coeff fun n ↦ ?_⟩
    have hn := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) p₁ ↦ x n) hk
    simp only [toLp_apply, lp.single_apply, Pi.single_apply, coeff_smul, coeff_monomial] at hn ⊢
    split_ifs with hnk
    · subst hnk; simp
    · simp only [hnk, ↓reduceIte, mul_zero] at hn ⊢; exact hn
  · rintro ⟨γ, k, rfl⟩
    refine ⟨k, ?_⟩
    ext n
    simp only [toLp_apply, coeff_smul, coeff_monomial, lp.single_apply, Pi.single_apply]
    split_ifs with hnk
    · subst hnk; simp
    · simp

/-- Nonlinear duality map `AnalyticEllpSpace p → AnalyticEllpSpace q` sending `a_n` to
`RCLike.conjPow (p.toReal - 1) a_n`. -/
def conjPowMap {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (_hp_top : p ≠ ∞) (f : AnalyticEllpSpace p) : AnalyticEllpSpace q :=
  ofCoeff (fun n : ℕ ↦ RCLike.conjPow (p.toReal - 1) (f.coeff n)) (f.memℓp_coeff.conjPow hp1)

theorem conjPowMap_def {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f : AnalyticEllpSpace p) :
    conjPowMap (q := q) hp1 hp_top f =
      ofCoeff (fun n : ℕ ↦ RCLike.conjPow (p.toReal - 1) (f.coeff n))
        (f.memℓp_coeff.conjPow hp1) := by rfl

@[simp, grind =] theorem coeff_conjPowMap {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f : AnalyticEllpSpace p) (n : ℕ) :
    (conjPowMap (q := q) hp1 hp_top f).coeff n = RCLike.conjPow (p.toReal - 1) (f.coeff n) := by
  rfl

@[simp] theorem conjPowMap_zero {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) :
    conjPowMap (q := q) hp1 hp_top (0 : AnalyticEllpSpace p) = 0 :=
  ext_coeff fun n ↦ by simp

@[simp] theorem conjPowMap_neg {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f : AnalyticEllpSpace p) :
    conjPowMap (q := q) hp1 hp_top (-f) = -conjPowMap (q := q) hp1 hp_top f :=
  ext_coeff fun n ↦ by simp

@[simp] theorem conjPowMap_smul {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (c : ℂ) (f : AnalyticEllpSpace p) :
    conjPowMap (q := q) hp1 hp_top (c • f) =
      RCLike.conjPow (p.toReal - 1) c • conjPowMap (q := q) hp1 hp_top f :=
  ext_coeff fun n ↦ by simp

@[simp, grind =] theorem norm_conjPowMap {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f : AnalyticEllpSpace p) :
    ‖conjPowMap (q := q) hp1 hp_top f‖ = ‖f‖ ^ (p.toReal - 1) := by
  have htoLp : toLp (conjPowMap (q := q) hp1 hp_top f) =
      lp.conjPowMap (q := q) hp1 hp_top (toLp f) := by ext n; simp
  rw [← (toLp (p := q)).norm_map (conjPowMap (q := q) hp1 hp_top f), htoLp,
    ← (toLp (p := p)).norm_map f]
  exact lp.norm_conjPowMap (q := q) hp1 hp_top (toLp f)

/-- Involution property `conjPowMap (conjPowMap f) = f` for conjugate exponents. -/
theorem conjPowMap_conjPowMap {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (hq1 : 1 < q.toReal) (hq_top : q ≠ ∞)
    (f : AnalyticEllpSpace p) :
    conjPowMap (p := q) (q := p) hq1 hq_top (conjPowMap (q := q) hp1 hp_top f) = f := by
  have hpq : p.toReal.HolderConjugate q.toReal := ENNReal.HolderConjugate.toReal hp1
  have hmul : (p.toReal - 1) * (q.toReal - 1) = 1 := by
    have hinv : p.toReal⁻¹ + q.toReal⁻¹ = 1 := hpq.inv_add_inv_eq_one
    have hp0 : p.toReal ≠ 0 := hpq.pos.ne'
    have hq0 : q.toReal ≠ 0 := hpq.symm.pos.ne'
    field_simp at hinv; linarith
  exact ext_coeff fun n ↦ by simp [RCLike.conjPow_conjPow hmul]

/-- Self-pairing identity `∑' n, (conjPowMap f).coeff n * f.coeff n = ‖f‖ ^ p.toReal`. -/
theorem tsum_conjPowMap_mul_self {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f : AnalyticEllpSpace p) :
    ∑' n : ℕ, (conjPowMap (q := q) hp1 hp_top f).coeff n * f.coeff n =
      ((‖f‖ ^ p.toReal : ℝ) : ℂ) := by
  rw [← (toLp (p := p)).norm_map f]
  simpa [toLp_apply] using lp.tsum_conjPowMap_mul_self (q := q) hp1 hp_top (toLp f)

/-- James's Birkhoff--James orthogonality criterion in `AnalyticEllpSpace p` (`1 < p < ∞`). -/
theorem isBirkhoffOrthogonal_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p.toReal)
    (hp_top : p ≠ ∞) (f g : AnalyticEllpSpace p) :
    NormedSpace.IsBirkhoffOrthogonal ℂ f g ↔
      ∑' n : ℕ, RCLike.conjPow (p.toReal - 1) (f.coeff n) * g.coeff n = 0 := by
  simpa [toLp_apply] using (toLp (p := p)).isBirkhoffOrthogonal_iff.symm.trans
    (lp.isBirkhoffOrthogonal_iff hp1 hp_top (toLp f) (toLp g))

/-- James's Birkhoff--James orthogonality criterion expressed via `conjPowMap`. -/
theorem isBirkhoffOrthogonal_iff_conjPowMap {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (hp1 : 1 < p.toReal) (hp_top : p ≠ ∞) (f g : AnalyticEllpSpace p) :
    NormedSpace.IsBirkhoffOrthogonal ℂ f g ↔
      ∑' n : ℕ, (conjPowMap (q := q) hp1 hp_top f).coeff n * g.coeff n = 0 :=
  isBirkhoffOrthogonal_iff hp1 hp_top f g

/-- Isometric duality `AnalyticEllpSpace q ≃ₗᵢ[ℂ] StrongDual ℂ (AnalyticEllpSpace p)` for
Hölder conjugate exponents `q` and `p` with `p ≠ ∞`. -/
def dualEquiv {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (hp_top : p ≠ ∞) :
    AnalyticEllpSpace q ≃ₗᵢ[ℂ] StrongDual ℂ (AnalyticEllpSpace p) :=
  let iso : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) p) ≃ₗᵢ[ℂ] StrongDual ℂ (AnalyticEllpSpace p) :=
    { toFun := fun φ ↦ φ.comp (toLp (p := p)).toContinuousLinearEquiv.toContinuousLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ψ ↦
        ψ.comp (toLp (p := p)).symm.toContinuousLinearEquiv.toContinuousLinearMap
      left_inv := fun φ ↦ ContinuousLinearMap.ext fun x ↦ by simp
      right_inv := fun ψ ↦ ContinuousLinearMap.ext fun f ↦ by simp
      norm_map' := fun φ ↦ by
        refine le_antisymm ?_ ?_
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun f ↦ ?_
          change ‖φ (toLp f)‖ ≤ ‖φ‖ * ‖f‖
          rw [← (toLp (p := p)).norm_map f]
          exact φ.le_opNorm (toLp f)
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
          let ψ := φ.comp (toLp (p := p)).toContinuousLinearEquiv.toContinuousLinearMap
          have hle := ψ.le_opNorm ((toLp (p := p)).symm x)
          have h1 : ψ ((toLp (p := p)).symm x) = φ x := by simp [ψ]
          have h2 : ‖(toLp (p := p)).symm x‖ = ‖x‖ := (toLp (p := p)).symm.norm_map x
          change ‖φ x‖ ≤ ‖ψ‖ * ‖x‖
          rw [← h1, ← h2]
          exact hle }
  ((toLp (p := q)).trans (lp.dualEquiv ℂ ℕ q p hp_top)).trans iso

theorem dualEquiv_def {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (hp_top : p ≠ ∞) (g : AnalyticEllpSpace q) (f : AnalyticEllpSpace p) :
    dualEquiv (q := q) hp_top g f =
      lp.dualEquiv ℂ ℕ q p hp_top (toLp g) (toLp f) := by rfl

/-- Evaluation formula `dualEquiv hp_top g f = ∑' n, g.coeff n * f.coeff n`. -/
theorem dualEquiv_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (hp_top : p ≠ ∞) (g : AnalyticEllpSpace q) (f : AnalyticEllpSpace p) :
    dualEquiv (q := q) hp_top g f = ∑' n : ℕ, g.coeff n * f.coeff n := by
  rw [dualEquiv_def, lp.dualEquiv_apply]
  exact tsum_congr fun n ↦ by rw [toLp_apply, toLp_apply]

@[simp, grind =] theorem dualEquiv_symm_coeff {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [q.HolderConjugate p] (hp_top : p ≠ ∞) (φ : StrongDual ℂ (AnalyticEllpSpace p)) (n : ℕ) :
    ((dualEquiv (q := q) hp_top).symm φ).coeff n = φ (monomial p n) := by
  have h := congrArg (fun ψ : StrongDual ℂ (AnalyticEllpSpace p) ↦ ψ (monomial p n))
    ((dualEquiv (q := q) hp_top).apply_symm_apply φ)
  rw [dualEquiv_apply] at h
  have htsum : ∑' m : ℕ, ((dualEquiv (q := q) hp_top).symm φ).coeff m * (monomial p n).coeff m =
      ((dualEquiv (q := q) hp_top).symm φ).coeff n := by
    rw [tsum_eq_single n fun m hm ↦ by simp [ite_eq_right_iff.mpr fun h ↦ absurd h hm]]
    simp
  rwa [htsum] at h

end InclusionAndDuality

/-! ### Section 5: Nontriviality and Sharpness Witnesses -/

section Witnesses

local instance instAnalyticEllpFactOneLeTwo : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

local instance instAnalyticEllpFactOneLeThree : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

/-- Strict exponent norm decay witness in `AnalyticEllpSpace 1 ↪ AnalyticEllpSpace 2`:
`f(z) = 1 + z` has `‖f‖₁ = 2` and `‖f‖₂ = √2 < 2`. -/
theorem exists_inclusion_norm_lt_analyticEllpSpace :
    ∃ f : AnalyticEllpSpace 1,
      ‖inclusionCLM (by norm_num : (1 : ℝ≥0∞) ≤ 2) f‖ < ‖f‖ ∧
        ‖f‖ = 2 ∧ ‖inclusionCLM (by norm_num : (1 : ℝ≥0∞) ≤ 2) f‖ = √2 := by
  obtain ⟨f₀, g₀, hfg, hlt, hf0_norm, hg0_norm⟩ := lp.exists_exponent_lt_norm_lt
  let f : AnalyticEllpSpace 1 := (toLp (p := 1)).symm f₀
  have hinc : toLp (inclusionCLM (by norm_num : (1 : ℝ≥0∞) ≤ 2) f) = g₀ := by
    ext n; simpa [f] using (hfg n).symm
  have hnorm_f : ‖f‖ = ‖f₀‖ := (toLp (p := 1)).symm.norm_map f₀
  have hnorm_g : ‖inclusionCLM (by norm_num : (1 : ℝ≥0∞) ≤ 2) f‖ = ‖g₀‖ := by
    rw [← (toLp (p := 2)).norm_map, hinc]
  exact ⟨f, by simpa [hnorm_f, hnorm_g] using hlt, hnorm_f.trans hf0_norm,
    hnorm_g.trans hg0_norm⟩

/-- Asymmetry of Birkhoff--James orthogonality in `AnalyticEllpSpace 3`:
`1 + 2z` is Birkhoff--James orthogonal to `-4 + z`, whereas `-4 + z` is not to `1 + 2z`. -/
theorem exists_isBirkhoffOrthogonal_analyticEllpSpace_and_not_symm :
    ∃ f g : AnalyticEllpSpace 3,
      NormedSpace.IsBirkhoffOrthogonal ℂ f g ∧ ¬ NormedSpace.IsBirkhoffOrthogonal ℂ g f := by
  let f : AnalyticEllpSpace 3 := (1 : ℂ) • monomial 3 0 + (2 : ℂ) • monomial 3 1
  let g : AnalyticEllpSpace 3 := (-4 : ℂ) • monomial 3 0 + (1 : ℂ) • monomial 3 1
  have hp1 : (1 : ℝ) < (3 : ℝ≥0∞).toReal := by norm_num
  have hp_top : (3 : ℝ≥0∞) ≠ ∞ := by simp
  have hf_coeff : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) → f.coeff n = 0 := fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [f, ite_eq_right_iff.mpr fun h ↦ absurd h hn.1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hn.2]
  have hg_coeff : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) → g.coeff n = 0 := fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [g, ite_eq_right_iff.mpr fun h ↦ absurd h hn.1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hn.2]
  have hf0 : f.coeff 0 = 1 := by simp [f]
  have hf1 : f.coeff 1 = 2 := by simp [f]
  have hg0 : g.coeff 0 = -4 := by simp [g]
  have hg1 : g.coeff 1 = 1 := by simp [g]
  refine ⟨f, g, ?_, ?_⟩
  · rw [isBirkhoffOrthogonal_iff hp1 hp_top]
    rw [tsum_eq_sum (s := {0, 1}) fun n hn ↦ by rw [hg_coeff n hn, mul_zero],
      Finset.sum_pair (by decide), hf0, hf1, hg0, hg1, ENNReal.toReal_ofNat]
    norm_num [RCLike.conjPow_eq_rpow_mul_conj]
  · rw [isBirkhoffOrthogonal_iff hp1 hp_top]
    rw [tsum_eq_sum (s := {0, 1}) fun n hn ↦ by rw [hf_coeff n hn, mul_zero],
      Finset.sum_pair (by decide), hf0, hf1, hg0, hg1, ENNReal.toReal_ofNat]
    norm_num [RCLike.conjPow_eq_rpow_mul_conj]

end Witnesses

end AnalyticEllpSpace

end Complex
