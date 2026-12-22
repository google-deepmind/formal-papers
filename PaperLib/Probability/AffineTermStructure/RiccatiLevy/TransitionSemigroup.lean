module

public import PaperLib.Probability.AffineTermStructure.RiccatiLevy.BernsteinFlow
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Kernel
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

import PaperLib.Probability.AffineTermStructure.RiccatiLevy.PicardBernstein
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Analysis.CompletelyMonotone.OpenClosure

/-!
# Conservative CBI Markov Transition Semigroup

This module formalizes,
constructing the Markov transition kernel semigroup `cbiKernel P hcons t : Kernel ℝ≥0 ℝ≥0` of a
conservative `P : CBIParams` and proving its Laplace-transform characterization, Chapman–Kolmogorov
identity, stochastic continuity, Feller regularity, and Dynkin semigroup equation on exponential
test functions.

## Main declarations

* `ProbabilityTheory.cbiLaplaceFn`, `ProbabilityTheory.cbiKernel`,
  `ProbabilityTheory.isMarkovKernel_cbiKernel`.
* `ProbabilityTheory.laplaceTransform_cbiKernel`,
  `ProbabilityTheory.integral_exp_neg_mul_cbiKernel`,
  `ProbabilityTheory.cbiKernel_zero`, `ProbabilityTheory.cbiKernel_add`.
* `ProbabilityTheory.tendsto_integral_sq_exp_neg_sub_cbiKernel`,
  `ProbabilityTheory.tendsto_measure_abs_sub_gt_cbiKernel`,
  `ProbabilityTheory.continuous_integral_bounded_cbiKernel`,
  `ProbabilityTheory.tendsto_integral_exp_neg_cbiKernel_atTop`,
  `ProbabilityTheory.integral_cbiGenerator_expNegTest_cbiKernel`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Polynomial Set
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Hausdorff–Bernstein–Widder Construction of `cbiKernel` -/

/-- Exponential-affine Laplace transform $e^{-\phi(t, \lambda) - x \psi(t, \lambda)}$ of the
conservative CBI transition kernel at $(t, x) \in \mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0}$. -/
def cbiLaplaceFn (P : CBIParams) (hcons : P.IsConservative) (t x : ℝ≥0) (lam : ℝ) : ℝ :=
  Real.exp (-cbiPhi P hcons t lam - (x : ℝ) * cbiPsi P hcons t lam)

lemma isContinuousCompletelyMonotoneOnIoi_cbiLaplaceFn (P : CBIParams) (hcons : P.IsConservative)
    (t x : ℝ≥0) : TauCeti.IsContinuousCompletelyMonotoneOnIoi (cbiLaplaceFn P hcons t x) := by
  have h1 : TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun lam ↦ Real.exp (-(1 : ℝ) * cbiPhi P hcons t lam)) :=
    (isBernsteinFunction_cbiPhi P hcons t).isContinuousCompletelyMonotoneOnIoi_exp_neg_mul
      zero_le_one
  have h2 : TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun lam ↦ Real.exp (-(x : ℝ) * cbiPsi P hcons t lam)) :=
    (isBernsteinFunction_cbiPsi P hcons t).isContinuousCompletelyMonotoneOnIoi_exp_neg_mul
      x.coe_nonneg
  have hprod := h1.mul h2
  have heq : (fun lam ↦ Real.exp (-(1 : ℝ) * cbiPhi P hcons t lam)) *
      (fun lam ↦ Real.exp (-(x : ℝ) * cbiPsi P hcons t lam)) = cbiLaplaceFn P hcons t x := by
    funext lam
    dsimp only [Pi.mul_apply, cbiLaplaceFn]
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  rwa [← heq]

lemma cbiLaplaceFn_zero_lam (P : CBIParams) (hcons : P.IsConservative) (t x : ℝ≥0) :
    cbiLaplaceFn P hcons t x 0 = 1 := by
  simp [cbiLaplaceFn, cbiPhi_zero_lam, cbiPsi_zero_lam]

lemma continuous_cbiLaplaceFn_state (P : CBIParams) (hcons : P.IsConservative) (t : ℝ≥0)
    (lam : ℝ) : Continuous (fun x : ℝ≥0 ↦ cbiLaplaceFn P hcons t x lam) := by
  unfold cbiLaplaceFn
  exact Real.continuous_exp.comp
    (continuous_const.sub (NNReal.continuous_coe.mul continuous_const))

lemma measurable_cbiLaplaceFn_natCast (P : CBIParams) (hcons : P.IsConservative) (t : ℝ≥0)
    (n : ℕ) : Measurable (fun x : ℝ≥0 ↦ cbiLaplaceFn P hcons t x (n : ℝ)) :=
  (continuous_cbiLaplaceFn_state P hcons t (n : ℝ)).measurable

/-- Canonical Markov transition kernel `Kernel ℝ≥0 ℝ≥0` of a conservative `P : CBIParams`. -/
def cbiKernel (P : CBIParams) (hcons : P.IsConservative) (t : ℝ≥0) : Kernel ℝ≥0 ℝ≥0 :=
  TauCeti.bernsteinMeasureKernel (cbiLaplaceFn P hcons t)
    (isContinuousCompletelyMonotoneOnIoi_cbiLaplaceFn P hcons t)
    (measurable_cbiLaplaceFn_natCast P hcons t)

theorem isMarkovKernel_cbiKernel (P : CBIParams) (hcons : P.IsConservative) (t : ℝ≥0) :
    IsMarkovKernel (cbiKernel P hcons t) :=
  TauCeti.isMarkovKernel_bernsteinMeasureKernel
    (isContinuousCompletelyMonotoneOnIoi_cbiLaplaceFn P hcons t)
    (measurable_cbiLaplaceFn_natCast P hcons t)
    (cbiLaplaceFn_zero_lam P hcons t)

theorem isProbabilityMeasure_cbiKernel (P : CBIParams) (hcons : P.IsConservative) (t x : ℝ≥0) :
    IsProbabilityMeasure (cbiKernel P hcons t x) :=
  (isMarkovKernel_cbiKernel P hcons t).isProbabilityMeasure x

theorem laplaceTransform_cbiKernel (P : CBIParams) (hcons : P.IsConservative) (t x : ℝ≥0)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    TauCeti.laplaceTransform (cbiKernel P hcons t x) lam =
      Real.exp (-cbiPhi P hcons t lam - (x : ℝ) * cbiPsi P hcons t lam) := by
  dsimp only [cbiKernel]
  rw [TauCeti.bernsteinMeasureKernel_apply,
    TauCeti.laplaceTransform_bernsteinMeasure
      (isContinuousCompletelyMonotoneOnIoi_cbiLaplaceFn P hcons t x) hlam]
  rfl

theorem integral_exp_neg_mul_cbiKernel (P : CBIParams) (hcons : P.IsConservative) (t x : ℝ≥0)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ y : ℝ≥0, Real.exp (-lam * (y : ℝ)) ∂(cbiKernel P hcons t x) =
      Real.exp (-cbiPhi P hcons t lam - (x : ℝ) * cbiPsi P hcons t lam) := by
  have hlt := laplaceTransform_cbiKernel P hcons t x hlam
  rw [TauCeti.laplaceTransform_apply] at hlt
  simpa only [neg_mul] using hlt

/-! ### 2. Initial Condition and Chapman–Kolmogorov Semigroup Equation -/

theorem cbiKernel_zero_apply (P : CBIParams) (hcons : P.IsConservative) (x : ℝ≥0) :
    cbiKernel P hcons 0 x = Measure.dirac x := by
  let _ := isProbabilityMeasure_cbiKernel P hcons 0 x
  refine TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq fun n ↦ ?_
  rw [laplaceTransform_cbiKernel P hcons 0 x (Nat.cast_nonneg n),
    cbiPhi_zero_time, cbiPsi_zero_time P hcons (Nat.cast_nonneg n), TauCeti.laplaceTransform_dirac]
  exact congrArg Real.exp (by ring)

theorem cbiKernel_zero (P : CBIParams) (hcons : P.IsConservative) :
    cbiKernel P hcons 0 = Kernel.id := by
  ext x : 1
  rw [cbiKernel_zero_apply, Kernel.id_apply]

theorem cbiKernel_add (P : CBIParams) (hcons : P.IsConservative) (s t : ℝ≥0) :
    cbiKernel P hcons (s + t) = (cbiKernel P hcons t) ∘ₖ (cbiKernel P hcons s) := by
  let _ := isMarkovKernel_cbiKernel P hcons s
  let _ := isMarkovKernel_cbiKernel P hcons t
  let _ := isMarkovKernel_cbiKernel P hcons (s + t)
  ext x : 1
  refine TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq fun n ↦ ?_
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hf_int : Integrable (fun z : ℝ≥0 ↦ Real.exp (-((n : ℝ) * (z : ℝ))))
      (((cbiKernel P hcons t) ∘ₖ (cbiKernel P hcons s)) x) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith [z.coe_nonneg]))
  rw [laplaceTransform_cbiKernel P hcons (s + t) x hn,
    TauCeti.laplaceTransform_apply, Kernel.integral_comp hf_int]
  have hinner : ∀ y : ℝ≥0,
      ∫ z : ℝ≥0, Real.exp (-((n : ℝ) * (z : ℝ))) ∂(cbiKernel P hcons t y) =
        Real.exp (-cbiPhi P hcons t (n : ℝ)) *
          Real.exp (-cbiPsi P hcons t (n : ℝ) * (y : ℝ)) := fun y ↦ by
    rw [← TauCeti.laplaceTransform_apply, laplaceTransform_cbiKernel P hcons t y hn,
      ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  simp_rw [hinner, integral_const_mul,
    integral_exp_neg_mul_cbiKernel P hcons s x (cbiPsi_nonneg P hcons t (n : ℝ)),
    ← Real.exp_add]
  rw [add_comm s t, cbiPhi_add P hcons t s hn, cbiPsi_add P hcons t s hn]
  exact congrArg Real.exp (by ring)

/-! ### 3. Stochastic Continuity and Feller Regularity -/

theorem tendsto_integral_sq_exp_neg_sub_cbiKernel (P : CBIParams) (hcons : P.IsConservative)
    (x : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 ↦
      ∫ y : ℝ≥0, (Real.exp (-(y : ℝ)) - Real.exp (-(x : ℝ))) ^ 2 ∂(cbiKernel P hcons t x))
      (𝓝 0) (𝓝 0) := by
  have heval : ∀ t : ℝ≥0,
      ∫ y : ℝ≥0, (Real.exp (-(y : ℝ)) - Real.exp (-(x : ℝ))) ^ 2 ∂(cbiKernel P hcons t x) =
        Real.exp (-cbiPhi P hcons t 2 - (x : ℝ) * cbiPsi P hcons t 2) -
          2 * Real.exp (-(x : ℝ)) *
            Real.exp (-cbiPhi P hcons t 1 - (x : ℝ) * cbiPsi P hcons t 1) +
          Real.exp (-2 * (x : ℝ)) := fun t ↦ by
    let _ := isProbabilityMeasure_cbiKernel P hcons t x
    have hi2 : Integrable (fun y : ℝ≥0 ↦ Real.exp (-2 * (y : ℝ))) (cbiKernel P hcons t x) :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [y.coe_nonneg]))
    have hi1 : Integrable (fun y : ℝ≥0 ↦ 2 * Real.exp (-(x : ℝ)) * Real.exp (-1 * (y : ℝ)))
        (cbiKernel P hcons t x) :=
      (Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [y.coe_nonneg]))).const_mul _
    have hexpand : (fun y : ℝ≥0 ↦ (Real.exp (-(y : ℝ)) - Real.exp (-(x : ℝ))) ^ 2) =
        fun y : ℝ≥0 ↦ (Real.exp (-2 * (y : ℝ)) -
          2 * Real.exp (-(x : ℝ)) * Real.exp (-1 * (y : ℝ))) +
          Real.exp (-2 * (x : ℝ)) := funext fun y ↦ by
      have hsq_y : Real.exp (-(y : ℝ)) ^ 2 = Real.exp (-2 * (y : ℝ)) := by
        rw [← Real.exp_natCast_mul]
        exact congrArg Real.exp (by ring)
      have hsq_x : Real.exp (-(x : ℝ)) ^ 2 = Real.exp (-2 * (x : ℝ)) := by
        rw [← Real.exp_natCast_mul]
        exact congrArg Real.exp (by ring)
      have h1_y : Real.exp (-(y : ℝ)) = Real.exp (-1 * (y : ℝ)) :=
        congrArg Real.exp (by ring)
      calc (Real.exp (-(y : ℝ)) - Real.exp (-(x : ℝ))) ^ 2
          = Real.exp (-(y : ℝ)) ^ 2 - 2 * Real.exp (-(x : ℝ)) * Real.exp (-(y : ℝ)) +
              Real.exp (-(x : ℝ)) ^ 2 := by ring
        _ = (Real.exp (-2 * (y : ℝ)) - 2 * Real.exp (-(x : ℝ)) * Real.exp (-1 * (y : ℝ))) +
              Real.exp (-2 * (x : ℝ)) := by
            rw [hsq_y, hsq_x, h1_y]
    have hi_diff : Integrable
        (fun y : ℝ≥0 ↦ Real.exp (-2 * (y : ℝ)) -
          2 * Real.exp (-(x : ℝ)) * Real.exp (-1 * (y : ℝ)))
        (cbiKernel P hcons t x) := hi2.sub hi1
    rw [hexpand, integral_add hi_diff (integrable_const _), integral_sub hi2 hi1,
      integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_exp_neg_mul_cbiKernel P hcons t x zero_le_two,
      integral_exp_neg_mul_cbiKernel P hcons t x zero_le_one]
  simp_rw [heval]
  have hc : Continuous (fun t : ℝ≥0 ↦
      Real.exp (-cbiPhi P hcons t 2 - (x : ℝ) * cbiPsi P hcons t 2) -
        2 * Real.exp (-(x : ℝ)) *
          Real.exp (-cbiPhi P hcons t 1 - (x : ℝ) * cbiPsi P hcons t 1) +
        Real.exp (-2 * (x : ℝ))) :=
    ((Real.continuous_exp.comp
      ((continuous_cbiPhi_time P hcons zero_le_two).neg.sub
        (continuous_const.mul (continuous_cbiPsi_time P hcons zero_le_two)))).sub
      (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_cbiPhi_time P hcons zero_le_one).neg.sub
          (continuous_const.mul (continuous_cbiPsi_time P hcons zero_le_one)))))).add
      continuous_const
  have h0 : Real.exp (-cbiPhi P hcons 0 2 - (x : ℝ) * cbiPsi P hcons 0 2) -
      2 * Real.exp (-(x : ℝ)) *
        Real.exp (-cbiPhi P hcons 0 1 - (x : ℝ) * cbiPsi P hcons 0 1) +
      Real.exp (-2 * (x : ℝ)) = 0 := by
    rw [cbiPhi_zero_time, cbiPhi_zero_time, cbiPsi_zero_time P hcons zero_le_two,
      cbiPsi_zero_time P hcons zero_le_one]
    have hprod : Real.exp (-(x : ℝ)) * Real.exp (-((x : ℝ) * 1)) = Real.exp (-2 * (x : ℝ)) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have hrw1 : Real.exp (-0 - (x : ℝ) * 2) = Real.exp (-2 * (x : ℝ)) :=
      congrArg Real.exp (by ring)
    have hrw2 : Real.exp (-0 - (x : ℝ) * 1) = Real.exp (-((x : ℝ) * 1)) :=
      congrArg Real.exp (by ring)
    rw [hrw1, hrw2, mul_assoc, hprod]
    ring
  simpa only [h0] using hc.tendsto 0

theorem tendsto_measure_abs_sub_gt_cbiKernel (P : CBIParams) (hcons : P.IsConservative)
    (x : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ≥0 ↦ (cbiKernel P hcons t x) {y : ℝ≥0 | ε < |(y : ℝ) - (x : ℝ)|})
      (𝓝 0) (𝓝 0) := by
  let η : ℝ := min ε 1
  have hη_pos : 0 < η := lt_min hε zero_lt_one
  let δ : ℝ := Real.exp (-(x : ℝ)) * (1 - Real.exp (-η))
  have h1_sub_pos : 0 < 1 - Real.exp (-η) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη_pos))
  have hδ_pos : 0 < δ := mul_pos (Real.exp_pos _) h1_sub_pos
  have hsub_set : {y : ℝ≥0 | ε < |(y : ℝ) - (x : ℝ)|} ⊆
      {y : ℝ≥0 | ENNReal.ofReal (δ ^ 2) ≤
        ENNReal.ofReal ((Real.exp (-(y : ℝ)) - Real.exp (-(x : ℝ))) ^ 2)} := fun y hy ↦ by
    have hη_lt : η < |(y : ℝ) - (x : ℝ)| := (min_le_left ε 1).trans_lt hy
    have hdiff_ge : δ ≤ |Real.exp (-(y : ℝ)) - Real.exp (-(x : ℝ))| := by
      rcases lt_abs.mp hη_lt with hgt | hlt
      · have hexp_le : Real.exp (-(y : ℝ)) ≤ Real.exp (-(x : ℝ) - η) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg] at hexp_le
        have hpos_d : 0 ≤ Real.exp (-(x : ℝ)) - Real.exp (-(y : ℝ)) := by
          have hle1 : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          nlinarith [Real.exp_pos (-(x : ℝ))]
        rw [abs_sub_comm, abs_of_nonneg hpos_d]
        dsimp only [δ]
        linarith
      · have hexp_ge : Real.exp (-(x : ℝ) + η) ≤ Real.exp (-(y : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_add] at hexp_ge
        have he_symm : 1 - Real.exp (-η) ≤ Real.exp η - 1 := by
          linarith [Real.add_one_le_exp η, Real.add_one_le_exp (-η)]
        have hpos_d : 0 ≤ Real.exp (-(y : ℝ)) - Real.exp (-(x : ℝ)) := by
          have hge1 : 1 ≤ Real.exp η := Real.one_le_exp hη_pos.le
          nlinarith [Real.exp_pos (-(x : ℝ))]
        rw [abs_of_nonneg hpos_d]
        dsimp only [δ]
        nlinarith [Real.exp_pos (-(x : ℝ))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (Real.exp (-(y : ℝ)) - Real.exp (-(x : ℝ)))]
    exact pow_le_pow_left₀ hδ_pos.le hdiff_ge 2
  have hmaj : Tendsto (fun t : ℝ≥0 ↦
      ENNReal.ofReal
        (∫ y : ℝ≥0, (Real.exp (-(y : ℝ)) - Real.exp (-(x : ℝ))) ^ 2 ∂(cbiKernel P hcons t x)) /
        ENNReal.ofReal (δ ^ 2)) (𝓝 0) (𝓝 0) := by
    have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_integral_sq_exp_neg_sub_cbiKernel P hcons x)
    rw [ENNReal.ofReal_zero] at h0
    have hdiv := ENNReal.Tendsto.div_const h0
      (Or.inr (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hδ_pos)))
    rwa [ENNReal.zero_div] at hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun t ↦ ?_)
  let _ := isProbabilityMeasure_cbiKernel P hcons t x
  have hsq_int : Integrable (fun y : ℝ≥0 ↦ (Real.exp (-(y : ℝ)) - Real.exp (-(x : ℝ))) ^ 2)
      (cbiKernel P hcons t x) :=
    Integrable.of_bound (by fun_prop) 4 (Eventually.of_forall fun y ↦ by
      have h01_y : 0 ≤ Real.exp (-(y : ℝ)) ∧ Real.exp (-(y : ℝ)) ≤ 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [y.coe_nonneg])⟩
      have h01_x : 0 ≤ Real.exp (-(x : ℝ)) ∧ Real.exp (-(x : ℝ)) ≤ 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [x.coe_nonneg])⟩
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith)
  calc (cbiKernel P hcons t x) {y : ℝ≥0 | ε < |(y : ℝ) - (x : ℝ)|}
      ≤ (cbiKernel P hcons t x) {y : ℝ≥0 | ENNReal.ofReal (δ ^ 2) ≤
          ENNReal.ofReal ((Real.exp (-(y : ℝ)) - Real.exp (-(x : ℝ))) ^ 2)} :=
        measure_mono hsub_set
    _ ≤ (∫⁻ y : ℝ≥0, ENNReal.ofReal ((Real.exp (-(y : ℝ)) - Real.exp (-(x : ℝ))) ^ 2)
          ∂(cbiKernel P hcons t x)) / ENNReal.ofReal (δ ^ 2) :=
        meas_ge_le_lintegral_div (by fun_prop)
          (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hδ_pos)) ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal
          (∫ y : ℝ≥0, (Real.exp (-(y : ℝ)) - Real.exp (-(x : ℝ))) ^ 2 ∂(cbiKernel P hcons t x)) /
          ENNReal.ofReal (δ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]

theorem continuous_integral_bounded_cbiKernel (P : CBIParams) (hcons : P.IsConservative)
    (t : ℝ≥0) (g : ℝ →ᵇ ℝ) :
    Continuous (fun x : ℝ≥0 ↦ ∫ y : ℝ≥0, g (y : ℝ) ∂(cbiKernel P hcons t x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C : ℝ := ‖g‖ + 1
  have hC_pos : 0 < C := by positivity
  have hg_le : ∀ z : ℝ, |g z| ≤ C := fun z ↦ by
    have h1 : |g z| ≤ ‖g‖ := by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm z
    dsimp only [C]
    linarith
  have hgap_cont : ContinuousWithinAt
      (fun lam : ℝ ↦
        1 - Real.exp (-cbiPhi P hcons t lam - ((x₀ : ℝ) + 1) * cbiPsi P hcons t lam))
      (Ici 0) 0 :=
    continuousWithinAt_const.sub (Real.continuous_exp.continuousAt.comp_continuousWithinAt
      (((isBernsteinFunction_cbiPhi P hcons t).continuousOn 0 self_mem_Ici).neg.sub
        (continuousWithinAt_const.mul
          ((isBernsteinFunction_cbiPsi P hcons t).continuousOn 0 self_mem_Ici))))
  have hgap_zero :
      1 - Real.exp (-cbiPhi P hcons t 0 - ((x₀ : ℝ) + 1) * cbiPsi P hcons t 0) = 0 := by
    simp [cbiPhi_zero_lam, cbiPsi_zero_lam]
  obtain ⟨δ_lam, hδ_lam_pos, hδ_lam⟩ := Metric.continuousWithinAt_iff.mp hgap_cont
    (ε / (16 * C)) (div_pos hε (by positivity))
  let lam₁ : ℝ := δ_lam / 2
  have hlam₁_pos : 0 < lam₁ := half_pos hδ_lam_pos
  have hgap_lt :
      1 - Real.exp (-cbiPhi P hcons t lam₁ - ((x₀ : ℝ) + 1) * cbiPsi P hcons t lam₁) <
        ε / (16 * C) := by
    have hd := hδ_lam hlam₁_pos.le (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hlam₁_pos]
      dsimp only [lam₁]
      linarith)
    rw [hgap_zero, Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  let R : ℝ := 1 / lam₁ + 1
  have hR_pos : 0 < R := by positivity
  have hden_ge : (1 / 2 : ℝ) ≤ 1 - Real.exp (-(lam₁ * R)) := by
    have hprod_ge1 : 1 ≤ lam₁ * R := by
      dsimp only [R]
      rw [mul_add, mul_one_div_cancel hlam₁_pos.ne', mul_one]
      linarith
    have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexpR : Real.exp (-(lam₁ * R)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have htail_unif : ∀ x : ℝ≥0, (x : ℝ) ≤ (x₀ : ℝ) + 1 →
      ((cbiKernel P hcons t x) (Metric.closedBall (0 : ℝ≥0) R)ᶜ).toReal ≤ ε / (8 * C) :=
    fun x hx_le ↦ by
      let _ := isProbabilityMeasure_cbiKernel P hcons t x
      have hmb := TauCeti.measure_compl_closedBall_le_sub_laplaceTransform_div
        (cbiKernel P hcons t x) hlam₁_pos hR_pos
      rw [probReal_univ, laplaceTransform_cbiKernel P hcons t x hlam₁_pos.le] at hmb
      have hnum_le : 1 - Real.exp (-cbiPhi P hcons t lam₁ - (x : ℝ) * cbiPsi P hcons t lam₁) ≤
          ε / (16 * C) := by
        have hm : Real.exp (-cbiPhi P hcons t lam₁ - ((x₀ : ℝ) + 1) * cbiPsi P hcons t lam₁) ≤
            Real.exp (-cbiPhi P hcons t lam₁ - (x : ℝ) * cbiPsi P hcons t lam₁) :=
          Real.exp_le_exp.mpr (by nlinarith [cbiPsi_nonneg P hcons t lam₁])
        linarith
      have hnum_nn : 0 ≤ 1 - Real.exp (-cbiPhi P hcons t lam₁ - (x : ℝ) * cbiPsi P hcons t lam₁) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by nlinarith [cbiPhi_nonneg P hcons t lam₁, cbiPsi_nonneg P hcons t lam₁, x.coe_nonneg]))
      have hquot_le :
          (1 - Real.exp (-cbiPhi P hcons t lam₁ - (x : ℝ) * cbiPsi P hcons t lam₁)) /
            (1 - Real.exp (-(lam₁ * R))) ≤ ε / (8 * C) := by
        calc (1 - Real.exp (-cbiPhi P hcons t lam₁ - (x : ℝ) * cbiPsi P hcons t lam₁)) /
              (1 - Real.exp (-(lam₁ * R)))
            ≤ (ε / (16 * C)) / (1 / 2) :=
              div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
          _ = ε / (8 * C) := by
              field_simp [hC_pos.ne']
              ring
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmb
      rw [ENNReal.toReal_ofReal (div_nonneg hnum_nn (by linarith))] at htr
      exact htr.trans hquot_le
  let χ (z : ℝ) : ℝ := max 0 (min 1 (R + 1 - z))
  let r₀ : ℝ := Real.exp (-(R + 1))
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hr₀_le1 : r₀ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let G (u : ℝ) : ℝ := if u ≤ r₀ then 0 else χ (-Real.log u) * g (-Real.log u)
  have hG_cont : ContinuousOn G (Icc 0 1) := by
    have hunion : Icc (0 : ℝ) 1 = Icc 0 r₀ ∪ Icc r₀ 1 :=
      (Icc_union_Icc_eq_Icc hr₀_pos.le hr₀_le1).symm
    rw [hunion]
    refine ContinuousOn.union_of_isClosed
      ((continuousOn_const (c := (0 : ℝ))).congr fun u hu ↦ by simp [G, hu.2])
      (?_) isClosed_Icc isClosed_Icc
    have hlog_c : ContinuousOn Real.log (Icc r₀ 1) := fun u hu ↦
      (Real.continuousAt_log (hr₀_pos.trans_le hu.1).ne').continuousWithinAt
    have hχ_c : Continuous χ :=
      continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))
    have hrhs_c : ContinuousOn (fun u : ℝ ↦ χ (-Real.log u) * g (-Real.log u)) (Icc r₀ 1) :=
      (hχ_c.comp_continuousOn hlog_c.neg).mul (g.continuous.comp_continuousOn hlog_c.neg)
    refine hrhs_c.congr fun u hu ↦ ?_
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · simp [G, r₀, χ, Real.log_exp]
    · simp [G, not_le.mpr hgt]
  have hG_eval : ∀ y : ℝ≥0, G (Real.exp (-(y : ℝ))) = χ (y : ℝ) * g (y : ℝ) := fun y ↦ by
    dsimp only [G]
    split_ifs with hle
    · have hy_ge : R + 1 ≤ (y : ℝ) := by
        have h1 := Real.exp_le_exp.mp hle
        linarith
      have hχ0 : χ (y : ℝ) = 0 := by
        dsimp only [χ]
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [hχ0, zero_mul]
    · rw [Real.log_exp, neg_neg]
  have hcut_err : ∀ x : ℝ≥0, (x : ℝ) ≤ (x₀ : ℝ) + 1 →
      |(∫ y : ℝ≥0, g (y : ℝ) ∂(cbiKernel P hcons t x)) -
        ∫ y : ℝ≥0, G (Real.exp (-(y : ℝ))) ∂(cbiKernel P hcons t x)| ≤ ε / 8 :=
    fun x hx_le ↦ by
      let μ := cbiKernel P hcons t x
      let _ := isProbabilityMeasure_cbiKernel P hcons t x
      have hg_int : Integrable (fun y : ℝ≥0 ↦ g (y : ℝ)) μ :=
        Integrable.of_bound (g.continuous.comp NNReal.continuous_coe).aestronglyMeasurable C
          (Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs]
            exact hg_le (y : ℝ))
      have hG_int : Integrable (fun y : ℝ≥0 ↦ G (Real.exp (-(y : ℝ)))) μ := by
        have hχ_c : Continuous χ :=
          continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))
        have hsm : AEStronglyMeasurable (fun y : ℝ≥0 ↦ χ (y : ℝ) * g (y : ℝ)) μ :=
          ((hχ_c.comp NNReal.continuous_coe).mul
            (g.continuous.comp NNReal.continuous_coe)).aestronglyMeasurable
        refine (Integrable.of_bound hsm C (Eventually.of_forall fun y ↦ ?_)).congr
          (Eventually.of_forall fun y ↦ (hG_eval y).symm)
        have hχ01 : 0 ≤ χ (y : ℝ) ∧ χ (y : ℝ) ≤ 1 :=
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hχ01.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hχ01.2).trans (hg_le (y : ℝ))
      let ind_fn : ℝ≥0 → ℝ :=
        (Metric.closedBall (0 : ℝ≥0) R)ᶜ.indicator (fun _ ↦ C)
      have hind_int : Integrable ind_fn μ :=
        (integrable_const C).indicator measurableSet_closedBall.compl
      rw [← integral_sub hg_int hG_int, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le hind_int (Eventually.of_forall fun y ↦ ?_)).trans ?_
      · rw [Real.norm_eq_abs, hG_eval y]
        by_cases hm : y ∈ Metric.closedBall (0 : ℝ≥0) R
        · have hyR : (y : ℝ) ≤ R := by simpa [Metric.mem_closedBall, NNReal.dist_eq] using hm
          have hχ1 : χ (y : ℝ) = 1 := by
            dsimp only [χ]
            rw [min_eq_left (by linarith), max_eq_right zero_le_one]
          simp [ind_fn, hm, hχ1]
        · have hχ01 : 0 ≤ 1 - χ (y : ℝ) ∧ 1 - χ (y : ℝ) ≤ 1 := by
            dsimp only [χ]
            exact ⟨sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _)),
              sub_le_self 1 (le_max_left _ _)⟩
          rw [show g (y : ℝ) - χ (y : ℝ) * g (y : ℝ) = (1 - χ (y : ℝ)) * g (y : ℝ) by ring,
            abs_mul, abs_of_nonneg hχ01.1, show ind_fn y = C by simp [ind_fn, hm]]
          exact (mul_le_of_le_one_left (abs_nonneg _) hχ01.2).trans (hg_le (y : ℝ))
      · dsimp only [ind_fn]
        rw [integral_indicator measurableSet_closedBall.compl, setIntegral_const, smul_eq_mul,
          Measure.real_def, mul_comm]
        calc C * (μ (Metric.closedBall (0 : ℝ≥0) R)ᶜ).toReal
            ≤ C * (ε / (8 * C)) := mul_le_mul_of_nonneg_left (htail_unif x hx_le) hC_pos.le
          _ = ε / 8 := by field_simp [hC_pos.ne']
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 G hG_cont (ε / 8) (by positivity)
  have hpoly_err : ∀ x : ℝ≥0,
      |(∫ y : ℝ≥0, p.eval (Real.exp (-(y : ℝ))) ∂(cbiKernel P hcons t x)) -
        ∫ y : ℝ≥0, G (Real.exp (-(y : ℝ))) ∂(cbiKernel P hcons t x)| ≤ ε / 8 := fun x ↦ by
    let μ := cbiKernel P hcons t x
    let _ := isProbabilityMeasure_cbiKernel P hcons t x
    have hp_int : Integrable (fun y : ℝ≥0 ↦ p.eval (Real.exp (-(y : ℝ)))) μ := by
      simp_rw [Polynomial.eval_eq_sum_range]
      refine integrable_finsetSum _ fun k _ ↦ ?_
      exact (Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (Real.exp_pos _).le k)]
        exact pow_le_one₀ (Real.exp_pos _).le
          (Real.exp_le_one_iff.mpr (by linarith [y.coe_nonneg])))).const_mul _
    have hG_int : Integrable (fun y : ℝ≥0 ↦ G (Real.exp (-(y : ℝ)))) μ := by
      have hχ_c : Continuous χ :=
        continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))
      have hsm : AEStronglyMeasurable (fun y : ℝ≥0 ↦ χ (y : ℝ) * g (y : ℝ)) μ :=
        ((hχ_c.comp NNReal.continuous_coe).mul
          (g.continuous.comp NNReal.continuous_coe)).aestronglyMeasurable
      refine (Integrable.of_bound hsm C
        (Eventually.of_forall fun y ↦ by
          have hχ01 : 0 ≤ χ (y : ℝ) ∧ χ (y : ℝ) ≤ 1 :=
            ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hχ01.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hχ01.2).trans (hg_le (y : ℝ)))).congr
        (Eventually.of_forall fun y ↦ (hG_eval y).symm)
    rw [← integral_sub hp_int hG_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (ε / 8))
      (Eventually.of_forall fun y ↦ ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]
      have hmem : Real.exp (-(y : ℝ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [y.coe_nonneg])⟩
      exact (hp _ hmem).le
    · rw [integral_const, probReal_univ, one_smul]
  have hpoly_cont : Continuous
      (fun x : ℝ≥0 ↦ ∫ y : ℝ≥0, p.eval (Real.exp (-(y : ℝ))) ∂(cbiKernel P hcons t x)) := by
    have hrw : (fun x : ℝ≥0 ↦ ∫ y : ℝ≥0, p.eval (Real.exp (-(y : ℝ))) ∂(cbiKernel P hcons t x)) =
        fun x : ℝ≥0 ↦ ∑ k ∈ Finset.range (p.natDegree + 1),
          p.coeff k * cbiLaplaceFn P hcons t x (k : ℝ) := funext fun x ↦ by
      let _ := isProbabilityMeasure_cbiKernel P hcons t x
      simp_rw [Polynomial.eval_eq_sum_range]
      have hterm_int : ∀ k ∈ Finset.range (p.natDegree + 1),
          Integrable (fun y : ℝ≥0 ↦ p.coeff k * Real.exp (-(y : ℝ)) ^ k)
            (cbiKernel P hcons t x) := fun k _ ↦
        (Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (Real.exp_pos _).le k)]
          exact pow_le_one₀ (Real.exp_pos _).le
            (Real.exp_le_one_iff.mpr (by linarith [y.coe_nonneg])))).const_mul _
      rw [integral_finsetSum _ hterm_int]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      have hpow : (fun y : ℝ≥0 ↦ Real.exp (-(y : ℝ)) ^ k) =
          fun y : ℝ≥0 ↦ Real.exp (-(k : ℝ) * (y : ℝ)) := funext fun y ↦ by
        rw [← Real.exp_natCast_mul]
        exact congrArg Real.exp (by ring)
      rw [hpow, integral_exp_neg_mul_cbiKernel P hcons t x (Nat.cast_nonneg k)]
      rfl
    rw [hrw]
    exact continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (continuous_cbiLaplaceFn_state P hcons t (k : ℝ))
  obtain ⟨δ_p, hδ_p_pos, hδ_p⟩ := Metric.continuousAt_iff.mp (hpoly_cont.continuousAt (x := x₀))
    (ε / 4) (by positivity)
  refine ⟨min 1 δ_p, lt_min zero_lt_one hδ_p_pos, fun x hx ↦ ?_⟩
  have hx_le : (x : ℝ) ≤ (x₀ : ℝ) + 1 := by
    have hlt1 : dist x x₀ < 1 := hx.trans_le (min_le_left _ _)
    rw [NNReal.dist_eq] at hlt1
    linarith [(abs_lt.mp hlt1).2]
  have hp_near : |(∫ y : ℝ≥0, p.eval (Real.exp (-(y : ℝ))) ∂(cbiKernel P hcons t x)) -
      ∫ y : ℝ≥0, p.eval (Real.exp (-(y : ℝ))) ∂(cbiKernel P hcons t x₀)| < ε / 4 := by
    simpa [Real.dist_eq] using hδ_p (hx.trans_le (min_le_right _ _))
  have hc_x := hcut_err x hx_le
  have hc_x₀ := hcut_err x₀ (by linarith)
  have hp_x := hpoly_err x
  have hp_x₀ := hpoly_err x₀
  rw [Real.dist_eq]
  have habs_sub : ∀ u v : ℝ, |u - v| ≤ |u| + |v| := fun u v ↦ by
    simpa [sub_eq_add_neg] using abs_add_le u (-v)
  let e1 : ℝ := (∫ y : ℝ≥0, g (y : ℝ) ∂(cbiKernel P hcons t x)) -
    ∫ y : ℝ≥0, G (Real.exp (-(y : ℝ))) ∂(cbiKernel P hcons t x)
  let e2 : ℝ := (∫ y : ℝ≥0, p.eval (Real.exp (-(y : ℝ))) ∂(cbiKernel P hcons t x)) -
    ∫ y : ℝ≥0, G (Real.exp (-(y : ℝ))) ∂(cbiKernel P hcons t x)
  let e3 : ℝ := (∫ y : ℝ≥0, p.eval (Real.exp (-(y : ℝ))) ∂(cbiKernel P hcons t x)) -
    ∫ y : ℝ≥0, p.eval (Real.exp (-(y : ℝ))) ∂(cbiKernel P hcons t x₀)
  let e4 : ℝ := (∫ y : ℝ≥0, p.eval (Real.exp (-(y : ℝ))) ∂(cbiKernel P hcons t x₀)) -
    ∫ y : ℝ≥0, G (Real.exp (-(y : ℝ))) ∂(cbiKernel P hcons t x₀)
  let e5 : ℝ := (∫ y : ℝ≥0, g (y : ℝ) ∂(cbiKernel P hcons t x₀)) -
    ∫ y : ℝ≥0, G (Real.exp (-(y : ℝ))) ∂(cbiKernel P hcons t x₀)
  have hsplit : (∫ y : ℝ≥0, g (y : ℝ) ∂(cbiKernel P hcons t x)) -
      ∫ y : ℝ≥0, g (y : ℝ) ∂(cbiKernel P hcons t x₀) =
    e1 - e2 + e3 + e4 - e5 := by
    dsimp only [e1, e2, e3, e4, e5]
    ring
  rw [hsplit]
  linarith [habs_sub (e1 - e2 + e3 + e4) e5, abs_add_le (e1 - e2 + e3) e4,
    abs_add_le (e1 - e2) e3, habs_sub e1 e2,
    (hc_x : |e1| ≤ ε / 8), (hp_x : |e2| ≤ ε / 8), (hp_near : |e3| < ε / 4),
    (hp_x₀ : |e4| ≤ ε / 8), (hc_x₀ : |e5| ≤ ε / 8)]

theorem tendsto_integral_exp_neg_cbiKernel_atTop (P : CBIParams) (hcons : P.IsConservative)
    (t : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun x : ℝ ↦ ∫ y : ℝ≥0, Real.exp (-lam * (y : ℝ)) ∂(cbiKernel P hcons t x.toNNReal))
      atTop (𝓝 0) := by
  have hψ_pos : 0 < cbiPsi P hcons t lam := cbiPsi_pos P hcons hlam t
  have hlin : Tendsto (fun x : ℝ ↦ -cbiPhi P hcons t lam + (-cbiPsi P hcons t lam) * x)
      atTop atBot :=
    tendsto_const_nhds.add_atBot
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hψ_pos) tendsto_id)
  have hexp : Tendsto
      (fun x : ℝ ↦ Real.exp (-cbiPhi P hcons t lam + (-cbiPsi P hcons t lam) * x))
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hlin
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [integral_exp_neg_mul_cbiKernel P hcons t x.toNNReal hlam.le, Real.coe_toNNReal x hx]
  exact congrArg Real.exp (by ring)

/-! ### 4. Dynkin Semigroup Identity on Exponential Test Functions -/

private lemma mul_exp_neg_le_inv {c y : ℝ} (hc : 0 < c) (_hy : 0 ≤ y) :
    y * Real.exp (-c * y) ≤ 1 / c := by
  have h1 : c * y ≤ Real.exp (c * y) := by linarith [Real.add_one_le_exp (c * y)]
  have h2 : (c * y) * Real.exp (-c * y) ≤ 1 := by
    calc (c * y) * Real.exp (-c * y)
        ≤ Real.exp (c * y) * Real.exp (-c * y) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by
          rw [← Real.exp_add, show c * y + -c * y = 0 by ring, Real.exp_zero]
  rw [le_div_iff₀' hc]
  linarith

private lemma abs_exp_neg_sub_le_of_ge {m a b : ℝ} (ha : m ≤ a) (hb : m ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ Real.exp (-m) * |a - b| := by
  have hrw : Real.exp (-a) - Real.exp (-b) =
      Real.exp (-m) * (Real.exp (-(a - m)) - Real.exp (-(b - m))) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
    exact congrArg₂ (· - ·) (congrArg Real.exp (by ring)) (congrArg Real.exp (by ring))
  rw [hrw, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hd := abs_exp_neg_sub_le_abs (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  rw [show (a - m) - (b - m) = a - b by ring] at hd
  exact mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le

lemma integrable_cbiGenerator_expNegTest_cbiKernel (P : CBIParams) (hcons : P.IsConservative)
    {lam : ℝ} (hlam : 0 < lam) (s x : ℝ≥0) :
    Integrable (fun y : ℝ≥0 ↦ cbiGenerator P (expNegTest lam) (y : ℝ))
      (cbiKernel P hcons s x) := by
  let _ := isProbabilityMeasure_cbiKernel P hcons s x
  let C : ℝ := |P.branchingMechanism lam| * (1 / lam) + |P.immigrationMechanism lam|
  have hsm : AEStronglyMeasurable
      (fun y : ℝ≥0 ↦ -(P.branchingMechanism lam * (y : ℝ) + P.immigrationMechanism lam) *
        expNegTest lam (y : ℝ)) (cbiKernel P hcons s x) := by
    simp_rw [expNegTest_apply]
    fun_prop
  refine (Integrable.of_bound hsm C (Eventually.of_forall fun y ↦ ?_)).congr
    (Eventually.of_forall fun y ↦ (cbiGenerator_expNegTest P lam (y : ℝ)).symm)
  rw [Real.norm_eq_abs, expNegTest_apply, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
  have htri := abs_add_le (P.branchingMechanism lam * (y : ℝ)) (P.immigrationMechanism lam)
  rw [abs_mul, abs_of_nonneg y.coe_nonneg] at htri
  have hy_exp := mul_exp_neg_le_inv hlam y.coe_nonneg
  have hexp_le1 : Real.exp (-lam * (y : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [y.coe_nonneg])
  dsimp only [C]
  calc |P.branchingMechanism lam * (y : ℝ) + P.immigrationMechanism lam| *
        Real.exp (-lam * (y : ℝ))
      ≤ (|P.branchingMechanism lam| * (y : ℝ) + |P.immigrationMechanism lam|) *
          Real.exp (-lam * (y : ℝ)) :=
        mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
    _ = |P.branchingMechanism lam| * ((y : ℝ) * Real.exp (-lam * (y : ℝ))) +
          |P.immigrationMechanism lam| * Real.exp (-lam * (y : ℝ)) := by ring
    _ ≤ |P.branchingMechanism lam| * (1 / lam) + |P.immigrationMechanism lam| * 1 :=
        add_le_add
          (mul_le_mul_of_nonneg_left hy_exp (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hexp_le1 (abs_nonneg _))
    _ = |P.branchingMechanism lam| * (1 / lam) + |P.immigrationMechanism lam| := by ring

lemma integral_cbiGenerator_expNegTest_eq_deriv (P : CBIParams) (hcons : P.IsConservative)
    {lam : ℝ} (hlam : 0 < lam) (s x : ℝ≥0) :
    ∫ y : ℝ≥0, cbiGenerator P (expNegTest lam) (y : ℝ) ∂(cbiKernel P hcons s x) =
      -(P.immigrationMechanism (cbiPsi P hcons s lam) +
          (x : ℝ) * P.branchingMechanism (cbiPsi P hcons s lam)) *
        Real.exp (-cbiPhi P hcons s lam - (x : ℝ) * cbiPsi P hcons s lam) := by
  let _ := isProbabilityMeasure_cbiKernel P hcons s x
  let h_fn (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hh_pos : ∀ n : ℕ, 0 < h_fn n := fun n ↦ div_pos zero_lt_one (by positivity)
  have hh_tend0 : Tendsto h_fn atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), Eventually.of_forall hh_pos⟩
  have hh_tend_Ici : Tendsto h_fn atTop (𝓝[≥] 0) :=
    hh_tend0.mono_right (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hnn_tend0 : Tendsto (fun n : ℕ ↦ (h_fn n).toNNReal) atTop (𝓝 0) := by
    have h0 := (continuous_real_toNNReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [Real.toNNReal_zero] at h0
  let H : ℝ → ℝ := fun u ↦
    Real.exp (-(∫ r in (0 : ℝ)..u, P.immigrationMechanism (cbiPsiTrajectory P hcons lam r)) -
      (x : ℝ) * cbiPsiTrajectory P hcons lam u)
  have hH_eq : ∀ u : ℝ≥0, H (u : ℝ) =
      Real.exp (-cbiPhi P hcons u lam - (x : ℝ) * cbiPsi P hcons u lam) := fun u ↦ by
    dsimp only [H]
    rw [cbiPsi_def, cbiPhi_of_nonneg P hcons u hlam.le]
  have hH_deriv : HasDerivWithinAt H
      (-(P.immigrationMechanism (cbiPsi P hcons s lam) +
          (x : ℝ) * P.branchingMechanism (cbiPsi P hcons s lam)) * H (s : ℝ))
      (Ici (s : ℝ)) (s : ℝ) := by
    have hspec := cbiPsiTrajectory_spec P hcons hlam.le
    have hF_cont : ContinuousOn
        (fun r ↦ P.immigrationMechanism (cbiPsiTrajectory P hcons lam r)) (Ici 0) :=
      P.continuousOn_immigrationMechanism.comp hspec.2.1.continuousOn fun _ hr ↦ hspec.2.2.1 hr
    let gF : ℝ → ℝ := fun r ↦ P.immigrationMechanism (cbiPsiTrajectory P hcons lam (max 0 r))
    have hgF_cont : Continuous gF :=
      hF_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
    have hd_phi : HasDerivWithinAt
        (fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, P.immigrationMechanism (cbiPsiTrajectory P hcons lam r))
        (P.immigrationMechanism (cbiPsi P hcons s lam)) (Ici (s : ℝ)) (s : ℝ) := by
      refine (((hgF_cont.integral_hasStrictDerivAt 0 (s : ℝ)).hasDerivAt.hasDerivWithinAt
        (s := Ici (s : ℝ))).congr ?_ ?_).congr_deriv ?_
      · intro u (hu : (s : ℝ) ≤ u)
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le (s.coe_nonneg.trans hu)] at hr
        simp [gF, max_eq_right hr.1]
      · refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le s.coe_nonneg] at hr
        simp [gF, max_eq_right hr.1]
      · simp [gF, cbiPsi_def]
    have hd_psi : HasDerivWithinAt (cbiPsiTrajectory P hcons lam)
        (P.branchingMechanism (cbiPsi P hcons s lam)) (Ici (s : ℝ)) (s : ℝ) :=
      (hspec.2.1.hasDerivWithinAt s.coe_nonneg).mono (Ici_subset_Ici.mpr s.coe_nonneg)
    exact ((hd_phi.neg.sub (hd_psi.const_mul (x : ℝ))).exp).congr_deriv (by
      dsimp only [H, Pi.sub_apply, Pi.neg_apply]
      ring)
  have hlhs_lim : Tendsto
      (fun n : ℕ ↦ (H ((s : ℝ) + h_fn n) - H (s : ℝ)) / h_fn n) atTop
      (𝓝 (-(P.immigrationMechanism (cbiPsi P hcons s lam) +
          (x : ℝ) * P.branchingMechanism (cbiPsi P hcons s lam)) * H (s : ℝ))) := by
    rw [hasDerivWithinAt_iff_tendsto_slope] at hH_deriv
    have hshift : Tendsto (fun n : ℕ ↦ (s : ℝ) + h_fn n) atTop
        (𝓝[Ici (s : ℝ) \ {(s : ℝ)}] (s : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by
          have h := (tendsto_const_nhds (x := (s : ℝ))).add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          rwa [add_zero] at h,
          Eventually.of_forall fun n ↦
            ⟨le_add_of_nonneg_right (hh_pos n).le, (lt_add_of_pos_right (s : ℝ) (hh_pos n)).ne'⟩⟩
    refine (hH_deriv.comp hshift).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [slope_def_field, add_sub_cancel_left]
  have hphi_slope : Tendsto (fun n : ℕ ↦ cbiPhi P hcons (h_fn n).toNNReal lam / h_fn n)
      atTop (𝓝 (P.immigrationMechanism lam)) := by
    have hd := hasDerivWithinAt_cbiPhi_zero P hcons hlam.le
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd
    have h0 : Tendsto h_fn atTop (𝓝[Ici (0 : ℝ) \ {0}] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
          Eventually.of_forall fun n ↦ ⟨(hh_pos n).le, (hh_pos n).ne'⟩⟩
    refine (hd.comp h0).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [slope_def_field, cbiPhi_of_nonneg P hcons (h_fn n).toNNReal hlam.le,
      Real.coe_toNNReal _ (hh_pos n).le, intervalIntegral.integral_same, sub_zero, sub_zero]
  have hpsi_slope : Tendsto (fun n : ℕ ↦ (cbiPsi P hcons (h_fn n).toNNReal lam - lam) / h_fn n)
      atTop (𝓝 (P.branchingMechanism lam)) := by
    have hd := hasDerivWithinAt_cbiPsi_zero P hcons hlam.le
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd
    have h0 : Tendsto h_fn atTop (𝓝[Ici (0 : ℝ) \ {0}] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
          Eventually.of_forall fun n ↦ ⟨(hh_pos n).le, (hh_pos n).ne'⟩⟩
    refine (hd.comp h0).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [slope_def_field, cbiPsi_def, Real.coe_toNNReal _ (hh_pos n).le,
      (cbiPsiTrajectory_spec P hcons hlam.le).2.1.apply_zero, sub_zero]
  have hpsi_ge : ∀ᶠ n : ℕ in atTop, lam / 2 ≤ cbiPsi P hcons (h_fn n).toNNReal lam := by
    have hc : Tendsto (fun n : ℕ ↦ cbiPsi P hcons (h_fn n).toNNReal lam) atTop (𝓝 lam) := by
      have h0 := (continuous_cbiPsi_time P hcons hlam.le).tendsto 0
      rw [cbiPsi_zero_time P hcons hlam.le] at h0
      exact h0.comp hnn_tend0
    exact (hc.eventually (Ioi_mem_nhds (half_lt_self hlam))).mono fun _ h ↦ h.le
  have hphi_bd : ∀ᶠ n : ℕ in atTop,
      |cbiPhi P hcons (h_fn n).toNNReal lam / h_fn n| ≤ |P.immigrationMechanism lam| + 1 := by
    refine ((Metric.tendsto_nhds.mp hphi_slope 1 zero_lt_one).mono fun n hn ↦ ?_)
    rw [Real.dist_eq] at hn
    linarith [abs_sub_abs_le_abs_sub (cbiPhi P hcons (h_fn n).toNNReal lam / h_fn n)
      (P.immigrationMechanism lam)]
  have hpsi_bd : ∀ᶠ n : ℕ in atTop,
      |(cbiPsi P hcons (h_fn n).toNNReal lam - lam) / h_fn n| ≤
        |P.branchingMechanism lam| + 1 := by
    refine ((Metric.tendsto_nhds.mp hpsi_slope 1 zero_lt_one).mono fun n hn ↦ ?_)
    rw [Real.dist_eq] at hn
    linarith [abs_sub_abs_le_abs_sub ((cbiPsi P hcons (h_fn n).toNNReal lam - lam) / h_fn n)
      (P.branchingMechanism lam)]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hpsi_ge.and (hphi_bd.and hpsi_bd))
  let q_fn (m : ℕ) (y : ℝ≥0) : ℝ :=
    (Real.exp (-cbiPhi P hcons (h_fn (m + N₀)).toNNReal lam -
        (y : ℝ) * cbiPsi P hcons (h_fn (m + N₀)).toNNReal lam) -
      Real.exp (-lam * (y : ℝ))) / h_fn (m + N₀)
  let M_dom : ℝ := (|P.immigrationMechanism lam| + 1) +
    (2 / lam) * (|P.branchingMechanism lam| + 1)
  have hrhs_lim : Tendsto (fun m : ℕ ↦ ∫ y : ℝ≥0, q_fn m y ∂(cbiKernel P hcons s x)) atTop
      (𝓝 (∫ y : ℝ≥0, cbiGenerator P (expNegTest lam) (y : ℝ) ∂(cbiKernel P hcons s x))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_dom)
      (fun m ↦ by
        dsimp only [q_fn]
        fun_prop)
      (integrable_const M_dom)
      (fun m ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ ?_)
    · obtain ⟨hge_m, hphi_m, hpsi_m⟩ := hN₀ (m + N₀) (Nat.le_add_left N₀ m)
      dsimp only [q_fn]
      have hh_p : 0 < h_fn (m + N₀) := hh_pos (m + N₀)
      have ha_ge : (lam / 2) * (y : ℝ) ≤
          cbiPhi P hcons (h_fn (m + N₀)).toNNReal lam +
            (y : ℝ) * cbiPsi P hcons (h_fn (m + N₀)).toNNReal lam := by
        have hm := mul_le_mul_of_nonneg_left hge_m y.coe_nonneg
        linarith [cbiPhi_nonneg P hcons (h_fn (m + N₀)).toNNReal lam]
      have hb_ge : (lam / 2) * (y : ℝ) ≤ lam * (y : ℝ) := by nlinarith [y.coe_nonneg]
      have hexp_sub := abs_exp_neg_sub_le_of_ge ha_ge hb_ge
      rw [show -(cbiPhi P hcons (h_fn (m + N₀)).toNNReal lam +
            (y : ℝ) * cbiPsi P hcons (h_fn (m + N₀)).toNNReal lam) =
          -cbiPhi P hcons (h_fn (m + N₀)).toNNReal lam -
            (y : ℝ) * cbiPsi P hcons (h_fn (m + N₀)).toNNReal lam by ring,
        show -(lam * (y : ℝ)) = -lam * (y : ℝ) by ring] at hexp_sub
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hh_p]
      have hquot : |(cbiPhi P hcons (h_fn (m + N₀)).toNNReal lam +
            (y : ℝ) * cbiPsi P hcons (h_fn (m + N₀)).toNNReal lam) - lam * (y : ℝ)| /
            h_fn (m + N₀) ≤
          |cbiPhi P hcons (h_fn (m + N₀)).toNNReal lam / h_fn (m + N₀)| +
            (y : ℝ) * |(cbiPsi P hcons (h_fn (m + N₀)).toNNReal lam - lam) / h_fn (m + N₀)| := by
        have hnum : |(cbiPhi P hcons (h_fn (m + N₀)).toNNReal lam +
              (y : ℝ) * cbiPsi P hcons (h_fn (m + N₀)).toNNReal lam) - lam * (y : ℝ)| ≤
            |cbiPhi P hcons (h_fn (m + N₀)).toNNReal lam| +
              (y : ℝ) * |cbiPsi P hcons (h_fn (m + N₀)).toNNReal lam - lam| := by
          rw [show (cbiPhi P hcons (h_fn (m + N₀)).toNNReal lam +
                (y : ℝ) * cbiPsi P hcons (h_fn (m + N₀)).toNNReal lam) - lam * (y : ℝ) =
              cbiPhi P hcons (h_fn (m + N₀)).toNNReal lam +
                (y : ℝ) * (cbiPsi P hcons (h_fn (m + N₀)).toNNReal lam - lam) by ring]
          have htri := abs_add_le (cbiPhi P hcons (h_fn (m + N₀)).toNNReal lam)
            ((y : ℝ) * (cbiPsi P hcons (h_fn (m + N₀)).toNNReal lam - lam))
          rwa [abs_mul, abs_of_nonneg y.coe_nonneg] at htri
        have hdiv := div_le_div_of_nonneg_right hnum hh_p.le
        rw [add_div, mul_div_assoc] at hdiv
        rw [abs_div (cbiPhi P hcons (h_fn (m + N₀)).toNNReal lam) (h_fn (m + N₀)),
          abs_div (cbiPsi P hcons (h_fn (m + N₀)).toNNReal lam - lam) (h_fn (m + N₀)),
          abs_of_pos hh_p]
        exact hdiv
      have hy_exp : (y : ℝ) * Real.exp (-((lam / 2) * (y : ℝ))) ≤ 2 / lam := by
        have h1 : (y : ℝ) * Real.exp (-(lam / 2) * (y : ℝ)) ≤ 2 / lam := by
          simpa [one_div_div] using mul_exp_neg_le_inv (half_pos hlam) y.coe_nonneg
        rwa [show -(lam / 2) * (y : ℝ) = -((lam / 2) * (y : ℝ)) by ring] at h1
      have hexp_le1 : Real.exp (-((lam / 2) * (y : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [y.coe_nonneg])
      calc |Real.exp (-cbiPhi P hcons (h_fn (m + N₀)).toNNReal lam -
              (y : ℝ) * cbiPsi P hcons (h_fn (m + N₀)).toNNReal lam) -
            Real.exp (-lam * (y : ℝ))| / h_fn (m + N₀)
          ≤ (Real.exp (-((lam / 2) * (y : ℝ))) *
              |(cbiPhi P hcons (h_fn (m + N₀)).toNNReal lam +
                (y : ℝ) * cbiPsi P hcons (h_fn (m + N₀)).toNNReal lam) - lam * (y : ℝ)|) /
              h_fn (m + N₀) := div_le_div_of_nonneg_right hexp_sub hh_p.le
        _ = Real.exp (-((lam / 2) * (y : ℝ))) *
              (|(cbiPhi P hcons (h_fn (m + N₀)).toNNReal lam +
                (y : ℝ) * cbiPsi P hcons (h_fn (m + N₀)).toNNReal lam) - lam * (y : ℝ)| /
                h_fn (m + N₀)) := mul_div_assoc _ _ _
        _ ≤ Real.exp (-((lam / 2) * (y : ℝ))) *
              ((|P.immigrationMechanism lam| + 1) +
                (y : ℝ) * (|P.branchingMechanism lam| + 1)) :=
            mul_le_mul_of_nonneg_left
              (hquot.trans (add_le_add hphi_m
                (mul_le_mul_of_nonneg_left hpsi_m y.coe_nonneg)))
              (Real.exp_pos _).le
        _ = Real.exp (-((lam / 2) * (y : ℝ))) * (|P.immigrationMechanism lam| + 1) +
              ((y : ℝ) * Real.exp (-((lam / 2) * (y : ℝ)))) *
                (|P.branchingMechanism lam| + 1) := by ring
        _ ≤ 1 * (|P.immigrationMechanism lam| + 1) +
              (2 / lam) * (|P.branchingMechanism lam| + 1) :=
            add_le_add
              (mul_le_mul_of_nonneg_right hexp_le1 (by positivity))
              (mul_le_mul_of_nonneg_right hy_exp (by positivity))
        _ = M_dom := by
            dsimp only [M_dom]
            ring
    · have h_arg_slope : Tendsto
          (fun n : ℕ ↦ (-cbiPhi P hcons (h_fn n).toNNReal lam -
              (y : ℝ) * (cbiPsi P hcons (h_fn n).toNNReal lam - lam)) / h_fn n)
          atTop (𝓝 (-(P.branchingMechanism lam * (y : ℝ) + P.immigrationMechanism lam))) := by
        have h1 := hphi_slope.neg.sub (hpsi_slope.const_mul (y : ℝ))
        rw [show -P.immigrationMechanism lam - (y : ℝ) * P.branchingMechanism lam =
            -(P.branchingMechanism lam * (y : ℝ) + P.immigrationMechanism lam) by ring] at h1
        exact h1.congr fun n ↦ by ring
      have h_arg_zero : Tendsto
          (fun n : ℕ ↦ -cbiPhi P hcons (h_fn n).toNNReal lam -
            (y : ℝ) * (cbiPsi P hcons (h_fn n).toNNReal lam - lam))
          atTop (𝓝 0) := by
        have hc_phi : Tendsto (fun n : ℕ ↦ cbiPhi P hcons (h_fn n).toNNReal lam) atTop (𝓝 0) := by
          have h0 := (continuous_cbiPhi_time P hcons hlam.le).tendsto 0
          rw [cbiPhi_zero_time] at h0
          exact h0.comp hnn_tend0
        have hc_psi : Tendsto (fun n : ℕ ↦ cbiPsi P hcons (h_fn n).toNNReal lam - lam)
            atTop (𝓝 0) := by
          have h0 := (continuous_cbiPsi_time P hcons hlam.le).tendsto 0
          rw [cbiPsi_zero_time P hcons hlam.le] at h0
          simpa using (h0.comp hnn_tend0).sub_const lam
        simpa using hc_phi.neg.sub (hc_psi.const_mul (y : ℝ))
      have hexp_d : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
      have h_exp_quot : Tendsto
          (fun u : ℝ ↦ if u = 0 then (1 : ℝ) else (Real.exp u - 1) / u) (𝓝 0) (𝓝 1) := by
        rw [hasDerivAt_iff_tendsto_slope] at hexp_d
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hexp_d ε hε
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with u hu
        by_cases hu0 : u = 0
        · simpa [hu0] using hε
        · have hd := h hu0 hu
          simpa [hu0, slope_def_field] using hd
      let u_fn (n : ℕ) : ℝ := -cbiPhi P hcons (h_fn n).toNNReal lam -
        (y : ℝ) * (cbiPsi P hcons (h_fn n).toNNReal lam - lam)
      have hprod_lim : Tendsto
          (fun n : ℕ ↦ Real.exp (-lam * (y : ℝ)) *
            ((if u_fn n = 0 then (1 : ℝ) else (Real.exp (u_fn n) - 1) / u_fn n) *
              (u_fn n / h_fn n)))
          atTop (𝓝 (cbiGenerator P (expNegTest lam) (y : ℝ))) := by
        have h1 := ((h_exp_quot.comp h_arg_zero).mul h_arg_slope).const_mul
          (Real.exp (-lam * (y : ℝ)))
        rw [one_mul] at h1
        rw [show cbiGenerator P (expNegTest lam) (y : ℝ) =
            Real.exp (-lam * (y : ℝ)) *
              (-(P.branchingMechanism lam * (y : ℝ) + P.immigrationMechanism lam)) by
          rw [cbiGenerator_expNegTest, expNegTest_apply, mul_comm
            (-(P.branchingMechanism lam * (y : ℝ) + P.immigrationMechanism lam))]]
        exact h1
      refine (hprod_lim.comp (tendsto_add_atTop_nat N₀)).congr fun m ↦ ?_
      dsimp only [Function.comp_apply, q_fn]
      have hh_ne : h_fn (m + N₀) ≠ 0 := (hh_pos (m + N₀)).ne'
      have hexp_split : Real.exp (-cbiPhi P hcons (h_fn (m + N₀)).toNNReal lam -
            (y : ℝ) * cbiPsi P hcons (h_fn (m + N₀)).toNNReal lam) =
          Real.exp (-lam * (y : ℝ)) * Real.exp (u_fn (m + N₀)) := by
        dsimp only [u_fn]
        rw [← Real.exp_add]
        exact congrArg Real.exp (by ring)
      rw [hexp_split]
      by_cases hu0 : u_fn (m + N₀) = 0
      · simp [hu0]
      · simp only [hu0, ↓reduceIte]
        field_simp [hu0, hh_ne]
  have hmatch : ∀ m : ℕ,
      ∫ y : ℝ≥0, q_fn m y ∂(cbiKernel P hcons s x) =
        (H ((s : ℝ) + h_fn (m + N₀)) - H (s : ℝ)) / h_fn (m + N₀) := fun m ↦ by
    let hm_nn : ℝ≥0 := (h_fn (m + N₀)).toNNReal
    have hcoe_hm : (hm_nn : ℝ) = h_fn (m + N₀) := Real.coe_toNNReal _ (hh_pos (m + N₀)).le
    have hck := congrArg
      (fun κ : Kernel ℝ≥0 ℝ≥0 ↦ ∫ z : ℝ≥0, Real.exp (-lam * (z : ℝ)) ∂(κ x))
      (cbiKernel_add P hcons s hm_nn)
    let _ := isMarkovKernel_cbiKernel P hcons s
    let _ := isMarkovKernel_cbiKernel P hcons hm_nn
    have hf_int : Integrable (fun z : ℝ≥0 ↦ Real.exp (-lam * (z : ℝ)))
        (((cbiKernel P hcons hm_nn) ∘ₖ (cbiKernel P hcons s)) x) :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [z.coe_nonneg]))
    rw [integral_exp_neg_mul_cbiKernel P hcons (s + hm_nn) x hlam.le,
      Kernel.integral_comp hf_int] at hck
    simp_rw [integral_exp_neg_mul_cbiKernel P hcons hm_nn _ hlam.le] at hck
    have hH_add : H ((s : ℝ) + h_fn (m + N₀)) =
        Real.exp (-cbiPhi P hcons (s + hm_nn) lam - (x : ℝ) * cbiPsi P hcons (s + hm_nn) lam) := by
      rw [← hcoe_hm, ← NNReal.coe_add, hH_eq (s + hm_nn)]
    have hi1 : Integrable
        (fun y : ℝ≥0 ↦ Real.exp (-cbiPhi P hcons hm_nn lam - (y : ℝ) * cbiPsi P hcons hm_nn lam))
        (cbiKernel P hcons s x) :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr
          (by nlinarith [cbiPhi_nonneg P hcons hm_nn lam, cbiPsi_nonneg P hcons hm_nn lam,
            y.coe_nonneg]))
    have hi2 : Integrable (fun y : ℝ≥0 ↦ Real.exp (-lam * (y : ℝ))) (cbiKernel P hcons s x) :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [y.coe_nonneg]))
    dsimp only [q_fn]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_sub hi1 hi2, ← hck,
      integral_exp_neg_mul_cbiKernel P hcons s x hlam.le, ← hH_add, ← hH_eq s]
  have hlhs_sub : Tendsto
      (fun m : ℕ ↦ (H ((s : ℝ) + h_fn (m + N₀)) - H (s : ℝ)) / h_fn (m + N₀)) atTop
      (𝓝 (-(P.immigrationMechanism (cbiPsi P hcons s lam) +
          (x : ℝ) * P.branchingMechanism (cbiPsi P hcons s lam)) *
        Real.exp (-cbiPhi P hcons s lam - (x : ℝ) * cbiPsi P hcons s lam))) := by
    rw [← hH_eq s]
    exact hlhs_lim.comp (tendsto_add_atTop_nat N₀)
  simp_rw [hmatch] at hrhs_lim
  exact tendsto_nhds_unique hrhs_lim hlhs_sub

theorem integral_cbiGenerator_expNegTest_cbiKernel (P : CBIParams) (hcons : P.IsConservative)
    {lam : ℝ} (hlam : 0 < lam) (t x : ℝ≥0) :
    (∫ y : ℝ≥0, expNegTest lam (y : ℝ) ∂(cbiKernel P hcons t x)) - expNegTest lam (x : ℝ) =
      ∫ s in (0 : ℝ)..(t : ℝ),
        ∫ y : ℝ≥0, cbiGenerator P (expNegTest lam) (y : ℝ)
          ∂(cbiKernel P hcons s.toNNReal x) := by
  let H : ℝ → ℝ := fun u ↦
    Real.exp (-(∫ r in (0 : ℝ)..u, P.immigrationMechanism (cbiPsiTrajectory P hcons lam r)) -
      (x : ℝ) * cbiPsiTrajectory P hcons lam u)
  let dH : ℝ → ℝ := fun u ↦
    -(P.immigrationMechanism (cbiPsi P hcons u.toNNReal lam) +
        (x : ℝ) * P.branchingMechanism (cbiPsi P hcons u.toNNReal lam)) *
      Real.exp (-cbiPhi P hcons u.toNNReal lam - (x : ℝ) * cbiPsi P hcons u.toNNReal lam)
  have hspec := cbiPsiTrajectory_spec P hcons hlam.le
  have hH_cont : ContinuousOn H (Icc 0 (t : ℝ)) := by
    have hF_cont : ContinuousOn
        (fun r ↦ P.immigrationMechanism (cbiPsiTrajectory P hcons lam r)) (Ici 0) :=
      P.continuousOn_immigrationMechanism.comp hspec.2.1.continuousOn fun _ hr ↦ hspec.2.2.1 hr
    let gF : ℝ → ℝ := fun r ↦ P.immigrationMechanism (cbiPsiTrajectory P hcons lam (max 0 r))
    have hgF_cont : Continuous gF :=
      hF_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
    have hprim : ContinuousOn
        (fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, P.immigrationMechanism (cbiPsiTrajectory P hcons lam r))
        (Icc 0 (t : ℝ)) :=
      ((intervalIntegral.continuous_primitive (fun u v ↦ hgF_cont.intervalIntegrable u v) 0)
        |>.continuousOn).congr fun u hu ↦ intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le hu.1] at hr
          simp [gF, max_eq_right hr.1]
    exact Real.continuous_exp.comp_continuousOn
      (hprim.neg.sub (continuousOn_const.mul (hspec.2.1.continuousOn_Icc (t : ℝ))))
  have hH_deriv : ∀ u ∈ Ioo 0 (t : ℝ), HasDerivAt H (dH u) u := fun u hu ↦ by
    have hF_cont : ContinuousOn
        (fun r ↦ P.immigrationMechanism (cbiPsiTrajectory P hcons lam r)) (Ici 0) :=
      P.continuousOn_immigrationMechanism.comp hspec.2.1.continuousOn fun _ hr ↦ hspec.2.2.1 hr
    let gF : ℝ → ℝ := fun r ↦ P.immigrationMechanism (cbiPsiTrajectory P hcons lam (max 0 r))
    have hgF_cont : Continuous gF :=
      hF_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
    have hd_phi : HasDerivAt
        (fun v : ℝ ↦ ∫ r in (0 : ℝ)..v, P.immigrationMechanism (cbiPsiTrajectory P hcons lam r))
        (P.immigrationMechanism (cbiPsi P hcons u.toNNReal lam)) u := by
      have hd0 := (hgF_cont.integral_hasStrictDerivAt 0 u).hasDerivAt
      have hev : (fun v : ℝ ↦ ∫ r in (0 : ℝ)..v, gF r) =ᶠ[𝓝 u]
          fun v : ℝ ↦ ∫ r in (0 : ℝ)..v,
            P.immigrationMechanism (cbiPsiTrajectory P hcons lam r) := by
        filter_upwards [Ioi_mem_nhds hu.1] with v hv
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hv.le] at hr
        simp [gF, max_eq_right hr.1]
      have hg_eq : gF u = P.immigrationMechanism (cbiPsi P hcons u.toNNReal lam) := by
        dsimp only [gF]
        rw [cbiPsi_def, max_eq_right hu.1.le, Real.coe_toNNReal u hu.1.le]
      exact (hd0.congr_of_eventuallyEq hev.symm).congr_deriv hg_eq
    have hd_psi : HasDerivAt (cbiPsiTrajectory P hcons lam)
        (P.branchingMechanism (cbiPsi P hcons u.toNNReal lam)) u := by
      have hd0 := hspec.2.1.hasDerivAt hu.1
      rw [cbiPsi_def, Real.coe_toNNReal u hu.1.le]
      exact hd0
    refine ((hd_phi.neg.sub (hd_psi.const_mul (x : ℝ))).exp).congr_deriv ?_
    dsimp only [H, dH, Pi.sub_apply, Pi.neg_apply]
    rw [cbiPhi_of_nonneg P hcons u.toNNReal hlam.le, cbiPsi_def, Real.coe_toNNReal u hu.1.le]
    ring
  have hdH_cont : Continuous dH := by
    have hc_psi : Continuous (fun u : ℝ ↦ cbiPsi P hcons u.toNNReal lam) :=
      (continuous_cbiPsi_time P hcons hlam.le).comp continuous_real_toNNReal
    have hc_phi : Continuous (fun u : ℝ ↦ cbiPhi P hcons u.toNNReal lam) :=
      (continuous_cbiPhi_time P hcons hlam.le).comp continuous_real_toNNReal
    exact ((P.continuousOn_immigrationMechanism.comp_continuous hc_psi
      fun u ↦ cbiPsi_nonneg P hcons u.toNNReal lam).add
      (continuous_const.mul (P.continuousOn_branchingMechanism.comp_continuous hc_psi
        fun u ↦ cbiPsi_nonneg P hcons u.toNNReal lam))).neg.mul
      (Real.continuous_exp.comp (hc_phi.neg.sub (continuous_const.mul hc_psi)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg
    hH_cont hH_deriv (hdH_cont.intervalIntegrable 0 (t : ℝ))
  have hcongr_int : ∫ s in (0 : ℝ)..(t : ℝ),
        ∫ y : ℝ≥0, cbiGenerator P (expNegTest lam) (y : ℝ) ∂(cbiKernel P hcons s.toNNReal x) =
      ∫ s in (0 : ℝ)..(t : ℝ), dH s :=
    intervalIntegral.integral_congr fun s _ ↦
      integral_cbiGenerator_expNegTest_eq_deriv P hcons hlam s.toNNReal x
  rw [hcongr_int, hftc]
  dsimp only [H]
  rw [intervalIntegral.integral_same, neg_zero, zero_sub, hspec.2.1.apply_zero,
    ← cbiPhi_of_nonneg P hcons t hlam.le, ← cbiPsi_def, expNegTest_apply]
  have hexp_t : ∫ y : ℝ≥0, expNegTest lam (y : ℝ) ∂(cbiKernel P hcons t x) =
      Real.exp (-cbiPhi P hcons t lam - (x : ℝ) * cbiPsi P hcons t lam) := by
    simp_rw [expNegTest_apply]
    exact integral_exp_neg_mul_cbiKernel P hcons t x hlam.le
  rw [hexp_t]
  exact congrArg (fun z ↦ _ - z) (congrArg Real.exp (by ring))

end ProbabilityTheory

end
