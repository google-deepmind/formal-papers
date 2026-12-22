module

public import PaperLib.Probability.Queueing.PollaczekKhinchin
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Residual Service Theory of the State-Dependent $M_n/G/1$ Queue

This module develops the measure-theoretic and Laplace-analytic theory of the conditional residual
service time in a single-server queue with state-dependent Poisson arrival rates $\lambda_n > 0$
and general positive service-time distribution $\nu$, under standard Lean axioms:

1. **Service Laplace–Stieltjes bounds and analyticity**: positivity, strict sub-unity bound
   $G^*(s) < 1$ for $s > 0$, antitonicity on $[0, \infty)$, smooth $C^\infty$ regularity on
   $(0, \infty)$, and $k$-th iterated derivative integral representation.
2. **Exponentially tilted residual operator and measure recursion**: the exponentially tilted
   residual integral operator `tiltedResidualOp`, pushforward excess measures
   `tiltedExcessKernelMeasure` and `tiltedExcessMeasure`, the conditional residual service-time
   measure recursion `mnG1ResidualMeasure`, and Lebesgue density recursion `mnG1ResidualDensity`.
3. **Laplace–Stieltjes transform recursion and equal-rate derivatives**: closed-form recursion for
   `mnG1ResidualLaplace` at $s \ne \lambda_{n+1}$, equal-rate evaluation at $s = \lambda_{n+1}$,
   and $k$-th iterated derivative recursion at $s = \lambda_{n+1}$.

## Main declarations

* `ProbabilityTheory.serviceLaplace_zero_of_prob`,
  `ProbabilityTheory.serviceLaplace_pos_of_Iic_zero`,
  `ProbabilityTheory.serviceLaplace_lt_one_of_Iic_zero`,
  `ProbabilityTheory.serviceLaplace_antitone_of_Iic_zero`,
  `ProbabilityTheory.contDiffOn_serviceLaplace_Ioi`,
  `ProbabilityTheory.iteratedDeriv_serviceLaplace`, `ProbabilityTheory.deriv_serviceLaplace`.
* `ProbabilityTheory.tiltedResidualOp`, `ProbabilityTheory.tiltedExcessKernelMeasure`,
  `ProbabilityTheory.tiltedExcessMeasure`, `ProbabilityTheory.mnG1ResidualMeasure`,
  `ProbabilityTheory.mnG1ResidualDensity`, `ProbabilityTheory.mnG1ResidualLaplace`.
* `ProbabilityTheory.tiltedResidualOp_mono_right`,
  `ProbabilityTheory.tiltedResidualOp_mono_rate`,
  `ProbabilityTheory.tiltedResidualOp_mono_fun`,
  `ProbabilityTheory.integral_tiltedExcessMeasure`,
  `ProbabilityTheory.integral_mnG1ResidualMeasure_succ`.
* `ProbabilityTheory.mnG1ResidualLaplace_succ_of_ne`,
  `ProbabilityTheory.iteratedDeriv_mnG1ResidualLaplace_succ_self`,
  `ProbabilityTheory.mnG1ResidualLaplace_succ_self`.

## References

* Chaaben Kouki, Melvin Drent, Collin Drent, Mohamed Zied Babai, *Dedicated maintenance and
  repair shop control for spare parts networks*, arXiv:2308.12640 (2023) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Service Laplace–Stieltjes Bounds and Analyticity -/

section ServiceLaplace

private lemma ae_pos_of_Iic_zero {μ : Measure ℝ} (hsupp : μ (Set.Iic 0) = 0) :
    ∀ᵐ x ∂μ, 0 < x := by
  rw [ae_iff, show {x : ℝ | ¬ (0 : ℝ) < x} = Set.Iic 0 by ext x; simp]
  exact hsupp

private lemma ae_nonneg_of_Iic_zero {μ : Measure ℝ} (hsupp : μ (Set.Iic 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  filter_upwards [ae_pos_of_Iic_zero hsupp] with x hx using hx.le

private lemma integrable_exp_neg_of_Iic_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Iic 0) = 0) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x ↦ Real.exp (-(s * x))) μ := by
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [ae_nonneg_of_Iic_zero hsupp] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hs hx)

private lemma serviceLaplace_eq_mgf_neg (μ : Measure ℝ) :
    serviceLaplace μ = mgf (fun x : ℝ ↦ -x) μ := by
  ext s
  simp only [serviceLaplace_apply, mgf, mul_neg]

private lemma mem_interior_integrableExpSet_neg {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Iic 0) = 0) {s : ℝ} (hs : 0 < s) :
    s ∈ interior (integrableExpSet (fun x : ℝ ↦ -x) μ) := by
  have hsub : Set.Ioi (0 : ℝ) ⊆ integrableExpSet (fun x : ℝ ↦ -x) μ := by
    intro t ht
    change Integrable (fun x ↦ Real.exp (t * -x)) μ
    simpa only [mul_neg] using integrable_exp_neg_of_Iic_zero hsupp (Set.mem_Ioi.mp ht).le
  exact interior_maximal hsub isOpen_Ioi hs

/-- At $s = 0$, the Laplace–Stieltjes transform of any probability measure equals $1$. -/
theorem serviceLaplace_zero_of_prob (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    serviceLaplace ν 0 = 1 := by
  simp [serviceLaplace_apply]

/-- For a probability measure $\nu$ supported on $(0, \infty)$ and $s \ge 0$,
`serviceLaplace ν s` is strictly positive. -/
theorem serviceLaplace_pos_of_Iic_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {s : ℝ} (hs : 0 ≤ s) :
    0 < serviceLaplace ν s := by
  rw [serviceLaplace_apply, integral_pos_iff_support_of_nonneg (fun x ↦ (Real.exp_pos _).le)
    (integrable_exp_neg_of_Iic_zero hsupp hs)]
  have hsup : Function.support (fun x : ℝ ↦ Real.exp (-(s * x))) = Set.univ := by
    ext x; simp [(Real.exp_pos _).ne']
  rw [hsup, measure_univ]
  exact zero_lt_one

/-- For a probability measure $\nu$ supported on $(0, \infty)$ and $s > 0$,
`serviceLaplace ν s < 1`. -/
theorem serviceLaplace_lt_one_of_Iic_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {s : ℝ} (hs : 0 < s) :
    serviceLaplace ν s < 1 := by
  have hint := integrable_exp_neg_of_Iic_zero hsupp hs.le
  have hsub : 1 - serviceLaplace ν s = ∫ x, (1 - Real.exp (-(s * x))) ∂ν := by
    rw [serviceLaplace_apply, integral_sub (integrable_const 1) hint, integral_const,
      probReal_univ, one_smul]
  suffices hpos : 0 < 1 - serviceLaplace ν s by linarith
  rw [hsub, integral_pos_iff_support_of_nonneg_ae]
  · have hsub_Ioi : Set.Ioi (0 : ℝ) ⊆ Function.support (fun x : ℝ ↦ 1 - Real.exp (-(s * x))) := by
      intro x (hx : 0 < x)
      rw [Function.mem_support, sub_ne_zero]
      exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hs hx))).ne'
    have hmeas_Ioi : ν (Set.Ioi 0) = 1 := by
      rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top ν _), hsupp,
        measure_univ, tsub_zero]
    exact zero_lt_one.trans_le (hmeas_Ioi ▸ measure_mono hsub_Ioi)
  · filter_upwards [ae_nonneg_of_Iic_zero hsupp] with x hx
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hx)))
  · exact (integrable_const 1).sub hint

/-- For any finite measure $\nu$ supported on $(0, \infty)$, `serviceLaplace ν` is antitone on
$[0, \infty)$. -/
theorem serviceLaplace_antitone_of_Iic_zero {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) :
    AntitoneOn (serviceLaplace ν) (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  rw [serviceLaplace_apply, serviceLaplace_apply]
  refine integral_mono_ae (integrable_exp_neg_of_Iic_zero hsupp hs₂)
    (integrable_exp_neg_of_Iic_zero hsupp hs₁) ?_
  filter_upwards [ae_nonneg_of_Iic_zero hsupp] with x hx
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hle hx))

/-- Smoothness (and real-analyticity) of `serviceLaplace μ` on $(0, \infty)$ for any finite
measure $\mu$ supported on $(0, \infty)$. -/
theorem contDiffOn_serviceLaplace_Ioi {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Iic 0) = 0) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (serviceLaplace μ) (Set.Ioi 0) := by
  rw [serviceLaplace_eq_mgf_neg]
  exact (analyticOnNhd_mgf.mono fun s hs ↦
    mem_interior_integrableExpSet_neg hsupp hs).contDiffOn isOpen_Ioi.uniqueDiffOn

/-- Integral representation of the $k$-th derivative of `serviceLaplace μ` at any $s > 0$. -/
theorem iteratedDeriv_serviceLaplace {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Iic 0) = 0) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv k (serviceLaplace μ) s = ∫ x, (-x) ^ k * Real.exp (-(s * x)) ∂μ := by
  rw [serviceLaplace_eq_mgf_neg,
    iteratedDeriv_mgf (mem_interior_integrableExpSet_neg hsupp hs) k]
  simp only [mul_neg]

/-- Integral representation of the first derivative of `serviceLaplace μ` at any $s > 0$. -/
theorem deriv_serviceLaplace {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Iic 0) = 0) {s : ℝ} (hs : 0 < s) :
    deriv (serviceLaplace μ) s = ∫ x, (-x) * Real.exp (-(s * x)) ∂μ := by
  rw [← iteratedDeriv_one, iteratedDeriv_serviceLaplace hsupp 1 hs]
  simp only [pow_one]

private lemma integrable_neg_pow_mul_exp_of_Iic_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Iic 0) = 0) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x ↦ (-x) ^ k * Real.exp (-(s * x))) μ := by
  simpa only [mul_neg] using integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (mem_interior_integrableExpSet_neg hsupp hs) k

end ServiceLaplace

/-! ### 2. Exponentially Tilted Residual Operator and Measure Recursion -/

section TiltedResidual

/-- The exponentially tilted residual integral operator
$(\mathcal{T}_\lambda f)(y) = \mathbf{1}_{y > 0} \int_0^y \lambda e^{-\lambda(y - x)} f(x)
\,\mathrm{d}x$. -/
def tiltedResidualOp (lam : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ≤ 0 then 0 else ∫ x in Set.Ioo 0 y, lam * Real.exp (-(lam * (y - x))) * f x

lemma tiltedResidualOp_def (lam : ℝ) (f : ℝ → ℝ) :
    tiltedResidualOp lam f = fun y ↦
      if y ≤ 0 then 0 else ∫ x in Set.Ioo 0 y, lam * Real.exp (-(lam * (y - x))) * f x := by
  ext y; unfold tiltedResidualOp; rfl

@[simp, grind =]
lemma tiltedResidualOp_apply (lam : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    tiltedResidualOp lam f y =
      if y ≤ 0 then 0 else ∫ x in Set.Ioo 0 y, lam * Real.exp (-(lam * (y - x))) * f x :=
  congrFun (tiltedResidualOp_def lam f) y

private lemma tiltedResidualOp_of_nonpos (lam : ℝ) (f : ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) :
    tiltedResidualOp lam f y = 0 := by
  rw [tiltedResidualOp_apply, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

private lemma tiltedResidualOp_of_pos (lam : ℝ) (f : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    tiltedResidualOp lam f y = ∫ x in Set.Ioo 0 y, lam * Real.exp (-(lam * (y - x))) * f x := by
  rw [tiltedResidualOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd hy (not_lt.mpr h)]

private lemma tiltedResidualOp_eq_intervalIntegral (lam : ℝ) (f : ℝ → ℝ) {y : ℝ} (hy : 0 ≤ y) :
    tiltedResidualOp lam f y = ∫ x in (0 : ℝ)..y, lam * Real.exp (-(lam * (y - x))) * f x := by
  rcases eq_or_lt_of_le hy with rfl | hpos
  · rw [tiltedResidualOp_of_nonpos lam f le_rfl, intervalIntegral.integral_same]
  · rw [tiltedResidualOp_of_pos lam f hpos, intervalIntegral.integral_of_le hy,
      ← integral_Ioc_eq_integral_Ioo]

/-- Evaluation of `tiltedResidualOp` on the constant function `1`. -/
theorem tiltedResidualOp_const_one {lam y : ℝ} (hy : 0 ≤ y) :
    tiltedResidualOp lam (fun _ ↦ 1) y = 1 - Real.exp (-(lam * y)) := by
  rw [tiltedResidualOp_eq_intervalIntegral lam _ hy]
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) y,
      HasDerivAt (fun t ↦ Real.exp (-(lam * (y - t))))
        (lam * Real.exp (-(lam * (y - x))) * 1) x := by
    intro x _
    have h1 : HasDerivAt (fun t ↦ -(lam * (y - t))) lam x := by
      have ha : HasDerivAt (fun t : ℝ ↦ y - t) (-1) x := (hasDerivAt_id x).const_sub y
      have hb : HasDerivAt (fun t : ℝ ↦ -(lam * (y - t))) (-(lam * (-1))) x :=
        (ha.const_mul lam).neg
      convert hb using 1; ring
    have h2 : HasDerivAt (fun t ↦ Real.exp (-(lam * (y - t))))
        (Real.exp (-(lam * (y - x))) * lam) x := h1.exp
    convert h2 using 1; ring
  have hint : IntervalIntegrable (fun x ↦ lam * Real.exp (-(lam * (y - x))) * 1) volume 0 y :=
    Continuous.intervalIntegrable (by fun_prop) 0 y
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp

/-- Evaluation of `tiltedResidualOp` on `x ↦ exp(-(s * x))` when `s ≠ lam`. -/
theorem tiltedResidualOp_exp_of_ne {lam s y : ℝ} (hne : s ≠ lam) (hy : 0 ≤ y) :
    tiltedResidualOp lam (fun x ↦ Real.exp (-(s * x))) y =
      (lam / (s - lam)) * (Real.exp (-(lam * y)) - Real.exp (-(s * y))) := by
  rw [tiltedResidualOp_eq_intervalIntegral lam _ hy]
  have hsub : s - lam ≠ 0 := sub_ne_zero.mpr hne
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) y,
      HasDerivAt (fun t ↦ -(lam / (s - lam)) * Real.exp (-(lam * y) - (s - lam) * t))
        (lam * Real.exp (-(lam * (y - x))) * Real.exp (-(s * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(lam * y) - (s - lam) * t) (-(s - lam)) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ (s - lam) * t) ((s - lam) * 1) x :=
        (hasDerivAt_id x).const_mul (s - lam)
      convert ha.const_sub (-(lam * y)) using 1
      ring
    have h2 : HasDerivAt (fun t ↦ -(lam / (s - lam)) * Real.exp (-(lam * y) - (s - lam) * t))
        (-(lam / (s - lam)) * (Real.exp (-(lam * y) - (s - lam) * x) * -(s - lam))) x :=
      h1.exp.const_mul (-(lam / (s - lam)))
    convert h2 using 1
    have hexp : -(lam * (y - x)) + -(s * x) = -(lam * y) - (s - lam) * x := by ring
    rw [mul_assoc, ← Real.exp_add, hexp]
    field_simp [hsub]
  have hint : IntervalIntegrable
      (fun x ↦ lam * Real.exp (-(lam * (y - x))) * Real.exp (-(s * x))) volume 0 y :=
    Continuous.intervalIntegrable (by fun_prop) 0 y
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have hexp : -(lam * y) - (s - lam) * y = -(s * y) := by ring
  rw [hexp]
  simp only [mul_zero, sub_zero]
  ring

/-- Evaluation of `tiltedResidualOp` on `x ↦ exp(-(lam * x))` at `s = lam`. -/
theorem tiltedResidualOp_exp_self {lam y : ℝ} (hy : 0 ≤ y) :
    tiltedResidualOp lam (fun x ↦ Real.exp (-(lam * x))) y =
      lam * y * Real.exp (-(lam * y)) := by
  rw [tiltedResidualOp_eq_intervalIntegral lam _ hy]
  have hcongr : Set.EqOn (fun x ↦ lam * Real.exp (-(lam * (y - x))) * Real.exp (-(lam * x)))
      (fun _ ↦ lam * Real.exp (-(lam * y))) (Set.uIcc 0 y) := by
    intro x _
    dsimp only
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero]
  ring

/-- Evaluation of `tiltedResidualOp` on the identity function `id`. -/
theorem tiltedResidualOp_id {lam y : ℝ} (hlam : 0 < lam) (hy : 0 ≤ y) :
    tiltedResidualOp lam id y = y - (1 - Real.exp (-(lam * y))) / lam := by
  rw [tiltedResidualOp_eq_intervalIntegral lam _ hy]
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) y,
      HasDerivAt (fun t ↦ (t - 1 / lam) * Real.exp (-(lam * (y - t))))
        (lam * Real.exp (-(lam * (y - x))) * id x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ t - 1 / lam) 1 x := (hasDerivAt_id x).sub_const (1 / lam)
    have h2 : HasDerivAt (fun t ↦ Real.exp (-(lam * (y - t))))
        (Real.exp (-(lam * (y - x))) * lam) x := by
      have harg : HasDerivAt (fun t : ℝ ↦ -(lam * (y - t))) lam x := by
        have ha : HasDerivAt (fun t : ℝ ↦ y - t) (-1) x := (hasDerivAt_id x).const_sub y
        have hb : HasDerivAt (fun t : ℝ ↦ -(lam * (y - t))) (-(lam * (-1))) x :=
          (ha.const_mul lam).neg
        convert hb using 1; ring
      exact harg.exp
    convert h1.mul h2 using 1
    simp only [id_eq, one_mul]
    field_simp [hlam.ne']
    ring
  have hint : IntervalIntegrable (fun x ↦ lam * Real.exp (-(lam * (y - x))) * id x) volume 0 y :=
    Continuous.intervalIntegrable (by fun_prop) 0 y
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [sub_self, zero_sub, neg_mul, sub_neg_eq_add, mul_zero, neg_zero, Real.exp_zero,
    mul_one, sub_zero]
  field_simp [hlam.ne']
  rw [mul_comm y lam]
  ring

/-- Polynomial-exponential identity used for higher-order equal-rate derivatives. -/
theorem tiltedResidualOp_neg_pow_mul_exp {lam y : ℝ} (k : ℕ) (hy : 0 ≤ y) :
    tiltedResidualOp lam (fun x ↦ (-x) ^ k * Real.exp (-(lam * x))) y =
      -(lam / ((k : ℝ) + 1)) * (-y) ^ (k + 1) * Real.exp (-(lam * y)) := by
  rw [tiltedResidualOp_eq_intervalIntegral lam _ hy]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) y,
      HasDerivAt (fun t ↦ -(lam / ((k : ℝ) + 1)) * (-t) ^ (k + 1) * Real.exp (-(lam * y)))
        (lam * Real.exp (-(lam * (y - x))) * ((-x) ^ k * Real.exp (-(lam * x)))) x := by
    intro x _
    have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
    have hpow : HasDerivAt (fun t : ℝ ↦ (-t) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (-x) ^ k * (-1)) x := by
      have hp := hneg.pow (k + 1)
      have hcast : ((fun t : ℝ ↦ -t) ^ (k + 1)) = (fun t : ℝ ↦ (-t) ^ (k + 1)) := rfl
      rw [hcast] at hp
      convert hp using 1
      simp only [Nat.add_one_sub_one]
    have hmul := (hpow.const_mul (-(lam / ((k : ℝ) + 1)))).mul_const (Real.exp (-(lam * y)))
    convert hmul using 1
    push_cast
    have hre : Real.exp (-(lam * (y - x))) * Real.exp (-(lam * x)) = Real.exp (-(lam * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      lam * Real.exp (-(lam * (y - x))) * ((-x) ^ k * Real.exp (-(lam * x)))
          = lam * (-x) ^ k * (Real.exp (-(lam * (y - x))) * Real.exp (-(lam * x))) := by ring
      _ = lam * (-x) ^ k * Real.exp (-(lam * y)) := by rw [hre]
      _ = -(lam / ((k : ℝ) + 1)) * (((k : ℝ) + 1) * (-x) ^ k * -1) *
            Real.exp (-(lam * y)) := by
          field_simp [hk1]
  have hint : IntervalIntegrable
      (fun x ↦ lam * Real.exp (-(lam * (y - x))) * ((-x) ^ k * Real.exp (-(lam * x))))
      volume 0 y :=
    Continuous.intervalIntegrable (by fun_prop) 0 y
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp

private lemma tiltedResidualOp_eq_change_vars {lam y : ℝ} (hlam : 0 < lam) (hy : 0 < y)
    (f : ℝ → ℝ) :
    tiltedResidualOp lam f y =
      ∫ v in Set.Ioo 0 (lam * y), f (y - v / lam) * Real.exp (-v) := by
  rw [tiltedResidualOp_of_pos lam f hy, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hy.le]
  have hsub : ∫ x in (0 : ℝ)..y, lam * Real.exp (-(lam * (y - x))) * f x =
      ∫ u in (0 : ℝ)..y, f (y - u) * (lam * Real.exp (-(lam * u))) := by
    have h1 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := y)
      (fun u ↦ f (y - u) * (lam * Real.exp (-(lam * u)))) y
    rw [sub_self, sub_zero] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [sub_sub_cancel]
    ring
  rw [hsub]
  have hmul : ∫ u in (0 : ℝ)..y, f (y - u) * (lam * Real.exp (-(lam * u))) =
      lam • ∫ u in (0 : ℝ)..y, (fun v ↦ f (y - v / lam) * Real.exp (-v)) (lam * u) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp only
    rw [mul_div_cancel_left₀ u hlam.ne', smul_eq_mul]
    ring
  rw [hmul, intervalIntegral.integral_comp_mul_left (fun v ↦ f (y - v / lam) * Real.exp (-v))
    hlam.ne', mul_zero, smul_eq_mul, smul_eq_mul, mul_inv_cancel_left₀ hlam.ne',
    intervalIntegral.integral_of_le (mul_pos hlam hy).le, integral_Ioc_eq_integral_Ioo]

private lemma integrable_change_vars_of_monotone {lam y : ℝ} (hlam : 0 < lam) (hy : 0 < y)
    {f : ℝ → ℝ} (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_mono : MonotoneOn f (Set.Ici 0)) :
    IntegrableOn (fun v ↦ f (y - v / lam) * Real.exp (-v)) (Set.Ioo 0 (lam * y)) := by
  let h : ℝ → ℝ := fun x ↦ if 0 ≤ x then f x else 0
  have hh_mono : Monotone h := by
    intro a b hab
    dsimp only [h]
    split_ifs with ha hb hb
    · exact hf_mono ha hb hab
    · exact False.elim (hb (ha.trans hab))
    · exact hf_nn b hb
    · exact le_rfl
  have hh_meas : Measurable (fun v ↦ h (y - v / lam)) :=
    hh_mono.measurable.comp (measurable_const.sub (measurable_id.div_const lam))
  have hexp_meas : Measurable (fun v : ℝ ↦ Real.exp (-v)) :=
    Real.continuous_exp.measurable.comp measurable_neg
  have hmeas_on : AEStronglyMeasurable (fun v ↦ f (y - v / lam) * Real.exp (-v))
      (volume.restrict (Set.Ioo 0 (lam * y))) := by
    refine AEStronglyMeasurable.congr ((hh_meas.mul hexp_meas).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hnonneg : 0 ≤ y - v / lam := by
      rw [sub_nonneg]
      exact (div_lt_iff₀ hlam).mpr (by simpa [mul_comm] using hv.2) |>.le
    change (if 0 ≤ y - v / lam then f (y - v / lam) else 0) * Real.exp (-v) =
      f (y - v / lam) * Real.exp (-v)
    rw [ite_eq_left_iff.mpr fun hneg ↦ absurd hnonneg hneg]
  refine Integrable.mono' (g := fun _ ↦ f y)
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hmeas_on ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  have hnonneg : 0 ≤ y - v / lam := by
    rw [sub_nonneg]
    exact (div_lt_iff₀ hlam).mpr (by simpa [mul_comm] using hv.2) |>.le
  have hle_y : y - v / lam ≤ y := sub_le_self y (div_nonneg hv.1.le hlam.le)
  have hf_val_nn : 0 ≤ f (y - v / lam) := hf_nn _ hnonneg
  have hf_val_le : f (y - v / lam) ≤ f y := hf_mono hnonneg hy.le hle_y
  have hexp_pos : 0 ≤ Real.exp (-v) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.1.le)
  rw [Real.norm_of_nonneg (mul_nonneg hf_val_nn hexp_pos)]
  exact (mul_le_mul_of_nonneg_left hexp_le hf_val_nn).trans (by simpa using hf_val_le)

/-- Nonnegativity of `tiltedResidualOp lam f y` when `f` is nonnegative on `[0, ∞)`. -/
theorem tiltedResidualOp_nonneg {lam : ℝ} {f : ℝ → ℝ} (hlam : 0 < lam)
    (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (y : ℝ) :
    0 ≤ tiltedResidualOp lam f y := by
  by_cases hy : y ≤ 0
  · rw [tiltedResidualOp_of_nonpos lam f hy]
  · rw [tiltedResidualOp_of_pos lam f (not_le.mp hy)]
    refine setIntegral_nonneg measurableSet_Ioo fun x hx ↦ ?_
    exact mul_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le) (hf_nn x hx.1.le)

/-- Monotonicity of `tiltedResidualOp lam f y` in `y` when `f` is nonnegative and monotone on
`[0, ∞)`. -/
theorem tiltedResidualOp_mono_right {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_mono : MonotoneOn f (Set.Ici 0))
    {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₁₂ : y₁ ≤ y₂) :
    tiltedResidualOp lam f y₁ ≤ tiltedResidualOp lam f y₂ := by
  rcases eq_or_lt_of_le hy₁ with rfl | hy₁_pos
  · rw [tiltedResidualOp_of_nonpos lam f le_rfl]
    exact tiltedResidualOp_nonneg hlam hf_nn y₂
  have hy₂_pos : 0 < y₂ := hy₁_pos.trans_le hy₁₂
  rw [tiltedResidualOp_eq_change_vars hlam hy₁_pos f,
    tiltedResidualOp_eq_change_vars hlam hy₂_pos f]
  have hint₁ := integrable_change_vars_of_monotone hlam hy₁_pos hf_nn hf_mono
  have hint₂ := integrable_change_vars_of_monotone hlam hy₂_pos hf_nn hf_mono
  have hsub : Set.Ioo 0 (lam * y₁) ⊆ Set.Ioo 0 (lam * y₂) :=
    Set.Ioo_subset_Ioo_right (mul_le_mul_of_nonneg_left hy₁₂ hlam.le)
  have hstep1 : ∫ v in Set.Ioo 0 (lam * y₁), f (y₁ - v / lam) * Real.exp (-v) ≤
      ∫ v in Set.Ioo 0 (lam * y₁), f (y₂ - v / lam) * Real.exp (-v) := by
    refine setIntegral_mono_on hint₁ (hint₂.mono_set hsub) measurableSet_Ioo fun v hv ↦ ?_
    have hv1 : 0 ≤ y₁ - v / lam := by
      rw [sub_nonneg]; exact (div_lt_iff₀ hlam).mpr (by simpa [mul_comm] using hv.2) |>.le
    have hv2 : y₁ - v / lam ≤ y₂ - v / lam := sub_le_sub_right hy₁₂ (v / lam)
    exact mul_le_mul_of_nonneg_right (hf_mono hv1 (hv1.trans hv2) hv2) (Real.exp_pos _).le
  refine hstep1.trans ?_
  exact setIntegral_mono_set hint₂ (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hv2 : 0 ≤ y₂ - v / lam := by
      rw [sub_nonneg]; exact (div_lt_iff₀ hlam).mpr (by simpa [mul_comm] using hv.2) |>.le
    exact mul_nonneg (hf_nn _ hv2) (Real.exp_pos _).le) hsub.eventuallySubset

/-- Monotonicity of `tiltedResidualOp lam f y` in `lam` when `f` is nonnegative and monotone on
`[0, ∞)`. -/
theorem tiltedResidualOp_mono_rate {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hle : lam₁ ≤ lam₂)
    {f : ℝ → ℝ} (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_mono : MonotoneOn f (Set.Ici 0))
    {y : ℝ} (hy : 0 ≤ y) :
    tiltedResidualOp lam₁ f y ≤ tiltedResidualOp lam₂ f y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · rw [tiltedResidualOp_of_nonpos lam₁ f le_rfl, tiltedResidualOp_of_nonpos lam₂ f le_rfl]
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hle
  rw [tiltedResidualOp_eq_change_vars hlam₁ hy_pos f,
    tiltedResidualOp_eq_change_vars hlam₂ hy_pos f]
  have hint₁ := integrable_change_vars_of_monotone hlam₁ hy_pos hf_nn hf_mono
  have hint₂ := integrable_change_vars_of_monotone hlam₂ hy_pos hf_nn hf_mono
  have hsub : Set.Ioo 0 (lam₁ * y) ⊆ Set.Ioo 0 (lam₂ * y) :=
    Set.Ioo_subset_Ioo_right (mul_le_mul_of_nonneg_right hle hy)
  have hstep1 : ∫ v in Set.Ioo 0 (lam₁ * y), f (y - v / lam₁) * Real.exp (-v) ≤
      ∫ v in Set.Ioo 0 (lam₁ * y), f (y - v / lam₂) * Real.exp (-v) := by
    refine setIntegral_mono_on hint₁ (hint₂.mono_set hsub) measurableSet_Ioo fun v hv ↦ ?_
    have hv1 : 0 ≤ y - v / lam₁ := by
      rw [sub_nonneg]; exact (div_lt_iff₀ hlam₁).mpr (by simpa [mul_comm] using hv.2) |>.le
    have hdiv : v / lam₂ ≤ v / lam₁ := div_le_div_of_nonneg_left hv.1.le hlam₁ hle
    have hv12 : y - v / lam₁ ≤ y - v / lam₂ := sub_le_sub_left hdiv y
    exact mul_le_mul_of_nonneg_right (hf_mono hv1 (hv1.trans hv12) hv12) (Real.exp_pos _).le
  refine hstep1.trans ?_
  exact setIntegral_mono_set hint₂ (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hv2 : 0 ≤ y - v / lam₂ := by
      rw [sub_nonneg]; exact (div_lt_iff₀ hlam₂).mpr (by simpa [mul_comm] using hv.2) |>.le
    exact mul_nonneg (hf_nn _ hv2) (Real.exp_pos _).le) hsub.eventuallySubset

/-- Monotonicity of `tiltedResidualOp lam f y` in the integrand `f`. -/
theorem tiltedResidualOp_mono_fun {lam : ℝ} (hlam : 0 < lam) {f₁ f₂ : ℝ → ℝ}
    (hf₁_int : ∀ y > 0, IntegrableOn (fun x ↦ lam * Real.exp (-(lam * (y - x))) * f₁ x)
      (Set.Ioo 0 y))
    (hf₂_int : ∀ y > 0, IntegrableOn (fun x ↦ lam * Real.exp (-(lam * (y - x))) * f₂ x)
      (Set.Ioo 0 y))
    (hf : ∀ x ≥ 0, f₁ x ≤ f₂ x) {y : ℝ} (hy : 0 ≤ y) :
    tiltedResidualOp lam f₁ y ≤ tiltedResidualOp lam f₂ y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · rw [tiltedResidualOp_of_nonpos lam f₁ le_rfl, tiltedResidualOp_of_nonpos lam f₂ le_rfl]
  rw [tiltedResidualOp_of_pos lam f₁ hy_pos, tiltedResidualOp_of_pos lam f₂ hy_pos]
  refine setIntegral_mono_on (hf₁_int y hy_pos) (hf₂_int y hy_pos) measurableSet_Ioo ?_
  intro x hx
  exact mul_le_mul_of_nonneg_left (hf x hx.1.le) (mul_nonneg hlam.le (Real.exp_pos _).le)

/-- Unnormalized excess-residual pushforward measure on `(0, ∞)` obtained from `(Y, E)`
restricted to `0 < E < Y` under `Y ↦ Y - E`. -/
def tiltedExcessKernelMeasure (lam : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  ((μ.prod (expMeasure lam)).restrict {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}).map
    (fun p ↦ p.1 - p.2)

lemma tiltedExcessKernelMeasure_def (lam : ℝ) (μ : Measure ℝ) :
    tiltedExcessKernelMeasure lam μ =
      ((μ.prod (expMeasure lam)).restrict {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}).map
        (fun p ↦ p.1 - p.2) := by
  unfold tiltedExcessKernelMeasure; rfl

@[simp, grind =]
lemma tiltedExcessKernelMeasure_apply (lam : ℝ) (μ : Measure ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    tiltedExcessKernelMeasure lam μ s =
      ((μ.prod (expMeasure lam)).restrict {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1})
        ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' s) := by
  rw [tiltedExcessKernelMeasure_def, Measure.map_apply (by fun_prop) hs]

/-- Normalized exponentially tilted excess-residual probability measure associated with `μ` and
arrival rate `lam`. -/
def tiltedExcessMeasure (lam : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - serviceLaplace μ lam)⁻¹ • tiltedExcessKernelMeasure lam μ

lemma tiltedExcessMeasure_def (lam : ℝ) (μ : Measure ℝ) :
    tiltedExcessMeasure lam μ =
      ENNReal.ofReal (1 - serviceLaplace μ lam)⁻¹ • tiltedExcessKernelMeasure lam μ := by
  unfold tiltedExcessMeasure; rfl

@[simp, grind =]
lemma tiltedExcessMeasure_apply (lam : ℝ) (μ : Measure ℝ) (s : Set ℝ) :
    tiltedExcessMeasure lam μ s =
      ENNReal.ofReal (1 - serviceLaplace μ lam)⁻¹ * tiltedExcessKernelMeasure lam μ s := by
  rw [tiltedExcessMeasure_def, smul_apply, smul_eq_mul]

private lemma measurableSet_excessEvent : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst)

private lemma lintegral_expMeasure_excess_Ioo {lam y : ℝ} (hlam : 0 < lam) (hy : 0 < y) :
    (expMeasure lam) (Set.Ioo 0 y) = ENNReal.ofReal (1 - Real.exp (-(lam * y))) := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hdisj : Set.Ioo (0 : ℝ) y ∪ Set.Ici y = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
    constructor
    · rintro (⟨hx0, _⟩ | hxy)
      · exact hx0
      · exact hy.trans_le hxy
    · intro hx0
      rcases lt_or_ge x y with hxy | hxy
      · exact Or.inl ⟨hx0, hxy⟩
      · exact Or.inr hxy
  have hinter : Disjoint (Set.Ioo (0 : ℝ) y) (Set.Ici y) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact not_le_of_gt hx1.2 hx2
  have hunion : (expMeasure lam) (Set.Ioo 0 y) + (expMeasure lam) (Set.Ici y) =
      (expMeasure lam) (Set.Ioi 0) := by
    rw [← measure_union hinter measurableSet_Ici, hdisj]
  have hiic : (expMeasure lam) (Set.Ioi 0) = 1 := by
    rw [measure_Ioi_expMeasure hlam 0, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
  have hici : (expMeasure lam) (Set.Ici y) = ENNReal.ofReal (Real.exp (-(lam * y))) := by
    have hcomp : Set.Ici y = Set.Ioi y ∪ {y} := by
      ext x
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
      exact le_iff_lt_or_eq.trans (by simp [or_comm, eq_comm])
    rw [hcomp, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl y))
      (measurableSet_singleton y), measure_singleton, add_zero, measure_Ioi_expMeasure hlam y,
      ite_eq_left_iff.mpr (fun h ↦ absurd hy.le h)]
  rw [hici, hiic] at hunion
  have hsub := congrArg (· - ENNReal.ofReal (Real.exp (-(lam * y)))) hunion
  rw [ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top] at hsub
  rw [hsub, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (Real.exp_pos _).le]

/-- Total mass of `tiltedExcessKernelMeasure lam μ` is `1 - serviceLaplace μ lam`. -/
theorem tiltedExcessKernelMeasure_univ {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Iic 0) = 0) {lam : ℝ} (hlam : 0 < lam) :
    tiltedExcessKernelMeasure lam μ Set.univ = ENNReal.ofReal (1 - serviceLaplace μ lam) := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hprod := Measure.prod_apply (μ := μ) (ν := expMeasure lam) measurableSet_excessEvent
  rw [tiltedExcessKernelMeasure_apply lam μ MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hprod]
  have hae : ∀ᵐ y ∂μ, (expMeasure lam) (Prod.mk y ⁻¹' {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}) =
      ENNReal.ofReal (1 - Real.exp (-(lam * y))) := by
    filter_upwards [ae_pos_of_Iic_zero hsupp] with y hy
    have hpre : Prod.mk y ⁻¹' {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} = Set.Ioo 0 y := by
      ext x; simp
    rw [hpre, lintegral_expMeasure_excess_Ioo hlam hy]
  rw [lintegral_congr_ae hae]
  have hint : Integrable (fun y ↦ 1 - Real.exp (-(lam * y))) μ :=
    (integrable_const (1 : ℝ)).sub (integrable_exp_neg_of_Iic_zero hsupp hlam.le)
  have hnn : 0 ≤ᵐ[μ] fun y ↦ 1 - Real.exp (-(lam * y)) := by
    filter_upwards [ae_nonneg_of_Iic_zero hsupp] with y hy
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le hy)))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [integral_sub (integrable_const 1) (integrable_exp_neg_of_Iic_zero hsupp hlam.le),
    integral_const, probReal_univ, one_smul, serviceLaplace_apply]

/-- `tiltedExcessMeasure lam μ` is a probability measure supported on `(0, ∞)`. -/
theorem isProbabilityMeasure_tiltedExcessMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Iic 0) = 0) {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (tiltedExcessMeasure lam μ) := by
  constructor
  rw [tiltedExcessMeasure_apply, tiltedExcessKernelMeasure_univ hsupp hlam]
  have hlt : serviceLaplace μ lam < 1 := serviceLaplace_lt_one_of_Iic_zero hsupp hlam
  have hpos : 0 < 1 - serviceLaplace μ lam := sub_pos.mpr hlt
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-- `tiltedExcessMeasure lam μ` puts zero mass on `(-∞, 0]`. -/
theorem tiltedExcessMeasure_Iic_zero (lam : ℝ) (μ : Measure ℝ) :
    tiltedExcessMeasure lam μ (Set.Iic 0) = 0 := by
  have hm : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' Set.Iic 0) :=
    (measurable_fst.sub measurable_snd) measurableSet_Iic
  rw [tiltedExcessMeasure_apply, tiltedExcessKernelMeasure_apply lam μ measurableSet_Iic,
    Measure.restrict_apply hm]
  have hempty : (fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' Set.Iic 0 ∩
      {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and, sub_nonpos]
    intro h1 _ h2
    exact not_lt.mpr h1 h2
  rw [hempty, measure_empty, mul_zero]

private lemma integral_expMeasure_excess_eq_tiltedResidualOp {lam y : ℝ} (hlam : 0 < lam)
    (hy : 0 < y) (f : ℝ → ℝ) :
    (∫ u in Set.Ioo 0 y, f (y - u) ∂(expMeasure lam)) = tiltedResidualOp lam f y := by
  have h1 : (∫ u in Set.Ioo 0 y, f (y - u) ∂(expMeasure lam)) =
      ∫ u, (Set.Ioo (0 : ℝ) y).indicator (fun u ↦ f (y - u)) u ∂(expMeasure lam) := by
    rw [integral_indicator measurableSet_Ioo]
  rw [h1, integral_expMeasure_eq_integral_Ioi hlam, ← integral_indicator measurableSet_Ioi]
  have hind : (fun x : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
      (fun u ↦ (lam * Real.exp (-(lam * u))) • (Set.Ioo (0 : ℝ) y).indicator
        (fun t ↦ f (y - t)) u) x) =
      (Set.Ioo (0 : ℝ) y).indicator (fun u ↦ (lam * Real.exp (-(lam * u))) * f (y - u)) := by
    ext x
    by_cases hx : x ∈ Set.Ioo 0 y
    · simp [hx, hx.1]
    · by_cases hx0 : x ∈ Set.Ioi 0
      · simp [hx, hx0]
      · simp [hx, hx0]
  rw [hind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hy.le]
  have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := y)
    (fun u ↦ lam * Real.exp (-(lam * (y - u))) * f u) y
  rw [sub_self, sub_zero] at hcomp
  rw [tiltedResidualOp_eq_intervalIntegral lam f hy.le, ← hcomp]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [sub_sub_cancel]

private lemma integrable_excess_prod {μ : Measure ℝ}
    (hsupp : μ (Set.Iic 0) = 0) {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_dom : ∃ g : ℝ → ℝ, Integrable g μ ∧ ∀ y > 0, ∀ u ∈ Set.Ioo (0 : ℝ) y, |f (y - u)| ≤ g y) :
    Integrable (fun p : ℝ × ℝ ↦ f (p.1 - p.2))
      ((μ.prod (expMeasure lam)).restrict {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}) := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  rcases hf_dom with ⟨g, hg_int, hg_bound⟩
  let F : ℝ × ℝ → ℝ := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator (fun p ↦ f (p.1 - p.2))
  have hF_meas : Measurable F :=
    (hf_meas.comp (measurable_fst.sub measurable_snd)).indicator measurableSet_excessEvent
  have hF_prod : Integrable F (μ.prod (expMeasure lam)) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_pos_of_Iic_zero hsupp] with y hy
      have hbd : ∀ u : ℝ, ‖F (y, u)‖ ≤ max (g y) 0 := by
        intro u
        dsimp only [F, Set.indicator]
        split_ifs with h
        · rw [Real.norm_eq_abs]
          exact (hg_bound y hy u h).trans (le_max_left _ _)
        · rw [norm_zero]
          exact le_max_right _ _
      exact Integrable.of_bound (hF_meas.comp (Measurable.prodMk measurable_const measurable_id)
        |>.aestronglyMeasurable) (max (g y) 0) (Filter.Eventually.of_forall hbd)
    · have hnorm_le : ∀ᵐ y ∂μ, ‖∫ u, ‖F (y, u)‖ ∂(expMeasure lam)‖ ≤ ‖|g y|‖ := by
        filter_upwards [ae_pos_of_Iic_zero hsupp] with y hy
        have hpos_int : 0 ≤ ∫ u, ‖F (y, u)‖ ∂(expMeasure lam) :=
          integral_nonneg fun _ ↦ norm_nonneg _
        rw [Real.norm_of_nonneg hpos_int, Real.norm_of_nonneg (abs_nonneg _)]
        have hpt : ∀ u : ℝ, ‖F (y, u)‖ ≤ |g y| := by
          intro u
          dsimp only [F, Set.indicator]
          split_ifs with h
          · rw [Real.norm_eq_abs]
            exact (hg_bound y hy u h).trans (le_abs_self _)
          · rw [norm_zero]
            exact abs_nonneg _
        calc
          ∫ u, ‖F (y, u)‖ ∂(expMeasure lam) ≤ ∫ _, |g y| ∂(expMeasure lam) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall hpt)
          _ = |g y| := by simp
      refine Integrable.mono hg_int.abs ?_ hnorm_le
      exact (hF_meas.norm.aestronglyMeasurable.integral_prod_right')
  exact (integrable_indicator_iff (f := fun p : ℝ × ℝ ↦ f (p.1 - p.2))
    measurableSet_excessEvent).mp hF_prod

/-- Integration identity for `tiltedExcessKernelMeasure lam μ` via `tiltedResidualOp`. -/
theorem integral_tiltedExcessKernelMeasure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Iic 0) = 0) {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_dom : ∃ g : ℝ → ℝ, Integrable g μ ∧ ∀ y > 0, ∀ u ∈ Set.Ioo (0 : ℝ) y, |f (y - u)| ≤ g y) :
    ∫ x, f x ∂(tiltedExcessKernelMeasure lam μ) = ∫ y, tiltedResidualOp lam f y ∂μ := by
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hint := integrable_excess_prod hsupp hlam hf_meas hf_dom
  have hmap := integral_map
    (μ := (μ.prod (expMeasure lam)).restrict {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1})
    (φ := fun p : ℝ × ℝ ↦ p.1 - p.2) (measurable_fst.sub measurable_snd).aemeasurable
    hf_meas.aestronglyMeasurable
  rw [tiltedExcessKernelMeasure_def, hmap, ← integral_indicator measurableSet_excessEvent]
  have hint_ind : Integrable
      ({p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator fun p ↦ f (p.1 - p.2))
      (μ.prod (expMeasure lam)) :=
    (integrable_indicator_iff (f := fun p : ℝ × ℝ ↦ f (p.1 - p.2))
      measurableSet_excessEvent).mpr hint
  rw [integral_prod _ hint_ind]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_of_Iic_zero hsupp] with y hy
  have hpre : (fun u : ℝ ↦ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}.indicator
      (fun q ↦ f (q.1 - q.2)) (y, u)) = (Set.Ioo (0 : ℝ) y).indicator (fun u ↦ f (y - u)) := by
    ext u
    simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioo]
  rw [hpre, integral_indicator measurableSet_Ioo,
    integral_expMeasure_excess_eq_tiltedResidualOp hlam hy f]

/-- Integration identity for the normalized excess probability measure `tiltedExcessMeasure`. -/
theorem integral_tiltedExcessMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Iic 0) = 0) {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_dom : ∃ g : ℝ → ℝ, Integrable g μ ∧ ∀ y > 0, ∀ u ∈ Set.Ioo (0 : ℝ) y, |f (y - u)| ≤ g y) :
    ∫ x, f x ∂(tiltedExcessMeasure lam μ) =
      (1 - serviceLaplace μ lam)⁻¹ * ∫ y, tiltedResidualOp lam f y ∂μ := by
  have hlt : serviceLaplace μ lam < 1 := serviceLaplace_lt_one_of_Iic_zero hsupp hlam
  have hpos : 0 < 1 - serviceLaplace μ lam := sub_pos.mpr hlt
  rw [tiltedExcessMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul,
    integral_tiltedExcessKernelMeasure hsupp hlam hf_meas hf_dom]

/-- Integrability of `f` under `tiltedExcessMeasure lam μ`. -/
theorem integrable_tiltedExcessMeasure {μ : Measure ℝ}
    (hsupp : μ (Set.Iic 0) = 0) {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_dom : ∃ g : ℝ → ℝ, Integrable g μ ∧ ∀ y > 0, ∀ u ∈ Set.Ioo (0 : ℝ) y, |f (y - u)| ≤ g y) :
    Integrable f (tiltedExcessMeasure lam μ) := by
  have hint := integrable_excess_prod hsupp hlam hf_meas hf_dom
  rw [tiltedExcessMeasure_def]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  rw [tiltedExcessKernelMeasure_def]
  exact (integrable_map_measure hf_meas.aestronglyMeasurable
    (measurable_fst.sub measurable_snd).aemeasurable).mpr hint

/-- Recursive conditional residual service-time measure `mnG1ResidualMeasure ν lam n` in the
$M_n/G/1$ queue (Oz, Adan, and Haviv 2017). -/
def mnG1ResidualMeasure (ν : Measure ℝ) (lam : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => ν
  | n + 1 =>
      ENNReal.ofReal (1 - serviceLaplace ν (lam (n + 1))) • tiltedExcessMeasure (lam (n + 1)) ν +
      ENNReal.ofReal (serviceLaplace ν (lam (n + 1))) •
        tiltedExcessMeasure (lam (n + 1)) (mnG1ResidualMeasure ν lam n)

@[simp, grind =]
lemma mnG1ResidualMeasure_zero (ν : Measure ℝ) (lam : ℕ → ℝ) :
    mnG1ResidualMeasure ν lam 0 = ν := by
  unfold mnG1ResidualMeasure; rfl

@[simp, grind =]
lemma mnG1ResidualMeasure_succ (ν : Measure ℝ) (lam : ℕ → ℝ) (n : ℕ) :
    mnG1ResidualMeasure ν lam (n + 1) =
      ENNReal.ofReal (1 - serviceLaplace ν (lam (n + 1))) • tiltedExcessMeasure (lam (n + 1)) ν +
      ENNReal.ofReal (serviceLaplace ν (lam (n + 1))) •
        tiltedExcessMeasure (lam (n + 1)) (mnG1ResidualMeasure ν lam n) := by
  rw [mnG1ResidualMeasure]

/-- Every residual measure `mnG1ResidualMeasure ν lam n` puts zero mass on `(-∞, 0]`. -/
theorem mnG1ResidualMeasure_Iic_zero (ν : Measure ℝ) (hsupp : ν (Set.Iic 0) = 0)
    (lam : ℕ → ℝ) (n : ℕ) :
    mnG1ResidualMeasure ν lam n (Set.Iic 0) = 0 := by
  induction n with
  | zero => simp [hsupp]
  | succ n _ =>
      rw [mnG1ResidualMeasure_succ, add_apply, smul_apply, smul_apply,
        tiltedExcessMeasure_Iic_zero, tiltedExcessMeasure_Iic_zero, smul_zero, smul_zero,
        add_zero]

/-- Every residual measure `mnG1ResidualMeasure ν lam n` is a probability measure when all arrival
rates $\lambda_1, \dots, \lambda_n$ are strictly positive. -/
theorem isProbabilityMeasure_mnG1ResidualMeasure {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {lam : ℕ → ℝ} :
    ∀ n : ℕ, (∀ k ∈ Finset.Icc 1 n, 0 < lam k) →
      IsProbabilityMeasure (mnG1ResidualMeasure ν lam n)
  | 0, _ => by rw [mnG1ResidualMeasure_zero]; infer_instance
  | n + 1, hpos => by
      have hpos_n : ∀ k ∈ Finset.Icc 1 n, 0 < lam k :=
        fun k hk ↦ hpos k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ n)⟩)
      have _ := isProbabilityMeasure_mnG1ResidualMeasure hsupp n hpos_n
      have hl : 0 < lam (n + 1) := hpos (n + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 n, le_rfl⟩)
      have _ := isProbabilityMeasure_tiltedExcessMeasure hsupp hl
      have _ := isProbabilityMeasure_tiltedExcessMeasure
        (mnG1ResidualMeasure_Iic_zero ν hsupp lam n) hl
      have hG0 : 0 ≤ serviceLaplace ν (lam (n + 1)) :=
        (serviceLaplace_pos_of_Iic_zero hsupp hl.le).le
      have hG1 : 0 ≤ 1 - serviceLaplace ν (lam (n + 1)) :=
        sub_nonneg.mpr (serviceLaplace_lt_one_of_Iic_zero hsupp hl).le
      constructor
      rw [mnG1ResidualMeasure_succ, add_apply, smul_apply, smul_apply, measure_univ,
        measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        ← ENNReal.ofReal_add hG1 hG0, sub_add_cancel, ENNReal.ofReal_one]

/-- Integrability of `id` against `mnG1ResidualMeasure ν lam n` when `id ∈ L¹(ν)`. -/
theorem integrable_id_mnG1ResidualMeasure {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) (hint : Integrable id ν) {lam : ℕ → ℝ} :
    ∀ n : ℕ, (∀ k ∈ Finset.Icc 1 n, 0 < lam k) →
      Integrable id (mnG1ResidualMeasure ν lam n)
  | 0, _ => by rw [mnG1ResidualMeasure_zero]; exact hint
  | n + 1, hpos => by
      have hpos_n : ∀ k ∈ Finset.Icc 1 n, 0 < lam k :=
        fun k hk ↦ hpos k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ n)⟩)
      have hn_int := integrable_id_mnG1ResidualMeasure hsupp hint n hpos_n
      have hl : 0 < lam (n + 1) := hpos (n + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 n, le_rfl⟩)
      have hdom1 : ∃ g : ℝ → ℝ, Integrable g ν ∧
          ∀ y > 0, ∀ u ∈ Set.Ioo (0 : ℝ) y, |id (y - u)| ≤ g y := by
        refine ⟨id, hint, fun y _ u hu ↦ ?_⟩
        dsimp only [id_eq]
        rw [abs_of_nonneg (sub_nonneg.mpr hu.2.le)]
        exact sub_le_self y hu.1.le
      have hdom2 : ∃ g : ℝ → ℝ, Integrable g (mnG1ResidualMeasure ν lam n) ∧
          ∀ y > 0, ∀ u ∈ Set.Ioo (0 : ℝ) y, |id (y - u)| ≤ g y := by
        refine ⟨id, hn_int, fun y _ u hu ↦ ?_⟩
        dsimp only [id_eq]
        rw [abs_of_nonneg (sub_nonneg.mpr hu.2.le)]
        exact sub_le_self y hu.1.le
      have h1 := (integrable_tiltedExcessMeasure hsupp hl measurable_id hdom1).smul_measure
        ENNReal.ofReal_ne_top (c := ENNReal.ofReal (1 - serviceLaplace ν (lam (n + 1))))
      have _ := isProbabilityMeasure_mnG1ResidualMeasure hsupp n hpos_n
      have h2 := (integrable_tiltedExcessMeasure (mnG1ResidualMeasure_Iic_zero ν hsupp lam n)
        hl measurable_id hdom2).smul_measure ENNReal.ofReal_ne_top
        (c := ENNReal.ofReal (serviceLaplace ν (lam (n + 1))))
      rw [mnG1ResidualMeasure_succ]
      exact h1.add_measure h2

/-- Integration identity against `mnG1ResidualMeasure ν lam (n + 1)` via `tiltedResidualOp`. -/
theorem integral_mnG1ResidualMeasure_succ {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {lam : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ k ∈ Finset.Icc 1 (n + 1), 0 < lam k) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_dom1 : ∃ g : ℝ → ℝ, Integrable g ν ∧ ∀ y > 0, ∀ u ∈ Set.Ioo (0 : ℝ) y, |f (y - u)| ≤ g y)
    (hf_dom2 : ∃ g : ℝ → ℝ, Integrable g (mnG1ResidualMeasure ν lam n) ∧
      ∀ y > 0, ∀ u ∈ Set.Ioo (0 : ℝ) y, |f (y - u)| ≤ g y) :
    ∫ x, f x ∂(mnG1ResidualMeasure ν lam (n + 1)) =
      (∫ y, tiltedResidualOp (lam (n + 1)) f y ∂ν) +
        (serviceLaplace ν (lam (n + 1)) /
          (1 - serviceLaplace (mnG1ResidualMeasure ν lam n) (lam (n + 1)))) *
          ∫ y, tiltedResidualOp (lam (n + 1)) f y ∂(mnG1ResidualMeasure ν lam n) := by
  have hpos_n : ∀ k ∈ Finset.Icc 1 n, 0 < lam k :=
    fun k hk ↦ hpos k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ n)⟩)
  have _ := isProbabilityMeasure_mnG1ResidualMeasure hsupp n hpos_n
  have hl : 0 < lam (n + 1) := hpos (n + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 n, le_rfl⟩)
  have hsupp_n := mnG1ResidualMeasure_Iic_zero ν hsupp lam n
  have h1 := integrable_tiltedExcessMeasure hsupp hl hf_meas hf_dom1
  have h2 := integrable_tiltedExcessMeasure hsupp_n hl hf_meas hf_dom2
  have hG_pos : 0 ≤ serviceLaplace ν (lam (n + 1)) :=
    (serviceLaplace_pos_of_Iic_zero hsupp hl.le).le
  have hG_lt : serviceLaplace ν (lam (n + 1)) < 1 := serviceLaplace_lt_one_of_Iic_zero hsupp hl
  have h1G : 0 < 1 - serviceLaplace ν (lam (n + 1)) := sub_pos.mpr hG_lt
  rw [mnG1ResidualMeasure_succ,
    integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
      (h2.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal h1G.le, ENNReal.toReal_ofReal hG_pos, smul_eq_mul, smul_eq_mul,
    integral_tiltedExcessMeasure hsupp hl hf_meas hf_dom1,
    integral_tiltedExcessMeasure hsupp_n hl hf_meas hf_dom2]
  rw [← mul_assoc, mul_inv_cancel₀ h1G.ne', one_mul]
  ring

/-- Recursive probability density function for the conditional residual service time in the
$M_n/G/1$ queue (Oz, Adan, and Haviv 2017, Theorem 6), evaluated pointwise with nonnegative
support on `[0, ∞)`. -/
def mnG1ResidualDensity (g : ℝ → ℝ) (Gstar : ℝ → ℝ) (Fstar : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) :
    ℕ → ℝ → ℝ
  | 0, x => g x
  | n + 1, x =>
      if x < 0 then 0 else
        lam (n + 1) * Real.exp (lam (n + 1) * x) *
          (∫ x₀ in Set.Ioi x, Real.exp (-(lam (n + 1) * x₀)) * g x₀) +
        (Gstar (lam (n + 1)) / (1 - Fstar n (lam (n + 1)))) *
          (lam (n + 1) * Real.exp (lam (n + 1) * x) *
            ∫ x₀ in Set.Ioi x, Real.exp (-(lam (n + 1) * x₀)) *
              mnG1ResidualDensity g Gstar Fstar lam n x₀)

@[simp, grind =]
lemma mnG1ResidualDensity_zero (g : ℝ → ℝ) (Gstar : ℝ → ℝ) (Fstar : ℕ → ℝ → ℝ)
    (lam : ℕ → ℝ) (x : ℝ) :
    mnG1ResidualDensity g Gstar Fstar lam 0 x = g x := by
  unfold mnG1ResidualDensity; rfl

@[simp, grind =]
lemma mnG1ResidualDensity_succ (g : ℝ → ℝ) (Gstar : ℝ → ℝ) (Fstar : ℕ → ℝ → ℝ)
    (lam : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    mnG1ResidualDensity g Gstar Fstar lam (n + 1) x =
      if x < 0 then 0 else
        lam (n + 1) * Real.exp (lam (n + 1) * x) *
          (∫ x₀ in Set.Ioi x, Real.exp (-(lam (n + 1) * x₀)) * g x₀) +
        (Gstar (lam (n + 1)) / (1 - Fstar n (lam (n + 1)))) *
          (lam (n + 1) * Real.exp (lam (n + 1) * x) *
            ∫ x₀ in Set.Ioi x, Real.exp (-(lam (n + 1) * x₀)) *
              mnG1ResidualDensity g Gstar Fstar lam n x₀) := by
  rw [mnG1ResidualDensity]

end TiltedResidual

/-! ### 3. Laplace–Stieltjes Transform and Equal-Rate Higher Derivatives -/

section ResidualLaplace

/-- The conditional residual service-time Laplace–Stieltjes transform $F_n^*(s)$ in the
$M_n/G/1$ queue. -/
def mnG1ResidualLaplace (ν : Measure ℝ) (lam : ℕ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  serviceLaplace (mnG1ResidualMeasure ν lam n) s

lemma mnG1ResidualLaplace_def (ν : Measure ℝ) (lam : ℕ → ℝ) (n : ℕ) :
    mnG1ResidualLaplace ν lam n = fun s ↦ serviceLaplace (mnG1ResidualMeasure ν lam n) s := by
  ext s; unfold mnG1ResidualLaplace; rfl

@[simp, grind =]
lemma mnG1ResidualLaplace_apply (ν : Measure ℝ) (lam : ℕ → ℝ) (n : ℕ) (s : ℝ) :
    mnG1ResidualLaplace ν lam n s = serviceLaplace (mnG1ResidualMeasure ν lam n) s :=
  congrFun (mnG1ResidualLaplace_def ν lam n) s

theorem mnG1ResidualLaplace_zero (ν : Measure ℝ) (lam : ℕ → ℝ) (s : ℝ) :
    mnG1ResidualLaplace ν lam 0 s = serviceLaplace ν s := by
  rw [mnG1ResidualLaplace_apply, mnG1ResidualMeasure_zero]

/-- Positivity bound for `mnG1ResidualLaplace` at nonnegative arguments. -/
theorem mnG1ResidualLaplace_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {lam : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ k ∈ Finset.Icc 1 n, 0 < lam k) {s : ℝ} (hs : 0 ≤ s) :
    0 < mnG1ResidualLaplace ν lam n s := by
  have _ := isProbabilityMeasure_mnG1ResidualMeasure hsupp n hpos
  exact serviceLaplace_pos_of_Iic_zero (mnG1ResidualMeasure_Iic_zero ν hsupp lam n) hs

/-- Strict sub-unity bound for `mnG1ResidualLaplace` at positive arguments. -/
theorem mnG1ResidualLaplace_lt_one {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {lam : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ k ∈ Finset.Icc 1 n, 0 < lam k) {s : ℝ} (hs : 0 < s) :
    mnG1ResidualLaplace ν lam n s < 1 := by
  have _ := isProbabilityMeasure_mnG1ResidualMeasure hsupp n hpos
  exact serviceLaplace_lt_one_of_Iic_zero (mnG1ResidualMeasure_Iic_zero ν hsupp lam n) hs

private lemma integrable_exp_neg_dom {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ g : ℝ → ℝ, Integrable g μ ∧
      ∀ y > 0, ∀ u ∈ Set.Ioo (0 : ℝ) y, |Real.exp (-(s * (y - u)))| ≤ g y := by
  refine ⟨fun _ ↦ 1, integrable_const 1, fun y _ u hu ↦ ?_⟩
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg hs (sub_nonneg.mpr hu.2.le))

/-- Recursive formula for `mnG1ResidualLaplace` at `s ≠ lam (n + 1)` (Kerner 2008;
Economou and Manou 2015, Theorem 3.1). -/
theorem mnG1ResidualLaplace_succ_of_ne {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {lam : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ k ∈ Finset.Icc 1 (n + 1), 0 < lam k) {s : ℝ} (hs : 0 ≤ s)
    (hne : s ≠ lam (n + 1)) :
    mnG1ResidualLaplace ν lam (n + 1) s =
      (lam (n + 1) / (s - lam (n + 1))) *
        (serviceLaplace ν (lam (n + 1)) * (1 - mnG1ResidualLaplace ν lam n s) /
          (1 - mnG1ResidualLaplace ν lam n (lam (n + 1))) - serviceLaplace ν s) := by
  have hpos_n : ∀ k ∈ Finset.Icc 1 n, 0 < lam k :=
    fun k hk ↦ hpos k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ n)⟩)
  have _ := isProbabilityMeasure_mnG1ResidualMeasure hsupp n hpos_n
  have hl : 0 < lam (n + 1) := hpos (n + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 n, le_rfl⟩)
  have hsupp_n := mnG1ResidualMeasure_Iic_zero ν hsupp lam n
  have hmeas : Measurable (fun x : ℝ ↦ Real.exp (-(s * x))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg
  rw [mnG1ResidualLaplace_apply, serviceLaplace_apply,
    integral_mnG1ResidualMeasure_succ hsupp hpos hmeas (integrable_exp_neg_dom hs)
      (integrable_exp_neg_dom hs)]
  have h_eval : ∀ (μ : Measure ℝ), [IsProbabilityMeasure μ] → μ (Set.Iic 0) = 0 →
      ∫ y, tiltedResidualOp (lam (n + 1)) (fun x ↦ Real.exp (-(s * x))) y ∂μ =
        (lam (n + 1) / (s - lam (n + 1))) *
          (serviceLaplace μ (lam (n + 1)) - serviceLaplace μ s) := by
    intro μ _ hμ0
    have hae : (fun y ↦ tiltedResidualOp (lam (n + 1)) (fun x ↦ Real.exp (-(s * x))) y) =ᵐ[μ]
        fun y ↦ (lam (n + 1) / (s - lam (n + 1))) *
          (Real.exp (-(lam (n + 1) * y)) - Real.exp (-(s * y))) := by
      filter_upwards [ae_nonneg_of_Iic_zero hμ0] with y hy
      exact tiltedResidualOp_exp_of_ne hne hy
    rw [integral_congr_ae hae, integral_const_mul,
      integral_sub (integrable_exp_neg_of_Iic_zero hμ0 hl.le)
        (integrable_exp_neg_of_Iic_zero hμ0 hs),
      serviceLaplace_apply, serviceLaplace_apply]
  rw [h_eval ν hsupp, h_eval (mnG1ResidualMeasure ν lam n) hsupp_n]
  have hFn_ne : 1 - mnG1ResidualLaplace ν lam n (lam (n + 1)) ≠ 0 :=
    sub_ne_zero.mpr (mnG1ResidualLaplace_lt_one hsupp hpos_n hl).ne'
  rw [mnG1ResidualLaplace_apply] at hFn_ne
  simp only [mnG1ResidualLaplace_apply]
  have h_sub_ne : s - lam (n + 1) ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hFn_ne, h_sub_ne]
  ring

private lemma abs_neg_pow_mul_exp_le_factorial_div {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    (k : ℕ) :
    |(-x) ^ k * Real.exp (-(c * x))| ≤ (k.factorial : ℝ) / c ^ k := by
  have hcx : 0 ≤ c * x := mul_nonneg hc.le hx
  have h1 : (c * x) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * x) :=
    Real.pow_div_factorial_le_exp (c * x) hcx k
  have h2 : (c * x) ^ k * Real.exp (-(c * x)) ≤ (k.factorial : ℝ) := by
    rw [Real.exp_neg]
    have hmul : (c * x) ^ k ≤ Real.exp (c * x) * (k.factorial : ℝ) := by
      rwa [div_le_iff₀ (by positivity)] at h1
    rw [mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith [hmul]
  have h3 : x ^ k * Real.exp (-(c * x)) ≤ (k.factorial : ℝ) / c ^ k := by
    rw [le_div_iff₀ (pow_pos hc k)]
    calc
      x ^ k * Real.exp (-(c * x)) * c ^ k = (c * x) ^ k * Real.exp (-(c * x)) := by
        rw [mul_pow]; ring
      _ ≤ (k.factorial : ℝ) := h2
  rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hx, abs_of_pos (Real.exp_pos _)]
  exact h3

/-- Higher-order equal-rate derivative recursion for `mnG1ResidualLaplace` at `s = lam (n + 1)`
(Oz, Adan, and Haviv 2017, Theorem 6). -/
theorem iteratedDeriv_mnG1ResidualLaplace_succ_self {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {lam : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ k ∈ Finset.Icc 1 (n + 1), 0 < lam k) (k : ℕ) :
    iteratedDeriv k (mnG1ResidualLaplace ν lam (n + 1)) (lam (n + 1)) =
      (lam (n + 1) / (1 - mnG1ResidualLaplace ν lam n (lam (n + 1)))) * (1 / ((k : ℝ) + 1)) *
        (-serviceLaplace ν (lam (n + 1)) *
            iteratedDeriv (k + 1) (mnG1ResidualLaplace ν lam n) (lam (n + 1)) +
          iteratedDeriv (k + 1) (serviceLaplace ν) (lam (n + 1)) *
            (mnG1ResidualLaplace ν lam n (lam (n + 1)) - 1)) := by
  have hpos_n : ∀ m ∈ Finset.Icc 1 n, 0 < lam m :=
    fun m hm ↦ hpos m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
      (Finset.mem_Icc.mp hm).2.trans (Nat.le_succ n)⟩)
  have _ := isProbabilityMeasure_mnG1ResidualMeasure hsupp (n + 1) hpos
  have _ := isProbabilityMeasure_mnG1ResidualMeasure hsupp n hpos_n
  have hl : 0 < lam (n + 1) := hpos (n + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 n, le_rfl⟩)
  have hsupp_n1 := mnG1ResidualMeasure_Iic_zero ν hsupp lam (n + 1)
  have hsupp_n := mnG1ResidualMeasure_Iic_zero ν hsupp lam n
  rw [mnG1ResidualLaplace_def, iteratedDeriv_serviceLaplace hsupp_n1 k hl,
    mnG1ResidualLaplace_def, iteratedDeriv_serviceLaplace hsupp_n (k + 1) hl,
    iteratedDeriv_serviceLaplace hsupp (k + 1) hl]
  dsimp only
  let f : ℝ → ℝ := fun x ↦ (-x) ^ k * Real.exp (-(lam (n + 1) * x))
  have hf_meas : Measurable f :=
    ((measurable_id.neg.pow_const k).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg))
  have hdom : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ],
      ∃ g : ℝ → ℝ, Integrable g μ ∧ ∀ y > 0, ∀ u ∈ Set.Ioo (0 : ℝ) y, |f (y - u)| ≤ g y := by
    intro μ _
    refine ⟨fun _ ↦ (k.factorial : ℝ) / lam (n + 1) ^ k, integrable_const _, fun y _ u hu ↦ ?_⟩
    exact abs_neg_pow_mul_exp_le_factorial_div hl (sub_nonneg.mpr hu.2.le) k
  rw [integral_mnG1ResidualMeasure_succ hsupp hpos hf_meas hdom hdom]
  have h_eval : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Set.Iic 0) = 0 →
      ∫ y, tiltedResidualOp (lam (n + 1)) f y ∂μ =
        -(lam (n + 1) / ((k : ℝ) + 1)) *
          ∫ y, (-y) ^ (k + 1) * Real.exp (-(lam (n + 1) * y)) ∂μ := by
    intro μ _ hμ0
    have hae : (fun y ↦ tiltedResidualOp (lam (n + 1)) f y) =ᵐ[μ]
        fun y ↦ -(lam (n + 1) / ((k : ℝ) + 1)) *
          ((-y) ^ (k + 1) * Real.exp (-(lam (n + 1) * y))) := by
      filter_upwards [ae_nonneg_of_Iic_zero hμ0] with y hy
      rw [tiltedResidualOp_neg_pow_mul_exp k hy, mul_assoc]
    rw [integral_congr_ae hae, integral_const_mul]
  rw [h_eval ν hsupp, h_eval (mnG1ResidualMeasure ν lam n) hsupp_n]
  have hFn_ne : 1 - serviceLaplace (mnG1ResidualMeasure ν lam n) (lam (n + 1)) ≠ 0 := by
    have hlt := mnG1ResidualLaplace_lt_one hsupp hpos_n hl
    rw [mnG1ResidualLaplace_apply] at hlt
    exact sub_ne_zero.mpr hlt.ne'
  have h_num_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have _ := h_num_ne
  have _ := hFn_ne
  field_simp
  ring

/-- Equal-rate evaluation `mnG1ResidualLaplace ν lam (n + 1) (lam (n + 1))` at $s = \lambda_{n+1}$
(Economou and Manou 2015; Oz, Adan, and Haviv 2017, Theorem 6). -/
theorem mnG1ResidualLaplace_succ_self {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Iic 0) = 0) {lam : ℕ → ℝ} {n : ℕ}
    (hpos : ∀ k ∈ Finset.Icc 1 (n + 1), 0 < lam k) :
    mnG1ResidualLaplace ν lam (n + 1) (lam (n + 1)) =
      (lam (n + 1) / (1 - mnG1ResidualLaplace ν lam n (lam (n + 1)))) *
        (-serviceLaplace ν (lam (n + 1)) *
            deriv (mnG1ResidualLaplace ν lam n) (lam (n + 1)) +
          deriv (serviceLaplace ν) (lam (n + 1)) *
            (mnG1ResidualLaplace ν lam n (lam (n + 1)) - 1)) := by
  have h0 := iteratedDeriv_mnG1ResidualLaplace_succ_self hsupp hpos 0
  simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.cast_zero, zero_add, div_one, mul_one] at h0
  exact h0

end ResidualLaplace

end ProbabilityTheory

end

