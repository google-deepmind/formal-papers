module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Group.Integral

/-!
# Power-Angle Subharmonic and Plurisubharmonic Kernels

Defines the planar power-angle kernel `Complex.powerAngleKernel α w = ‖w‖ ^ α * cos (α * arg w)`,
establishes its continuity on `ℂ` for `α > 0`, harmonicity on the slit plane, punctured and
holomorphic-pullback subharmonicity of `powerAngleKernel α` for `0 < α ≤ 1` and of
`-powerAngleKernel α` for `1 ≤ α < 2`, the Hollenbeck–Verbitsky plurisubharmonicity criterion on
`ℂ × ℂ`, disc circle-average bounds, and sharpness witnesses at `α = 3/2, 5/2, 7/2`.

## Main declarations

* `Complex.powerAngleKernel`, `Complex.powerAngleKernel_def`, `Complex.powerAngleKernel_zero`,
  `Complex.powerAngleKernel_eq_re_cpow`, `Complex.abs_powerAngleKernel_le`,
  `Complex.powerAngleKernel_conj`, `Complex.powerAngleKernel_smul_nonneg`,
  `Complex.powerAngleKernel_one_eq_re`, `Complex.powerAngleKernel_two_eq_re_sq`,
  `Complex.continuousOn_powerAngleKernel_ne_zero`, `Complex.continuous_powerAngleKernel`:
  definition, algebraic symmetries, and continuity of the power-angle kernel.
* `Complex.harmonicOnNhd_powerAngleKernel_slitPlane`, `Complex.harmonicOnNhd_powerAngleKernel_one`,
  `Complex.harmonicOnNhd_powerAngleKernel_two`: harmonicity on the slit plane and globally at
  `α = 1, 2`.
* `Complex.subharmonicOn_powerAngleKernel_punctured`,
  `Complex.subharmonicOn_neg_powerAngleKernel_punctured`: subharmonicity on `ℂ \ {0}` via upper
  envelope representation across the negative real axis.
* `Complex.subharmonicOn_le_circleAverage`, `Complex.subharmonicOn_powerAngleKernel_comp`,
  `Complex.subharmonicOn_neg_powerAngleKernel_comp`,
  `Complex.powerAngleKernel_comp_le_circleAverage`,
  `Complex.neg_powerAngleKernel_comp_le_circleAverage`: subharmonicity and circle-average
  mean-value inequalities for holomorphic pullbacks `z ↦ ±powerAngleKernel α (H z)`.
* `Complex.isPlurisubharmonicOn_powerAngleKernel_comp`,
  `Complex.isPlurisubharmonicOn_neg_powerAngleKernel_comp`,
  `Complex.isPlurisubharmonicOn_powerAngleKernel_mul`,
  `Complex.isPlurisubharmonicOn_neg_powerAngleKernel_mul`: plurisubharmonicity of pullbacks and of
  `(z, w) ↦ ±powerAngleKernel α (z * w)` on `ℂ × ℂ` (Hollenbeck–Verbitsky).
* `Complex.not_subharmonicOn_powerAngleKernel_three_halves`,
  `Complex.not_subharmonicOn_neg_powerAngleKernel_five_halves`,
  `Complex.not_subharmonicOn_powerAngleKernel_seven_halves`: sharpness counterexamples showing
  failure of subharmonicity outside the respective exponent regimes.

## References

* Vladan Jaguzović, *On Hollenbeck-Verbitsky conjecture for $4/3 < p < 2$ and reverse Riesz-type
  inequalities for $2<p<4$*, arXiv:2408.17093 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate Pointwise

namespace Complex

/-! ### Definition, algebraic symmetries, and continuity -/

section Kernel

/-- The planar power-angle kernel `w ↦ ‖w‖ ^ α * Real.cos (α * Complex.arg w)`. -/
def powerAngleKernel (α : ℝ) (w : ℂ) : ℝ :=
  ‖w‖ ^ α * Real.cos (α * arg w)

/-- Explicit formula for `Complex.powerAngleKernel`. -/
theorem powerAngleKernel_def (α : ℝ) (w : ℂ) :
    powerAngleKernel α w = ‖w‖ ^ α * Real.cos (α * arg w) := by
  rw [powerAngleKernel]

/-- At the origin, the power-angle kernel vanishes for every positive exponent `α > 0`. -/
@[simp]
theorem powerAngleKernel_zero {α : ℝ} (hα : 0 < α) : powerAngleKernel α 0 = 0 := by
  simp [powerAngleKernel_def, Real.zero_rpow hα.ne']

/-- Everywhere on `ℂ`, `powerAngleKernel α w` equals the real part of the principal complex power
`w ^ (α : ℂ)`. -/
theorem powerAngleKernel_eq_re_cpow (α : ℝ) (w : ℂ) :
    powerAngleKernel α w = (w ^ (α : ℂ)).re := by
  rw [powerAngleKernel_def, Complex.cpow_ofReal_re, mul_comm α (arg w)]

/-- Pointwise bound `|powerAngleKernel α w| ≤ ‖w‖ ^ α`. -/
theorem abs_powerAngleKernel_le (α : ℝ) (w : ℂ) :
    |powerAngleKernel α w| ≤ ‖w‖ ^ α := by
  rw [powerAngleKernel_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) α)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg w) α) (Real.abs_cos_le_one _)

/-- Conjugation symmetry of `Complex.powerAngleKernel`. -/
theorem powerAngleKernel_conj (α : ℝ) (w : ℂ) :
    powerAngleKernel α (conj w) = powerAngleKernel α w := by
  rw [powerAngleKernel_def, powerAngleKernel_def, norm_conj, arg_conj]
  split_ifs with h
  · rw [h]
  · rw [mul_neg, Real.cos_neg]

/-- Positive homogeneity of `Complex.powerAngleKernel` under nonnegative real scalar
multiplication. -/
theorem powerAngleKernel_smul_nonneg (α : ℝ) {r : ℝ} (hr : 0 ≤ r) (w : ℂ) :
    powerAngleKernel α (r • w) = r ^ α * powerAngleKernel α w := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp only [zero_smul, powerAngleKernel_def, norm_zero, arg_zero, mul_zero, Real.cos_zero,
      mul_one]
    by_cases hα : α = 0
    · subst hα; simp
    · rw [Real.zero_rpow hα, zero_mul]
  · rw [powerAngleKernel_def, powerAngleKernel_def, Complex.real_smul, norm_mul,
      Complex.norm_of_nonneg hr_pos.le, Real.mul_rpow hr_pos.le (norm_nonneg w),
      Complex.arg_ofReal_mul hr_pos w, mul_assoc]

/-- Base case `α = 1`: `powerAngleKernel 1 w = w.re`. -/
theorem powerAngleKernel_one_eq_re (w : ℂ) : powerAngleKernel 1 w = w.re := by
  rw [powerAngleKernel_def, Real.rpow_one, one_mul, Complex.norm_mul_cos_arg]

/-- Exponent `α = 2`: `powerAngleKernel 2 w = (w ^ 2).re`. -/
theorem powerAngleKernel_two_eq_re_sq (w : ℂ) : powerAngleKernel 2 w = (w ^ 2).re := by
  rw [powerAngleKernel_eq_re_cpow, show ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
    Complex.cpow_natCast]

private def branchPlus (α : ℝ) (w : ℂ) : ℝ :=
  (Complex.exp ((α * Real.pi : ℝ) * I) * (-w) ^ (α : ℂ)).re

private def branchMinus (α : ℝ) (w : ℂ) : ℝ :=
  (Complex.exp (-(α * Real.pi : ℝ) * I) * (-w) ^ (α : ℂ)).re

private lemma branchPlus_eq (α : ℝ) (w : ℂ) :
    branchPlus α w = ‖w‖ ^ α * Real.cos (α * Real.pi + α * (-w).arg) := by
  rw [branchPlus, Complex.exp_ofReal_mul_I, Complex.cpow_ofReal, norm_neg]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one,
    Complex.add_im, zero_add]
  rw [Real.cos_add, mul_comm (-w).arg α]
  ring

private lemma branchMinus_eq (α : ℝ) (w : ℂ) :
    branchMinus α w = ‖w‖ ^ α * Real.cos (α * Real.pi - α * (-w).arg) := by
  rw [branchMinus,
    show -(α * Real.pi : ℝ) * I = ((-(α * Real.pi) : ℝ) : ℂ) * I by push_cast; rfl,
    Complex.exp_ofReal_mul_I, Complex.cpow_ofReal, norm_neg]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one,
    Complex.add_im, zero_add]
  rw [Real.cos_neg, Real.sin_neg, Real.cos_sub, mul_comm (-w).arg α]
  ring

private lemma powerAngleKernel_eq_branchPlus {α : ℝ} {w : ℂ} (hre : w.re < 0) (him : 0 ≤ w.im) :
    powerAngleKernel α w = branchPlus α w := by
  rw [powerAngleKernel_def, branchPlus_eq]
  congr 1
  rcases him.eq_or_lt with him0 | him_pos
  · have h1 : w.arg = Real.pi := Complex.arg_eq_pi_iff.2 ⟨hre, him0.symm⟩
    have h2 : (-w).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨by simp [hre.le], by simp [← him0]⟩
    rw [h1, h2, mul_zero, add_zero]
  · have h := Complex.arg_neg_eq_arg_sub_pi_of_im_pos him_pos
    rw [show α * w.arg = α * Real.pi + α * (-w).arg by rw [h]; ring]

private lemma powerAngleKernel_eq_branchMinus {α : ℝ} {w : ℂ} (hre : w.re < 0) (him : w.im ≤ 0) :
    powerAngleKernel α w = branchMinus α w := by
  rw [powerAngleKernel_def, branchMinus_eq]
  congr 1
  rcases him.eq_or_lt with him0 | him_neg
  · have h1 : w.arg = Real.pi := Complex.arg_eq_pi_iff.2 ⟨hre, him0⟩
    have h2 : (-w).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨by simp [hre.le], by simp [him0]⟩
    rw [h1, h2, mul_zero, sub_zero]
  · have h := Complex.arg_neg_eq_arg_add_pi_of_im_neg him_neg
    rw [show α * w.arg = -(α * Real.pi - α * (-w).arg) by rw [h]; ring, Real.cos_neg]

private lemma branchPlus_harmonicOnNhd (α : ℝ) :
    HarmonicOnNhd (branchPlus α) {w : ℂ | w.re < 0} := by
  intro w hw
  have hmem : -w ∈ slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hw))
  have hana :
      AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp ((α * Real.pi : ℝ) * I) * (-z) ^ (α : ℂ)) w :=
    analyticAt_const.mul ((analyticAt_id.neg).cpow analyticAt_const hmem)
  exact hana.harmonicAt_re

private lemma branchMinus_harmonicOnNhd (α : ℝ) :
    HarmonicOnNhd (branchMinus α) {w : ℂ | w.re < 0} := by
  intro w hw
  have hmem : -w ∈ slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hw))
  have hana : AnalyticAt ℂ
      (fun z : ℂ ↦ Complex.exp (-(α * Real.pi : ℝ) * I) * (-z) ^ (α : ℂ)) w :=
    analyticAt_const.mul ((analyticAt_id.neg).cpow analyticAt_const hmem)
  exact hana.harmonicAt_re

/-- The power-angle kernel is harmonic on the slit plane for every real exponent `α`. -/
theorem harmonicOnNhd_powerAngleKernel_slitPlane (α : ℝ) :
    HarmonicOnNhd (powerAngleKernel α) slitPlane := by
  intro w hw
  have hana : AnalyticAt ℂ (fun z : ℂ ↦ z ^ (α : ℂ)) w :=
    analyticAt_id.cpow analyticAt_const hw
  exact (harmonicAt_congr_nhds (Filter.Eventually.of_forall (powerAngleKernel_eq_re_cpow α))).2
    hana.harmonicAt_re

private lemma continuousOn_powerAngleKernel_re_neg (α : ℝ) :
    ContinuousOn (powerAngleKernel α) {w : ℂ | w.re < 0} := by
  intro w hw
  have hopen : IsOpen {z : ℂ | z.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 hopen w hw
  have hcb_sub : closedBall w (r / 2) ⊆ {z : ℂ | z.re < 0} :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrsub
  let s₁ := closedBall w (r / 2) ∩ {z : ℂ | 0 ≤ z.im}
  let s₂ := closedBall w (r / 2) ∩ {z : ℂ | z.im ≤ 0}
  have hs₁ : IsClosed s₁ :=
    isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im)
  have hs₂ : IsClosed s₂ :=
    isClosed_closedBall.inter (isClosed_le Complex.continuous_im continuous_const)
  have hc₁ : ContinuousOn (powerAngleKernel α) s₁ :=
    ((branchPlus_harmonicOnNhd α).continuousOn.mono (inter_subset_left.trans hcb_sub)).congr
      fun _ hz ↦ powerAngleKernel_eq_branchPlus (hcb_sub hz.1) hz.2
  have hc₂ : ContinuousOn (powerAngleKernel α) s₂ :=
    ((branchMinus_harmonicOnNhd α).continuousOn.mono (inter_subset_left.trans hcb_sub)).congr
      fun _ hz ↦ powerAngleKernel_eq_branchMinus (hcb_sub hz.1) hz.2
  have hunion : s₁ ∪ s₂ = closedBall w (r / 2) := by
    ext z
    simp only [s₁, s₂, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_total 0 z.im with hz | hz
      · exact Or.inl ⟨h, hz⟩
      · exact Or.inr ⟨h, hz⟩
  have hcb_cont : ContinuousOn (powerAngleKernel α) (closedBall w (r / 2)) := by
    rw [← hunion]
    exact hc₁.union_of_isClosed hc₂ hs₁ hs₂
  exact (hcb_cont.continuousAt (closedBall_mem_nhds w (half_pos hr))).continuousWithinAt

/-- Away from the origin, `powerAngleKernel α` is continuous for every real exponent `α`. -/
theorem continuousOn_powerAngleKernel_ne_zero (α : ℝ) :
    ContinuousOn (powerAngleKernel α) ({0}ᶜ) := by
  have hunion : ({0}ᶜ : Set ℂ) = slitPlane ∪ {w : ℂ | w.re < 0} := by
    ext w
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, Complex.mem_slitPlane_iff,
      mem_ofPred_eq]
    constructor
    · intro hw
      by_cases hre : 0 < w.re
      · exact Or.inl (Or.inl hre)
      · by_cases him : w.im ≠ 0
        · exact Or.inl (Or.inr him)
        · push Not at hre him
          refine Or.inr (lt_of_le_of_ne hre fun hre0 ↦ hw ?_)
          exact Complex.ext hre0 him
    · rintro ((h | h) | h) <;> intro hw <;> subst hw <;> simp at h
  rw [hunion]
  exact (continuousOn_union_iff_of_isOpen Complex.isOpen_slitPlane
    (isOpen_lt Complex.continuous_re continuous_const)).2
    ⟨(harmonicOnNhd_powerAngleKernel_slitPlane α).continuousOn,
      continuousOn_powerAngleKernel_re_neg α⟩

/-- For every positive exponent `α > 0`, `powerAngleKernel α` is continuous on all of `ℂ`. -/
theorem continuous_powerAngleKernel {α : ℝ} (hα : 0 < α) :
    Continuous (powerAngleKernel α) := by
  rw [continuous_iff_continuousAt]
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · have hnorm : Tendsto (fun z : ℂ ↦ ‖z‖ ^ α) (𝓝 0) (𝓝 0) := by
      have h := ((Real.continuous_rpow_const hα.le).comp continuous_norm).tendsto (0 : ℂ)
      simpa [Function.comp_def, norm_zero, Real.zero_rpow hα.ne'] using h
    rw [ContinuousAt, powerAngleKernel_zero hα, Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendsto_nhds] at hnorm
    filter_upwards [hnorm ε hε] with z hz
    rw [Real.dist_eq, sub_zero]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) α)] at hz
    exact (abs_powerAngleKernel_le α z).trans_lt hz
  · exact (continuousOn_powerAngleKernel_ne_zero α).continuousAt
      (isOpen_compl_singleton.mem_nhds hw)

end Kernel

/-! ### Global harmonicity at α = 1, 2 and punctured subharmonicity -/

section SubharmonicPunctured

/-- Base case `α = 1`: `powerAngleKernel 1` is globally harmonic on `ℂ`. -/
theorem harmonicOnNhd_powerAngleKernel_one : HarmonicOnNhd (powerAngleKernel 1) univ := by
  have heq : powerAngleKernel 1 = fun w : ℂ ↦ w.re := funext powerAngleKernel_one_eq_re
  rw [heq]
  intro w _
  exact analyticAt_id.harmonicAt_re

/-- At `α = 2`, `powerAngleKernel 2` is globally harmonic on `ℂ`. -/
theorem harmonicOnNhd_powerAngleKernel_two : HarmonicOnNhd (powerAngleKernel 2) univ := by
  have heq : powerAngleKernel 2 = fun w : ℂ ↦ (w ^ 2).re := funext powerAngleKernel_two_eq_re_sq
  rw [heq]
  intro w _
  exact (analyticAt_id.pow 2).harmonicAt_re

private lemma branchPlus_sub_branchMinus (α : ℝ) (w : ℂ) :
    branchPlus α w - branchMinus α w =
      -(2 * ‖w‖ ^ α * Real.sin (α * Real.pi) * Real.sin (α * (-w).arg)) := by
  rw [branchPlus_eq, branchMinus_eq, Real.cos_add, Real.cos_sub]
  ring

private lemma sin_mul_neg_arg_nonpos_of_im_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    {w : ℂ} (hre : w.re < 0) (him : 0 ≤ w.im) :
    Real.sin (α * (-w).arg) ≤ 0 := by
  have hre_neg : 0 < (-w).re := by simpa using hre
  have habs : |(-w).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre_neg)
  have hle0 : (-w).arg ≤ 0 := by
    rcases him.eq_or_lt with him0 | him_pos
    · have : (-w).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨hre_neg.le, by simp [← him0]⟩
      rw [this]
    · exact (Complex.arg_neg_iff.2 (by simpa using him_pos)).le
  have h1 : α * (-w).arg ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα0 hle0
  have h2 : -Real.pi ≤ α * (-w).arg := by
    have hlt : -(Real.pi / 2) < (-w).arg := (abs_lt.1 habs).1
    have hmul : 2 * (-w).arg ≤ α * (-w).arg := mul_le_mul_of_nonpos_right hα2 hle0
    linarith
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h1 h2

private lemma sin_mul_neg_arg_nonneg_of_im_nonpos {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    {w : ℂ} (hre : w.re < 0) (him : w.im ≤ 0) :
    0 ≤ Real.sin (α * (-w).arg) := by
  have hre_neg : 0 < (-w).re := by simpa using hre
  have habs : |(-w).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre_neg)
  have hge0 : 0 ≤ (-w).arg := Complex.arg_nonneg_iff.2 (by simpa using him)
  have h1 : 0 ≤ α * (-w).arg := mul_nonneg hα0 hge0
  have h2 : α * (-w).arg ≤ Real.pi := by
    have hlt : (-w).arg < Real.pi / 2 := (abs_lt.1 habs).2
    have hmul : α * (-w).arg ≤ 2 * (-w).arg := mul_le_mul_of_nonneg_right hα2 hge0
    linarith
  exact Real.sin_nonneg_of_nonneg_of_le_pi h1 h2

private lemma powerAngleKernel_eq_max_of_re_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {w : ℂ} (hre : w.re < 0) :
    powerAngleKernel α w = max (branchPlus α w) (branchMinus α w) := by
  have hsin_pi : 0 ≤ Real.sin (α * Real.pi) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hα0.le Real.pi_pos.le)
      (mul_le_of_le_one_left Real.pi_pos.le hα1)
  have hdiff := branchPlus_sub_branchMinus α w
  rcases le_total 0 w.im with him | him
  · have hs := sin_mul_neg_arg_nonpos_of_im_nonneg hα0.le (hα1.trans (by norm_num)) hre him
    have hle : branchMinus α w ≤ branchPlus α w := by
      have hprod : 2 * ‖w‖ ^ α * Real.sin (α * Real.pi) * Real.sin (α * (-w).arg) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (norm_nonneg w) α)) hsin_pi) hs
      linarith
    rw [powerAngleKernel_eq_branchPlus hre him, max_eq_left hle]
  · have hs := sin_mul_neg_arg_nonneg_of_im_nonpos hα0.le (hα1.trans (by norm_num)) hre him
    have hle : branchPlus α w ≤ branchMinus α w := by
      have hprod : 0 ≤ 2 * ‖w‖ ^ α * Real.sin (α * Real.pi) * Real.sin (α * (-w).arg) :=
        mul_nonneg
          (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (norm_nonneg w) α)) hsin_pi) hs
      linarith
    rw [powerAngleKernel_eq_branchMinus hre him, max_eq_right hle]

private lemma neg_powerAngleKernel_eq_max_of_re_neg {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2)
    {w : ℂ} (hre : w.re < 0) :
    -powerAngleKernel α w = max (-branchPlus α w) (-branchMinus α w) := by
  have hsin_pi : Real.sin (α * Real.pi) ≤ 0 :=
    TauCeti.sin_nonpos_of_pi_le_of_le_two_pi (le_mul_of_one_le_left Real.pi_pos.le hα1)
      (by nlinarith [Real.pi_pos])
  have hdiff := branchPlus_sub_branchMinus α w
  rcases le_total 0 w.im with him | him
  · have hs := sin_mul_neg_arg_nonpos_of_im_nonneg (by linarith) hα2.le hre him
    have hle : -branchMinus α w ≤ -branchPlus α w := by
      have hprod : 0 ≤ 2 * ‖w‖ ^ α * Real.sin (α * Real.pi) * Real.sin (α * (-w).arg) :=
        mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg zero_le_two (Real.rpow_nonneg (norm_nonneg w) α)) hsin_pi) hs
      linarith
    rw [powerAngleKernel_eq_branchPlus hre him, max_eq_left hle]
  · have hs := sin_mul_neg_arg_nonneg_of_im_nonpos (by linarith) hα2.le hre him
    have hle : -branchPlus α w ≤ -branchMinus α w := by
      have hprod : 2 * ‖w‖ ^ α * Real.sin (α * Real.pi) * Real.sin (α * (-w).arg) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg zero_le_two (Real.rpow_nonneg (norm_nonneg w) α)) hsin_pi) hs
      linarith
    rw [powerAngleKernel_eq_branchMinus hre him, max_eq_right hle]

/-- Punctured subharmonicity for `0 < α ≤ 1`: `powerAngleKernel α` is subharmonic on `ℂ \ {0}`. -/
theorem subharmonicOn_powerAngleKernel_punctured {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    TauCeti.SubharmonicOn (powerAngleKernel α) ({0}ᶜ) := by
  refine TauCeti.subharmonicOn_of_locally_subharmonicOn fun w hw ↦ ?_
  by_cases hslit : w ∈ slitPlane
  · refine ⟨slitPlane, Complex.isOpen_slitPlane, hslit, ?_⟩
    exact (harmonicOnNhd_powerAngleKernel_slitPlane α).subharmonicOn.mono inter_subset_right
  · have hre : w.re < 0 := by
      rw [Complex.mem_slitPlane_iff] at hslit
      push Not at hslit
      refine lt_of_le_of_ne hslit.1 fun h0 ↦ hw ?_
      exact Complex.ext h0 hslit.2
    refine ⟨{z : ℂ | z.re < 0}, isOpen_lt Complex.continuous_re continuous_const, hre, ?_⟩
    have hsub : TauCeti.SubharmonicOn (branchPlus α ⊔ branchMinus α) ({z : ℂ | z.re < 0}) :=
      (branchPlus_harmonicOnNhd α).subharmonicOn.sup (branchMinus_harmonicOnNhd α).subharmonicOn
        (isOpen_lt Complex.continuous_re continuous_const)
    refine (hsub.mono inter_subset_right).congr (isOpen_compl_singleton.inter
      (isOpen_lt Complex.continuous_re continuous_const)) fun z hz ↦ ?_
    exact powerAngleKernel_eq_max_of_re_neg hα0 hα1 hz.2

/-- Punctured subharmonicity for `1 ≤ α < 2`: `-powerAngleKernel α` is subharmonic on
`ℂ \ {0}`. -/
theorem subharmonicOn_neg_powerAngleKernel_punctured {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2) :
    TauCeti.SubharmonicOn (-powerAngleKernel α) ({0}ᶜ) := by
  refine TauCeti.subharmonicOn_of_locally_subharmonicOn fun w hw ↦ ?_
  by_cases hslit : w ∈ slitPlane
  · refine ⟨slitPlane, Complex.isOpen_slitPlane, hslit, ?_⟩
    exact (harmonicOnNhd_powerAngleKernel_slitPlane α).neg.subharmonicOn.mono inter_subset_right
  · have hre : w.re < 0 := by
      rw [Complex.mem_slitPlane_iff] at hslit
      push Not at hslit
      refine lt_of_le_of_ne hslit.1 fun h0 ↦ hw ?_
      exact Complex.ext h0 hslit.2
    refine ⟨{z : ℂ | z.re < 0}, isOpen_lt Complex.continuous_re continuous_const, hre, ?_⟩
    have hsub : TauCeti.SubharmonicOn ((-branchPlus α) ⊔ (-branchMinus α))
        ({z : ℂ | z.re < 0}) :=
      (branchPlus_harmonicOnNhd α).neg.subharmonicOn.sup
        (branchMinus_harmonicOnNhd α).neg.subharmonicOn
        (isOpen_lt Complex.continuous_re continuous_const)
    refine (hsub.mono inter_subset_right).congr (isOpen_compl_singleton.inter
      (isOpen_lt Complex.continuous_re continuous_const)) fun z hz ↦ ?_
    exact neg_powerAngleKernel_eq_max_of_re_neg hα1 hα2 hz.2

end SubharmonicPunctured

/-! ### Circle-average bridge and holomorphic pullback subharmonicity -/

section HolomorphicPullback

/-- A continuous subharmonic function on `U ⊆ ℂ` satisfies the disc circle-average mean-value
inequality whenever `closedBall c |R| ⊆ U`. -/
theorem subharmonicOn_le_circleAverage {u : ℂ → ℝ} {U : Set ℂ}
    (hu : TauCeti.SubharmonicOn u U) {c : ℂ} {R : ℝ} (hD : closedBall c |R| ⊆ U) :
    u c ≤ Real.circleAverage u c R := by
  rcases eq_or_ne R 0 with rfl | hR
  · rw [Real.circleAverage_zero]
  · have hRpos : 0 < |R| := abs_pos.2 hR
    obtain ⟨H, hH, hHc, hHs⟩ :=
      TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
        (hu.continuousOn.mono (sphere_subset_closedBall.trans hD))
    have hle : u c ≤ H c :=
      (hu.mono (ball_subset_closedBall.trans hD)).le_of_le_sphere (hu.continuousOn.mono hD) hH hHc
        (fun x hx ↦ (hHs hx).ge) c (mem_closedBall_self hRpos.le)
    have hcl : InnerProductSpace.HarmonicContOnCl H (ball c |R|) :=
      ⟨hH, by rwa [closure_ball c hRpos.ne']⟩
    have havg : Real.circleAverage H c R = H c := hcl.circleAverage_eq
    rw [Real.circleAverage_congr_sphere hHs.symm, havg]
    exact hle

private lemma setAverage_ball_eq_zero_one (z₀ : ℂ) {r : ℝ} (hr : 0 < r) (f : ℂ → ℝ) :
    ⨍ y in ball z₀ r, f y = ⨍ u in ball (0 : ℂ) 1, f (z₀ + (r : ℂ) * u) := by
  have htr : ∫ y in ball z₀ r, f y = ∫ w in ball (0 : ℂ) r, f (z₀ + w) := by
    rw [TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add]
    congr 1 with w
    rw [add_comm]
  have hball : r • ball (0 : ℂ) 1 = ball (0 : ℂ) r := by
    rw [smul_ball hr.ne', smul_zero, Real.norm_of_nonneg hr.le, mul_one]
  have hsmul := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure ℂ))
    (fun w ↦ f (z₀ + w)) (ball (0 : ℂ) 1) hr
  simp_rw [hball, Complex.real_smul] at hsmul
  have hvol : volume.real (ball z₀ r) =
      r ^ Module.finrank ℝ ℂ * volume.real (ball (0 : ℂ) 1) := by
    have h := Measure.addHaar_ball_of_pos (μ := (volume : Measure ℂ)) z₀ hr
    rw [Measure.real, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hrpow : r ^ Module.finrank ℝ ℂ ≠ 0 := pow_ne_zero _ hr.ne'
  rw [setAverage_eq, setAverage_eq, htr, hvol, hsmul]
  simp only [smul_eq_mul, mul_inv_rev]
  field_simp

private lemma integral_cos_arg_exp_mul_I {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α ≠ 0) (c : ℂ) :
    ∫ θ in (-Real.pi)..Real.pi,
      Real.cos (α * Complex.arg (Complex.exp ((Complex.arg c + (n : ℝ) * θ) * I))) =
      2 * Real.sin (α * Real.pi) / α := by
  let g : ℝ → ℝ := fun x ↦ Real.cos (α * Complex.arg (Complex.exp ((x : ℂ) * I)))
  have hg_per : Function.Periodic g (2 * Real.pi) := fun x ↦ by
    simp only [g, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hg_ioc : EqOn g (fun x ↦ Real.cos (α * x)) (Ioc (-Real.pi) Real.pi) := fun x hx ↦ by
    have harg : Complex.arg (Complex.exp ((x : ℂ) * I)) = x := by
      rw [← Circle.coe_exp x, Circle.arg_exp hx.1 hx.2]
    simp only [g, harg]
  have hg_int_base : IntervalIntegrable g volume (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [hpi, intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
    have hcont : Continuous fun x : ℝ ↦ Real.cos (α * x) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    exact ((hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self).congr_fun (fun x hx ↦ (hg_ioc hx).symm) measurableSet_Ioc
  have hg_int : ∀ t₁ t₂, IntervalIntegrable g volume t₁ t₂ :=
    fun t₁ t₂ ↦ hg_per.intervalIntegrable Real.two_pi_pos.ne' hg_int_base t₁ t₂
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have heq : (fun θ : ℝ ↦
      Real.cos (α * Complex.arg (Complex.exp ((Complex.arg c + (n : ℝ) * θ) * I)))) =
      fun θ ↦ g ((n : ℝ) * θ + Complex.arg c) := by
    funext θ
    simp only [g, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast]
    ring_nf
  rw [heq]
  have h1 := intervalIntegral.integral_comp_mul_left (a := -Real.pi) (b := Real.pi)
    (fun x ↦ g (x + Complex.arg c)) hn_ne
  rw [h1, intervalIntegral.integral_comp_add_right g (Complex.arg c)]
  have hbound : (n : ℝ) * Real.pi + Complex.arg c =
      ((n : ℝ) * (-Real.pi) + Complex.arg c) + (n : ℤ) • (2 * Real.pi) := by
    simp only [zsmul_eq_mul, Int.cast_natCast]
    ring
  rw [hbound, hg_per.intervalIntegral_add_zsmul_eq (n : ℤ) _ hg_int,
    hg_per.intervalIntegral_add_eq _ (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  simp only [zsmul_eq_mul, Int.cast_natCast, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
  have hcos_eq : ∫ x in (-Real.pi)..Real.pi, g x =
      ∫ x in (-Real.pi)..Real.pi, Real.cos (α * x) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact setIntegral_congr_fun measurableSet_Ioc hg_ioc
  rw [hcos_eq, intervalIntegral.integral_comp_mul_left Real.cos hα, integral_cos, smul_eq_mul,
    mul_neg, Real.sin_neg]
  ring

private lemma setAverage_ball_one_powerAngleKernel_mul_pow {α : ℝ} (hα : 0 < α) {n : ℕ}
    (hn : 0 < n) (c : ℂ) :
    ⨍ u in ball (0 : ℂ) 1, powerAngleKernel α (c * u ^ n) =
      (volume.real (ball (0 : ℂ) 1))⁻¹ *
        (‖c‖ ^ α * (1 / ((n : ℝ) * α + 2)) * (2 * Real.sin (α * Real.pi) / α)) := by
  rw [setAverage_eq, smul_eq_mul]
  congr 1
  let f : ℂ → ℝ := fun u ↦ powerAngleKernel α (c * u ^ n)
  let S : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
  let T : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  let g₁ : ℝ → ℝ := fun ρ ↦ ρ ^ ((n : ℝ) * α + 1)
  let g₂ : ℝ → ℝ := fun θ ↦
    ‖c‖ ^ α * Real.cos (α * Complex.arg (Complex.exp ((Complex.arg c + (n : ℝ) * θ) * I)))
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hT_meas : MeasurableSet T := measurableSet_Ioi.prod measurableSet_Ioo
  have hS_sub : S ⊆ T := fun ⟨_, _⟩ ⟨hρ, hθ⟩ ↦ ⟨hρ.1, hθ⟩
  have hf_ind : ∫ u in ball (0 : ℂ) 1, f u = ∫ u : ℂ, (ball (0 : ℂ) 1).indicator f u := by
    rw [integral_indicator measurableSet_ball]
  have hind_eq : EqOn
      (fun p : ℝ × ℝ ↦ p.1 • (ball (0 : ℂ) 1).indicator f (Complex.polarCoord.symm p))
      (S.indicator fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2) T := by
    rintro ⟨ρ, θ⟩ hp
    dsimp only
    have hsymm : Complex.polarCoord.symm (ρ, θ) = (ρ : ℂ) * Complex.exp ((θ : ℂ) * I) := by
      simp [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    by_cases hρ1 : ρ < 1
    · have hpS : (ρ, θ) ∈ S := ⟨⟨hp.1, hρ1⟩, hp.2⟩
      have hmem : (Complex.polarCoord.symm (ρ, θ) : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1]
        exact hρ1
      rw [indicator_of_mem hmem, indicator_of_mem hpS, smul_eq_mul]
      have hprod : c * (Complex.polarCoord.symm (ρ, θ) : ℂ) ^ n =
          (‖c‖ * ρ ^ n : ℝ) • Complex.exp ((Complex.arg c + (n : ℝ) * θ) * I) := by
        rw [hsymm, mul_pow, ← exp_natCast_mul]
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I c]
        rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow, mul_mul_mul_comm,
          ← Complex.exp_add]
        congr 2
        push_cast
        ring
      dsimp only [f, g₁, g₂]
      rw [hprod, powerAngleKernel_smul_nonneg α (mul_nonneg (norm_nonneg c) (pow_nonneg hp.1.le n)),
        powerAngleKernel_def, ← Complex.ofReal_mul (n : ℝ) θ,
        ← Complex.ofReal_add, Complex.norm_exp_ofReal_mul_I, Real.one_rpow, one_mul,
        Real.mul_rpow (norm_nonneg c) (pow_nonneg hp.1.le n), ← Real.rpow_natCast ρ n,
        ← Real.rpow_mul hp.1.le, Real.rpow_add hp.1, Real.rpow_one]
      ring
    · have hnotS : (ρ, θ) ∉ S := fun h ↦ hρ1 h.1.2
      have hnotmem : (Complex.polarCoord.symm (ρ, θ) : ℂ) ∉ ball (0 : ℂ) 1 := by
        intro hmem
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1] at hmem
        exact hρ1 hmem
      rw [indicator_of_notMem hnotmem, indicator_of_notMem hnotS, smul_zero]
  have hint_ind :
      ∫ p in T, p.1 • (ball (0 : ℂ) 1).indicator f (Complex.polarCoord.symm p) =
        ∫ p in S, g₁ p.1 * g₂ p.2 := by
    rw [setIntegral_congr_fun hT_meas hind_eq, setIntegral_indicator hS_meas,
      inter_eq_self_of_subset_right hS_sub]
  have hprod_int :
      ∫ p in S, g₁ p.1 * g₂ p.2 =
        (∫ ρ in Ioo (0 : ℝ) 1, g₁ ρ) * ∫ θ in Ioo (-Real.pi) Real.pi, g₂ θ := by
    simpa [S, Measure.volume_eq_prod] using
      MeasureTheory.setIntegral_prod_mul (μ := volume) (ν := volume) g₁ g₂
        (Ioo (0 : ℝ) 1) (Ioo (-Real.pi) Real.pi)
  have hg₁_int : ∫ ρ in Ioo (0 : ℝ) 1, g₁ ρ = 1 / ((n : ℝ) * α + 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hgt : -1 < (n : ℝ) * α + 1 := by
      linarith [show (0 : ℝ) < (n : ℝ) * α by positivity]
    rw [integral_rpow (Or.inl hgt), Real.one_rpow,
      Real.zero_rpow (by linarith : (n : ℝ) * α + 1 + 1 ≠ 0), sub_zero]
    ring
  have hg₂_int :
      ∫ θ in Ioo (-Real.pi) Real.pi, g₂ θ = ‖c‖ ^ α * (2 * Real.sin (α * Real.pi) / α) := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    simp only [g₂, intervalIntegral.integral_const_mul,
      integral_cos_arg_exp_mul_I hn hα.ne' c]
  rw [hf_ind, ← Complex.integral_comp_polarCoord_symm]
  have htarget : _root_.polarCoord.target = T := _root_.polarCoord_target
  rw [htarget, hint_ind, hprod_int, hg₁_int, hg₂_int]
  ring

private lemma frequently_sign_setAverage_powerAngleKernel_comp_zero {α : ℝ} (hα0 : 0 < α)
    {sgn : ℝ} (hsgn : 0 < sgn * Real.sin (α * Real.pi)) {U : Set ℂ} (hU : IsOpen U)
    {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (Hz₀ : H z₀ = 0) :
    ∃ᶠ r in 𝓝[>] 0, 0 ≤ ⨍ y in ball z₀ r, sgn * powerAngleKernel α (H y) := by
  have hH_an : AnalyticAt ℂ H z₀ := (hH.analyticOnNhd hU) z₀ hz₀
  by_cases hev : ∀ᶠ z in 𝓝 z₀, H z = 0
  · obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 (hev.and (hU.eventually_mem hz₀))
    refine Filter.Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hzero : ∀ y ∈ ball z₀ r, sgn * powerAngleKernel α (H y) = 0 := fun y hy ↦ by
      have hy_ball : y ∈ ball z₀ δ := ball_subset_ball hr.2.le hy
      rw [(hδsub hy_ball).1, powerAngleKernel_zero hα0, mul_zero]
    rw [setAverage_congr_fun measurableSet_ball (ae_of_all _ hzero),
      setAverage_const (Metric.measure_ball_pos volume z₀ hr.1).ne'
        (MeasureTheory.measure_ball_lt_top).ne]
  · obtain ⟨n, g, hg_an, hg0, hfac⟩ :=
      (AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff hH_an).2 hev
    have hn_pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h0 := hfac.self_of_nhds
        simp only [pow_zero, one_smul, Hz₀] at h0
        exact absurd h0.symm hg0
      · exact hn
    have hcont_g : ContinuousAt g z₀ := hg_an.continuousAt
    have hbdd_nhds : ∀ᶠ z in 𝓝 z₀, ‖g z‖ ≤ ‖g z₀‖ + 1 := by
      have h := hcont_g.norm.eventually (gt_mem_nhds (lt_add_one ‖g z₀‖))
      exact h.mono fun _ hz ↦ hz.le
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1
      ((hU.eventually_mem hz₀).and (hfac.and (hbdd_nhds.and hg_an.eventually_analyticAt)))
    let rSeq : ℕ → ℝ := fun k ↦ (δ / 2) / (k + 1 : ℝ)
    have hrSeq_pos : ∀ k : ℕ, 0 < rSeq k := fun k ↦ by positivity
    have hrSeq_le : ∀ k : ℕ, rSeq k ≤ δ / 2 := fun k ↦
      div_le_self (by positivity) (by linarith [show (0 : ℝ) ≤ k by positivity])
    have hrSeq_tend : Tendsto rSeq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
        (Filter.Eventually.of_forall hrSeq_pos)
    have hz_ball : ∀ k : ℕ, ∀ u ∈ ball (0 : ℂ) 1,
        z₀ + (rSeq k : ℂ) * u ∈ ball z₀ δ := fun k u hu ↦ by
      have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.1 hu
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hrSeq_pos k)]
      calc rSeq k * ‖u‖ ≤ rSeq k * 1 := mul_le_mul_of_nonneg_left hu_lt.le (hrSeq_pos k).le
        _ = rSeq k := mul_one _
        _ ≤ δ / 2 := hrSeq_le k
        _ < δ := half_lt_self hδ
    let F : ℕ → ℂ → ℝ := fun k u ↦ sgn * powerAngleKernel α (u ^ n * g (z₀ + (rSeq k : ℂ) * u))
    let F₀ : ℂ → ℝ := fun u ↦ sgn * powerAngleKernel α (g z₀ * u ^ n)
    have hF_eq : ∀ k : ℕ,
        (rSeq k) ^ (-((n : ℝ) * α)) * ⨍ y in ball z₀ (rSeq k), sgn * powerAngleKernel α (H y) =
          ⨍ u in ball (0 : ℂ) 1, F k u := fun k ↦ by
      rw [setAverage_ball_eq_zero_one z₀ (hrSeq_pos k), ← average_const_mul]
      refine setAverage_congr_fun measurableSet_ball (ae_of_all _ fun u hu ↦ ?_)
      have hfac_u := (hδsub (hz_ball k u hu)).2.1
      dsimp only [F]
      rw [hfac_u, add_sub_cancel_left, smul_eq_mul, mul_pow,
        ← Complex.ofReal_pow (rSeq k) n, mul_assoc, ← Complex.real_smul,
        powerAngleKernel_smul_nonneg α (pow_nonneg (hrSeq_pos k).le n),
        ← Real.rpow_natCast (rSeq k) n, ← Real.rpow_mul (hrSeq_pos k).le]
      have hpos : 0 < rSeq k ^ ((n : ℝ) * α) := Real.rpow_pos_of_pos (hrSeq_pos k) _
      rw [Real.rpow_neg (hrSeq_pos k).le]
      field_simp [hpos.ne']
    have hF_meas : ∀ k : ℕ,
        AEStronglyMeasurable (F k) (volume.restrict (ball (0 : ℂ) 1)) := fun k ↦ by
      have hg_cont : ContinuousOn (fun u : ℂ ↦ g (z₀ + (rSeq k : ℂ) * u)) (ball (0 : ℂ) 1) := by
        refine fun u hu ↦ ContinuousAt.continuousWithinAt ?_
        have hlin : Continuous fun v : ℂ ↦ z₀ + (rSeq k : ℂ) * v := by fun_prop
        exact ((hδsub (hz_ball k u hu)).2.2.2.continuousAt).comp
          (f := fun v : ℂ ↦ z₀ + (rSeq k : ℂ) * v) (hlin.continuousAt (x := u))
      have hcomp : ContinuousOn (F k) (ball (0 : ℂ) 1) :=
        continuous_const.continuousOn.mul ((continuous_powerAngleKernel hα0).comp_continuousOn
          ((continuous_id.pow n).continuousOn.mul hg_cont))
      exact hcomp.aestronglyMeasurable measurableSet_ball
    let B : ℝ := |sgn| * (‖g z₀‖ + 1) ^ α
    have hbound_int : Integrable (fun _ : ℂ ↦ B) (volume.restrict (ball (0 : ℂ) 1)) :=
      integrableOn_const (hs := MeasureTheory.measure_ball_lt_top.ne)
    have hbound_ae : ∀ k : ℕ, ∀ᵐ u ∂volume.restrict (ball (0 : ℂ) 1), ‖F k u‖ ≤ B :=
      fun k ↦ (ae_restrict_mem measurableSet_ball).mono fun u hu ↦ by
        have hu_le : ‖u‖ ≤ 1 := (mem_ball_zero_iff.1 hu).le
        have hg_le : ‖g (z₀ + (rSeq k : ℂ) * u)‖ ≤ ‖g z₀‖ + 1 :=
          (hδsub (hz_ball k u hu)).2.2.1
        have hnorm_le : ‖u ^ n * g (z₀ + (rSeq k : ℂ) * u)‖ ≤ ‖g z₀‖ + 1 := by
          rw [norm_mul, norm_pow]
          calc ‖u‖ ^ n * ‖g (z₀ + (rSeq k : ℂ) * u)‖
              ≤ 1 ^ n * (‖g z₀‖ + 1) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg u) hu_le n) hg_le (norm_nonneg _)
                  (by positivity)
            _ = ‖g z₀‖ + 1 := by simp
        dsimp only [F, B]
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((abs_powerAngleKernel_le α _).trans
            (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hα0.le))
          (abs_nonneg sgn)
    have htend_ae : ∀ᵐ u ∂volume.restrict (ball (0 : ℂ) 1),
        Tendsto (fun k ↦ F k u) atTop (𝓝 (F₀ u)) := by
      refine ae_of_all _ fun u ↦ ?_
      have hr0 : Tendsto (fun k ↦ z₀ + (rSeq k : ℂ) * u) atTop (𝓝 z₀) := by
        have h := (tendsto_const_nhds (x := z₀)).add
          (((Complex.continuous_ofReal.tendsto 0).comp
            (hrSeq_tend.mono_right nhdsWithin_le_nhds)).mul (tendsto_const_nhds (x := u)))
        simpa using h
      have harg_tend : Tendsto (fun k ↦ u ^ n * g (z₀ + (rSeq k : ℂ) * u)) atTop
          (𝓝 (g z₀ * u ^ n)) := by
        rw [mul_comm (g z₀) (u ^ n)]
        exact tendsto_const_nhds.mul (hcont_g.tendsto.comp hr0)
      exact tendsto_const_nhds.mul ((continuous_powerAngleKernel hα0).continuousAt.tendsto.comp
        harg_tend)
    have hint_tend := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ : ℂ ↦ B) hF_meas hbound_int hbound_ae htend_ae
    have havg_tend : Tendsto (fun k ↦ ⨍ u in ball (0 : ℂ) 1, F k u) atTop
        (𝓝 (⨍ u in ball (0 : ℂ) 1, F₀ u)) := by
      simp_rw [setAverage_eq, smul_eq_mul]
      exact tendsto_const_nhds.mul hint_tend
    have hF₀_pos : 0 < ⨍ u in ball (0 : ℂ) 1, F₀ u := by
      have heq₀ : ⨍ u in ball (0 : ℂ) 1, F₀ u =
          (volume.real (ball (0 : ℂ) 1))⁻¹ * ‖g z₀‖ ^ α * (1 / ((n : ℝ) * α + 2)) *
            (2 / α) * (sgn * Real.sin (α * Real.pi)) := by
        simp only [F₀]
        rw [average_const_mul, setAverage_ball_one_powerAngleKernel_mul_pow hα0 hn_pos (g z₀)]
        ring
      have hvol : 0 < volume.real (ball (0 : ℂ) 1) :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
          (MeasureTheory.measure_ball_lt_top).ne
      rw [heq₀]
      exact mul_pos (mul_pos (mul_pos (mul_pos (inv_pos.2 hvol)
        (Real.rpow_pos_of_pos (norm_pos_iff.2 hg0) α)) (one_div_pos.2 (by positivity)))
        (div_pos zero_lt_two hα0)) hsgn
    have hev_pos : ∀ᶠ k in atTop, 0 ≤ ⨍ y in ball z₀ (rSeq k), sgn * powerAngleKernel α (H y) := by
      filter_upwards [havg_tend.eventually (lt_mem_nhds hF₀_pos)] with k hk
      rw [← hF_eq k] at hk
      have hpos_scale : 0 < (rSeq k) ^ (-((n : ℝ) * α)) :=
        Real.rpow_pos_of_pos (hrSeq_pos k) _
      exact ((mul_pos_iff_of_pos_left hpos_scale).1 hk).le
    exact hrSeq_tend.frequently_map _ (fun _ h ↦ h) hev_pos.frequently

/-- Holomorphic pullback subharmonicity (`0 < α ≤ 1`): if `H : ℂ → ℂ` is holomorphic on an open
set `U ⊆ ℂ`, then `z ↦ powerAngleKernel α (H z)` is subharmonic on `U`. -/
theorem subharmonicOn_powerAngleKernel_comp {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {U : Set ℂ} (hU : IsOpen U) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U) :
    TauCeti.SubharmonicOn (fun z ↦ powerAngleKernel α (H z)) U := by
  rcases hα1.eq_or_lt with rfl | hα_lt
  · have hharm : HarmonicOnNhd (fun z ↦ (H z).re) U :=
      fun z hz ↦ (hH.analyticOnNhd hU z hz).harmonicAt_re
    refine hharm.subharmonicOn.congr hU fun z _ ↦ ?_
    exact powerAngleKernel_one_eq_re (H z)
  · refine ⟨(continuous_powerAngleKernel hα0).comp_continuousOn hH.continuousOn, fun z₀ hz₀ ↦ ?_⟩
    by_cases Hz₀ : H z₀ = 0
    · have hsgn : 0 < (1 : ℝ) * Real.sin (α * Real.pi) := by
        rw [one_mul]
        exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos)
          (mul_lt_of_lt_one_left Real.pi_pos hα_lt)
      have hfreq :=
        frequently_sign_setAverage_powerAngleKernel_comp_zero hα0 hsgn hU hH hz₀ Hz₀
      simpa [powerAngleKernel_zero hα0, Hz₀] using hfreq
    · by_cases hslit : H z₀ ∈ slitPlane
      · have hnhds : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ H z ∈ slitPlane :=
          (hU.eventually_mem hz₀).and
            ((hH.continuousOn.continuousAt (hU.mem_nhds hz₀)).preimage_mem_nhds
              (Complex.isOpen_slitPlane.mem_nhds hslit))
        obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 hnhds
        have hharm : HarmonicOnNhd (fun z ↦ powerAngleKernel α (H z)) (ball z₀ δ) := by
          intro z hz
          have hz_u : z ∈ U := (hδsub hz).1
          have hz_s : H z ∈ slitPlane := (hδsub hz).2
          have hana : AnalyticAt ℂ (fun w ↦ (H w) ^ (α : ℂ)) z :=
            (hH.analyticOnNhd hU z hz_u).cpow analyticAt_const hz_s
          exact (harmonicAt_congr_nhds
            (Filter.Eventually.of_forall fun w ↦ powerAngleKernel_eq_re_cpow α (H w))).2
            hana.harmonicAt_re
        exact hharm.subharmonicOn.frequently_le_setAverage z₀ (mem_ball_self hδ)
      · have hre : (H z₀).re < 0 := by
          rw [Complex.mem_slitPlane_iff] at hslit
          push Not at hslit
          refine lt_of_le_of_ne hslit.1 fun h0 ↦ Hz₀ ?_
          exact Complex.ext h0 hslit.2
        have hnhds : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ (H z).re < 0 :=
          (hU.eventually_mem hz₀).and
            ((hH.continuousOn.continuousAt (hU.mem_nhds hz₀)).preimage_mem_nhds
              ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hre))
        obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 hnhds
        have hbP : HarmonicOnNhd (fun z ↦ branchPlus α (H z)) (ball z₀ δ) := fun z hz ↦ by
          have hmem : -H z ∈ slitPlane :=
            Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using (hδsub hz).2))
          have hana : AnalyticAt ℂ
              (fun w ↦ Complex.exp ((α * Real.pi : ℝ) * I) * (-H w) ^ (α : ℂ)) z :=
            analyticAt_const.mul (((hH.analyticOnNhd hU z (hδsub hz).1).neg).cpow
              analyticAt_const hmem)
          exact hana.harmonicAt_re
        have hbM : HarmonicOnNhd (fun z ↦ branchMinus α (H z)) (ball z₀ δ) := fun z hz ↦ by
          have hmem : -H z ∈ slitPlane :=
            Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using (hδsub hz).2))
          have hana : AnalyticAt ℂ
              (fun w ↦ Complex.exp (-(α * Real.pi : ℝ) * I) * (-H w) ^ (α : ℂ)) z :=
            analyticAt_const.mul (((hH.analyticOnNhd hU z (hδsub hz).1).neg).cpow
              analyticAt_const hmem)
          exact hana.harmonicAt_re
        have hsub : TauCeti.SubharmonicOn (fun z ↦ powerAngleKernel α (H z)) (ball z₀ δ) :=
          ((hbP.subharmonicOn.sup hbM.subharmonicOn isOpen_ball).congr isOpen_ball)
            fun z hz ↦ powerAngleKernel_eq_max_of_re_neg hα0 hα1 (hδsub hz).2
        exact hsub.frequently_le_setAverage z₀ (mem_ball_self hδ)

/-- Holomorphic pullback subharmonicity (`1 ≤ α < 2`): if `H : ℂ → ℂ` is holomorphic on an open
set `U ⊆ ℂ`, then `z ↦ -powerAngleKernel α (H z)` is subharmonic on `U`. -/
theorem subharmonicOn_neg_powerAngleKernel_comp {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2)
    {U : Set ℂ} (hU : IsOpen U) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U) :
    TauCeti.SubharmonicOn (fun z ↦ -powerAngleKernel α (H z)) U := by
  have hα0 : 0 < α := by linarith
  rcases hα1.eq_or_lt with rfl | hα_gt
  · have hharm : HarmonicOnNhd (fun z ↦ -(H z).re) U :=
      fun z hz ↦ ((hH.analyticOnNhd hU z hz).harmonicAt_re).neg
    refine hharm.subharmonicOn.congr hU fun z _ ↦ ?_
    simp [powerAngleKernel_one_eq_re]
  · refine ⟨((continuous_powerAngleKernel hα0).comp_continuousOn hH.continuousOn).neg,
        fun z₀ hz₀ ↦ ?_⟩
    by_cases Hz₀ : H z₀ = 0
    · have hsgn : 0 < (-1 : ℝ) * Real.sin (α * Real.pi) := by
        have hsin_neg : Real.sin (α * Real.pi) < 0 := by
          have hpos : 0 < Real.sin (α * Real.pi - Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
          rw [Real.sin_sub_pi] at hpos
          linarith
        linarith
      have hfreq :=
        frequently_sign_setAverage_powerAngleKernel_comp_zero hα0 hsgn hU hH hz₀ Hz₀
      simpa [powerAngleKernel_zero hα0, Hz₀] using hfreq
    · by_cases hslit : H z₀ ∈ slitPlane
      · have hnhds : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ H z ∈ slitPlane :=
          (hU.eventually_mem hz₀).and
            ((hH.continuousOn.continuousAt (hU.mem_nhds hz₀)).preimage_mem_nhds
              (Complex.isOpen_slitPlane.mem_nhds hslit))
        obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 hnhds
        have hharm : HarmonicOnNhd (fun z ↦ -powerAngleKernel α (H z)) (ball z₀ δ) := by
          intro z hz
          have hz_u : z ∈ U := (hδsub hz).1
          have hz_s : H z ∈ slitPlane := (hδsub hz).2
          have hana : AnalyticAt ℂ (fun w ↦ (H w) ^ (α : ℂ)) z :=
            (hH.analyticOnNhd hU z hz_u).cpow analyticAt_const hz_s
          have hre := hana.harmonicAt_re.neg
          exact (harmonicAt_congr_nhds
            (Filter.Eventually.of_forall fun w ↦ by
              simp only [Pi.neg_apply, powerAngleKernel_eq_re_cpow])).2 hre
        exact hharm.subharmonicOn.frequently_le_setAverage z₀ (mem_ball_self hδ)
      · have hre : (H z₀).re < 0 := by
          rw [Complex.mem_slitPlane_iff] at hslit
          push Not at hslit
          refine lt_of_le_of_ne hslit.1 fun h0 ↦ Hz₀ ?_
          exact Complex.ext h0 hslit.2
        have hnhds : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ (H z).re < 0 :=
          (hU.eventually_mem hz₀).and
            ((hH.continuousOn.continuousAt (hU.mem_nhds hz₀)).preimage_mem_nhds
              ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hre))
        obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1 hnhds
        have hbP : HarmonicOnNhd (fun z ↦ -branchPlus α (H z)) (ball z₀ δ) := fun z hz ↦ by
          have hmem : -H z ∈ slitPlane :=
            Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using (hδsub hz).2))
          have hana : AnalyticAt ℂ
              (fun w ↦ Complex.exp ((α * Real.pi : ℝ) * I) * (-H w) ^ (α : ℂ)) z :=
            analyticAt_const.mul (((hH.analyticOnNhd hU z (hδsub hz).1).neg).cpow
              analyticAt_const hmem)
          exact hana.harmonicAt_re.neg
        have hbM : HarmonicOnNhd (fun z ↦ -branchMinus α (H z)) (ball z₀ δ) := fun z hz ↦ by
          have hmem : -H z ∈ slitPlane :=
            Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using (hδsub hz).2))
          have hana : AnalyticAt ℂ
              (fun w ↦ Complex.exp (-(α * Real.pi : ℝ) * I) * (-H w) ^ (α : ℂ)) z :=
            analyticAt_const.mul (((hH.analyticOnNhd hU z (hδsub hz).1).neg).cpow
              analyticAt_const hmem)
          exact hana.harmonicAt_re.neg
        have hsub : TauCeti.SubharmonicOn (fun z ↦ -powerAngleKernel α (H z)) (ball z₀ δ) :=
          ((hbP.subharmonicOn.sup hbM.subharmonicOn isOpen_ball).congr isOpen_ball)
            fun z hz ↦ neg_powerAngleKernel_eq_max_of_re_neg hα1 hα2 (hδsub hz).2
        exact hsub.frequently_le_setAverage z₀ (mem_ball_self hδ)

/-- Circle-average mean-value inequality for holomorphic pullbacks (`0 < α ≤ 1`):
`powerAngleKernel α (H c) ≤ Real.circleAverage (fun z ↦ powerAngleKernel α (H z)) c R` whenever
`H` is holomorphic on open `U` containing `closedBall c |R|`. -/
theorem powerAngleKernel_comp_le_circleAverage {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {U : Set ℂ} (hU : IsOpen U) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U)
    {c : ℂ} {R : ℝ} (hD : closedBall c |R| ⊆ U) :
    powerAngleKernel α (H c) ≤ Real.circleAverage (fun z ↦ powerAngleKernel α (H z)) c R :=
  subharmonicOn_le_circleAverage (subharmonicOn_powerAngleKernel_comp hα0 hα1 hU hH) hD

/-- Circle-average mean-value inequality for negated holomorphic pullbacks (`1 ≤ α < 2`):
`-powerAngleKernel α (H c) ≤ Real.circleAverage (fun z ↦ -powerAngleKernel α (H z)) c R`
whenever `H` is holomorphic on open `U` containing `closedBall c |R|`. -/
theorem neg_powerAngleKernel_comp_le_circleAverage {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2)
    {U : Set ℂ} (hU : IsOpen U) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U)
    {c : ℂ} {R : ℝ} (hD : closedBall c |R| ⊆ U) :
    -powerAngleKernel α (H c) ≤ Real.circleAverage (fun z ↦ -powerAngleKernel α (H z)) c R :=
  subharmonicOn_le_circleAverage (subharmonicOn_neg_powerAngleKernel_comp hα1 hα2 hU hH) hD

end HolomorphicPullback

/-! ### Plurisubharmonicity of holomorphic pullbacks and product kernel -/

section Plurisubharmonic

/-- If `H : V → ℂ` is holomorphic on an open subset `U` of a complex normed space `V` and
`0 < α ≤ 1`, then `z ↦ (powerAngleKernel α (H z) : EReal)` is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_powerAngleKernel_comp {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {U : Set V} (hU : IsOpen U)
    {H : V → ℂ} (hH : DifferentiableOn ℂ H U) :
    IsPlurisubharmonicOn (fun z ↦ (powerAngleKernel α (H z) : EReal)) U := by
  have hcont : ContinuousOn (fun z ↦ powerAngleKernel α (H z)) U :=
    (continuous_powerAngleKernel hα0).comp_continuousOn hH.continuousOn
  refine (isPlurisubharmonicOn_coe_iff hcont).2 fun z _ v hD ↦ ?_
  let L : ℂ → V := fun ζ ↦ z + ζ • v
  have hL_diff : Differentiable ℂ L :=
    (differentiable_const z).add (differentiable_id.smul_const v)
  have hW_open : IsOpen (L ⁻¹' U) := hU.preimage hL_diff.continuous
  have hHL_diff : DifferentiableOn ℂ (fun ζ ↦ H (L ζ)) (L ⁻¹' U) :=
    hH.comp hL_diff.differentiableOn (mapsTo_preimage L U)
  have hW_ball : closedBall (0 : ℂ) |(1 : ℝ)| ⊆ L ⁻¹' U := by
    intro ζ hζ
    rw [abs_one] at hζ
    exact hD ⟨ζ, hζ, rfl⟩
  have havg := powerAngleKernel_comp_le_circleAverage hα0 hα1 hW_open hHL_diff hW_ball
  simpa only [L, zero_smul, add_zero] using havg

/-- If `H : V → ℂ` is holomorphic on an open subset `U` of a complex normed space `V` and
`1 ≤ α < 2`, then `z ↦ (-powerAngleKernel α (H z) : EReal)` is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_neg_powerAngleKernel_comp {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2) {U : Set V} (hU : IsOpen U)
    {H : V → ℂ} (hH : DifferentiableOn ℂ H U) :
    IsPlurisubharmonicOn (fun z ↦ (-powerAngleKernel α (H z) : EReal)) U := by
  have hα0 : 0 < α := by linarith
  have hcont : ContinuousOn (fun z ↦ -powerAngleKernel α (H z)) U :=
    ((continuous_powerAngleKernel hα0).comp_continuousOn hH.continuousOn).neg
  refine (isPlurisubharmonicOn_coe_iff hcont).2 fun z _ v hD ↦ ?_
  let L : ℂ → V := fun ζ ↦ z + ζ • v
  have hL_diff : Differentiable ℂ L :=
    (differentiable_const z).add (differentiable_id.smul_const v)
  have hW_open : IsOpen (L ⁻¹' U) := hU.preimage hL_diff.continuous
  have hHL_diff : DifferentiableOn ℂ (fun ζ ↦ H (L ζ)) (L ⁻¹' U) :=
    hH.comp hL_diff.differentiableOn (mapsTo_preimage L U)
  have hW_ball : closedBall (0 : ℂ) |(1 : ℝ)| ⊆ L ⁻¹' U := by
    intro ζ hζ
    rw [abs_one] at hζ
    exact hD ⟨ζ, hζ, rfl⟩
  have havg := neg_powerAngleKernel_comp_le_circleAverage hα1 hα2 hW_open hHL_diff hW_ball
  simpa only [L, zero_smul, add_zero] using havg

/-- **Hollenbeck–Verbitsky product kernel (`0 < α ≤ 1`).** For `0 < α ≤ 1`, the function
`(z, w) ↦ (powerAngleKernel α (z * w) : EReal)` is plurisubharmonic on `ℂ × ℂ`. -/
theorem isPlurisubharmonicOn_powerAngleKernel_mul {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsPlurisubharmonicOn (fun p : ℂ × ℂ ↦ (powerAngleKernel α (p.1 * p.2) : EReal)) univ :=
  isPlurisubharmonicOn_powerAngleKernel_comp hα0 hα1 isOpen_univ
    ((differentiable_fst.mul differentiable_snd).differentiableOn)

/-- **Hollenbeck–Verbitsky negated product kernel (`1 ≤ α < 2`).** For `1 ≤ α < 2`, the function
`(z, w) ↦ (-powerAngleKernel α (z * w) : EReal)` is plurisubharmonic on `ℂ × ℂ`. -/
theorem isPlurisubharmonicOn_neg_powerAngleKernel_mul {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2) :
    IsPlurisubharmonicOn (fun p : ℂ × ℂ ↦ (-powerAngleKernel α (p.1 * p.2) : EReal)) univ :=
  isPlurisubharmonicOn_neg_powerAngleKernel_comp hα1 hα2 isOpen_univ
    ((differentiable_fst.mul differentiable_snd).differentiableOn)

end Plurisubharmonic

/-! ### Exponent-regime sharpness witnesses -/

section Sharpness

private lemma not_subharmonicOn_smul_powerAngleKernel_of_sin_neg {α : ℝ} (hα : 0 < α)
    {sgn : ℝ} (hsgn : sgn * Real.sin (α * Real.pi) < 0) :
    ¬ TauCeti.SubharmonicOn (fun w : ℂ ↦ sgn * powerAngleKernel α w) univ := by
  intro hsub
  have hfreq := hsub.frequently_le_setAverage (0 : ℂ) (mem_univ 0)
  rw [powerAngleKernel_zero hα, mul_zero] at hfreq
  have hpos_mem : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr_le, hr_pos⟩ := (hfreq.and_eventually hpos_mem).exists
  have havg : ⨍ y in ball (0 : ℂ) r, sgn * powerAngleKernel α y =
      (sgn * Real.sin (α * Real.pi)) *
        (r ^ α * (volume.real (ball (0 : ℂ) 1))⁻¹ * (1 / (α + 2)) * (2 / α)) := by
    rw [setAverage_ball_eq_zero_one (0 : ℂ) hr_pos]
    have hfn : (fun u : ℂ ↦ sgn * powerAngleKernel α (0 + (r : ℂ) * u)) =
        fun u : ℂ ↦ (sgn * r ^ α) * powerAngleKernel α ((1 : ℂ) * u ^ 1) := by
      funext u
      rw [zero_add, ← Complex.real_smul, powerAngleKernel_smul_nonneg α hr_pos.le, one_mul,
        pow_one]
      ring
    rw [hfn, average_const_mul, setAverage_ball_one_powerAngleKernel_mul_pow hα one_pos 1]
    simp only [Nat.cast_one, one_mul, norm_one, Real.one_rpow]
    ring
  have hvol : 0 < volume.real (ball (0 : ℂ) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      (MeasureTheory.measure_ball_lt_top).ne
  have hcoeff : 0 < r ^ α * (volume.real (ball (0 : ℂ) 1))⁻¹ * (1 / (α + 2)) * (2 / α) :=
    mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hr_pos α) (inv_pos.2 hvol))
      (one_div_pos.2 (by linarith))) (div_pos zero_lt_two hα)
  have hneg : ⨍ y in ball (0 : ℂ) r, sgn * powerAngleKernel α y < 0 := by
    rw [havg]
    exact mul_neg_of_neg_of_pos hsgn hcoeff
  exact hneg.not_ge hr_le

/-- Sharpness at `α = 3/2`: `powerAngleKernel (3/2)` fails subharmonicity around `0`. -/
theorem not_subharmonicOn_powerAngleKernel_three_halves :
    ¬ TauCeti.SubharmonicOn (powerAngleKernel (3 / 2 : ℝ)) univ := by
  have hsin : Real.sin ((3 / 2 : ℝ) * Real.pi) = -1 := by
    rw [show (3 / 2 : ℝ) * Real.pi = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hnot := not_subharmonicOn_smul_powerAngleKernel_of_sin_neg (α := (3 / 2 : ℝ)) (sgn := 1)
    (by norm_num) (by rw [hsin]; norm_num)
  simpa only [one_mul] using hnot

/-- Sharpness at `α = 5/2`: `-powerAngleKernel (5/2)` fails subharmonicity around `0`. -/
theorem not_subharmonicOn_neg_powerAngleKernel_five_halves :
    ¬ TauCeti.SubharmonicOn (-powerAngleKernel (5 / 2 : ℝ)) univ := by
  have hsin : Real.sin ((5 / 2 : ℝ) * Real.pi) = 1 := by
    rw [show (5 / 2 : ℝ) * Real.pi = Real.pi / 2 + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_pi_div_two]
  have hnot := not_subharmonicOn_smul_powerAngleKernel_of_sin_neg (α := (5 / 2 : ℝ)) (sgn := -1)
    (by norm_num) (by rw [hsin]; norm_num)
  have hfn : (-powerAngleKernel (5 / 2 : ℝ)) = fun w ↦ (-1 : ℝ) * powerAngleKernel (5 / 2) w := by
    funext w
    simp
  rwa [hfn]

/-- Sharpness at `α = 7/2`: `powerAngleKernel (7/2)` fails subharmonicity around `0`. -/
theorem not_subharmonicOn_powerAngleKernel_seven_halves :
    ¬ TauCeti.SubharmonicOn (powerAngleKernel (7 / 2 : ℝ)) univ := by
  have hsin : Real.sin ((7 / 2 : ℝ) * Real.pi) = -1 := by
    rw [show (7 / 2 : ℝ) * Real.pi = Real.pi / 2 + Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  have hnot := not_subharmonicOn_smul_powerAngleKernel_of_sin_neg (α := (7 / 2 : ℝ)) (sgn := 1)
    (by norm_num) (by rw [hsin]; norm_num)
  simpa only [one_mul] using hnot

end Sharpness

end Complex

end
