module

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Statistics.Sequential.InformationBound
public import TauCeti.MeasureTheory.Function.ConditionalLExpectation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Moments.Azuma

/-!
# Sequential Deviation Primitives: Bennett Quotient, Fan's Bound, and Conditional Hoeffding

This module supplies reusable analytic and conditional-expectation primitives for sequential
concentration and exponential supermartingale bounds:

1. **Bennett quotient**: `ProbabilityTheory.bennettQuot z = (exp z - 1 - z) / z ^ 2` (with
   removable singularity `1 / 2` at `z = 0`), its integral representation, continuity, strict
   positivity, and strict monotonicity across `ℝ`.
2. **Fan's one-sided exponential inequality**:
   `ProbabilityTheory.fanCumulant lam = -log (1 - lam) - lam`, the quadratic comparison
   `fanCumulant lam ≤ lam ^ 2 / (2 * (1 - lam))`, and Fan–Grama–Liu's pointwise inequality
   `exp (lam * xi - fanCumulant lam * xi ^ 2) ≤ 1 + lam * xi` for `lam ∈ [0, 1)` and `xi ≥ -1`.
3. **Binary Pinsker inequality**: `InformationTheory.two_mul_sq_sub_le_binaryKLDiv` proving
   `2 * (x - y) ^ 2 ≤ binaryKLDiv x y` for `x ∈ [0, 1]` and `y ∈ (0, 1)`.
4. **Conditional Hoeffding and conditional Lebesgue Jensen**: conditional Hoeffding's lemma for
   `m`-measurable interval endpoints `A ≤ D ≤ B` with `B - A ≤ R` a.e., together with conditional
   Jensen lower bounds for `condLExp` of exponential transforms.

## Main declarations

* `ProbabilityTheory.bennettQuot`, `ProbabilityTheory.bennettQuot_def`,
  `ProbabilityTheory.bennettQuot_eq_intervalIntegral`, `ProbabilityTheory.bennettQuot_pos`,
  `ProbabilityTheory.continuous_bennettQuot`, `ProbabilityTheory.strictMono_bennettQuot`,
  `ProbabilityTheory.bennettQuot_mul_le`.
* `ProbabilityTheory.fanCumulant`, `ProbabilityTheory.fanCumulant_def`,
  `ProbabilityTheory.fanCumulant_nonneg`, `ProbabilityTheory.fanCumulant_le`,
  `ProbabilityTheory.exp_mul_sub_fanCumulant_le`.
* `InformationTheory.two_mul_sq_sub_le_binaryKLDiv`.
* `ProbabilityTheory.condExp_exp_mul_sub_condExp_le_of_mem_Icc`,
  `ProbabilityTheory.condExp_exp_mul_le_exp_condExp_add_sq_of_mem_Icc`,
  `ProbabilityTheory.ofReal_exp_neg_mul_condExp_le_condLExp`.

## References

* Patrick Forré, *Type-II Error Bounds for Test Supermartingales from Lower-Tail Hypotheses*,
  arXiv:2609.27766 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Bennett quotient -/

section BennettQuot

/-- The Bennett exponential quotient `g(z) = (exp z - 1 - z) / z ^ 2` for `z ≠ 0`, extended
continuously by `g(0) = 1 / 2`. -/
noncomputable def bennettQuot (z : ℝ) : ℝ :=
  if z = 0 then 1 / 2 else bennettPhi z / z ^ 2

/-- Definitional unfolding of `ProbabilityTheory.bennettQuot`. -/
theorem bennettQuot_def (z : ℝ) :
    bennettQuot z = if z = 0 then 1 / 2 else bennettPhi z / z ^ 2 :=
  rfl

/-- At `z = 0`, `bennettQuot` equals `1 / 2`. -/
@[simp, grind =]
theorem bennettQuot_zero : bennettQuot 0 = 1 / 2 := by
  simp [bennettQuot_def]

/-- For `z ≠ 0`, `bennettQuot z = bennettPhi z / z ^ 2`. -/
theorem bennettQuot_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    bennettQuot z = bennettPhi z / z ^ 2 := by
  simp [bennettQuot_def, hz]

/-- Integral representation `bennettQuot z = ∫ s in (0 : ℝ)..1, (1 - s) * exp (s * z)` valid for
every `z : ℝ`. -/
theorem bennettQuot_eq_intervalIntegral (z : ℝ) :
    bennettQuot z = ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * z) := by
  by_cases hz : z = 0
  · subst hz
    simp only [bennettQuot_zero, mul_zero, Real.exp_zero, mul_one]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, integral_id]
    norm_num
  · rw [bennettQuot_of_ne_zero hz, bennettPhi_eq_sq_mul_intervalIntegral z,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hz)]

/-- `bennettQuot z` is strictly positive for every `z : ℝ`. -/
theorem bennettQuot_pos (z : ℝ) : 0 < bennettQuot z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [bennettQuot_of_ne_zero hz]
    exact div_pos (bennettPhi_pos hz) (sq_pos_of_ne_zero hz)

/-- `bennettQuot` is strictly increasing on `ℝ`. -/
theorem strictMono_bennettQuot : StrictMono bennettQuot := by
  intro z₁ z₂ hlt
  rw [bennettQuot_eq_intervalIntegral z₁, bennettQuot_eq_intervalIntegral z₂]
  have hc₁ : Continuous fun s : ℝ ↦ (1 - s) * Real.exp (s * z₁) := by fun_prop
  have hc₂ : Continuous fun s : ℝ ↦ (1 - s) * Real.exp (s * z₂) := by fun_prop
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one hc₁.continuousOn hc₂.continuousOn (fun s hs ↦ ?_)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le hs.1.le)) h1s
  · have hexp : Real.exp ((1 / 2 : ℝ) * z₁) < Real.exp ((1 / 2 : ℝ) * z₂) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith

/-- `bennettQuot` is continuous on `ℝ`. -/
theorem continuous_bennettQuot : Continuous bennettQuot := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C : ℝ := 2 * Real.exp |z₀|
  have hC : 0 < C := by positivity
  refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC), fun z hz ↦ ?_⟩
  rw [Real.dist_eq] at hz ⊢
  have hz1 : |z - z₀| ≤ 1 := (hz.trans_le (min_le_left _ _)).le
  have hzε : |z - z₀| < ε / C := hz.trans_le (min_le_right _ _)
  rw [bennettQuot_eq_intervalIntegral z, bennettQuot_eq_intervalIntegral z₀]
  have hi₁ : IntervalIntegrable (fun s : ℝ ↦ (1 - s) * Real.exp (s * z)) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * Real.exp (s * z)).intervalIntegrable 0 1
  have hi₀ : IntervalIntegrable (fun s : ℝ ↦ (1 - s) * Real.exp (s * z₀)) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * Real.exp (s * z₀)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hi₁ hi₀]
  have hnorm :
      ‖∫ s in (0 : ℝ)..1,
          ((1 - s) * Real.exp (s * z) - (1 - s) * Real.exp (s * z₀))‖ ≤
        ∫ s in (0 : ℝ)..1, C * |z - z₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall fun s hs ↦ ?_) intervalIntegrable_const
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have hsu : |s * (z - z₀)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hs01.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs01.2).trans hz1
    have hexp_diff : |Real.exp (s * (z - z₀)) - 1| ≤ 2 * |z - z₀| := by
      have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hsu)).1
      have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hsu)).2
      have hsq : (s * (z - z₀)) ^ 2 ≤ |s * (z - z₀)| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (s * (z - z₀)), hsu]
      have habs : |Real.exp (s * (z - z₀)) - 1| ≤ 2 * |s * (z - z₀)| :=
        abs_le.mpr ⟨by linarith [neg_abs_le (s * (z - z₀))],
          by linarith [le_abs_self (s * (z - z₀))]⟩
      refine habs.trans ?_
      rw [abs_mul, abs_of_nonneg hs01.1]
      nlinarith [abs_nonneg (z - z₀), hs01.2]
    have hsz₀ : Real.exp (s * z₀) ≤ Real.exp |z₀| := by
      refine Real.exp_le_exp.mpr ?_
      calc
        s * z₀ ≤ |s * z₀| := le_abs_self _
        _ = s * |z₀| := by rw [abs_mul, abs_of_nonneg hs01.1]
        _ ≤ 1 * |z₀| := mul_le_mul_of_nonneg_right hs01.2 (abs_nonneg _)
        _ = |z₀| := one_mul _
    rw [Real.norm_eq_abs, show (1 - s) * Real.exp (s * z) - (1 - s) * Real.exp (s * z₀) =
        (1 - s) * (Real.exp (s * z₀) * (Real.exp (s * (z - z₀)) - 1)) by
      have hexp : Real.exp (s * z) = Real.exp (s * z₀) * Real.exp (s * (z - z₀)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring]
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs01.2),
      abs_of_pos (Real.exp_pos _)]
    calc
      (1 - s) * (Real.exp (s * z₀) * |Real.exp (s * (z - z₀)) - 1|)
        ≤ 1 * (Real.exp |z₀| * (2 * |z - z₀|)) := by
          gcongr
          linarith [hs01.1]
      _ = C * |z - z₀| := by dsimp [C]; ring
  rw [Real.norm_eq_abs] at hnorm
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hnorm
  calc
    |∫ s in (0 : ℝ)..1, ((1 - s) * Real.exp (s * z) - (1 - s) * Real.exp (s * z₀))|
      ≤ C * |z - z₀| := hnorm
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hzε hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Scaling monotonicity of `bennettQuot`: for `0 ≤ s` and `y ≤ b`,
`bennettQuot (s * y) ≤ bennettQuot (s * b)`. -/
theorem bennettQuot_mul_le {s y b : ℝ} (hs : 0 ≤ s) (hyb : y ≤ b) :
    bennettQuot (s * y) ≤ bennettQuot (s * b) :=
  strictMono_bennettQuot.monotone (mul_le_mul_of_nonneg_left hyb hs)

end BennettQuot

/-! ### Fan's pointwise exponential inequality -/

section FanInequality

/-- Fan's empirical-Bernstein cumulant function `ψ_E(λ) = -log (1 - λ) - λ` on `[0, 1)`. -/
noncomputable def fanCumulant (lam : ℝ) : ℝ :=
  -Real.log (1 - lam) - lam

/-- Definitional unfolding of `ProbabilityTheory.fanCumulant`. -/
theorem fanCumulant_def (lam : ℝ) : fanCumulant lam = -Real.log (1 - lam) - lam := rfl

/-- At `λ = 0`, `fanCumulant` vanishes. -/
@[simp, grind =]
theorem fanCumulant_zero : fanCumulant 0 = 0 := by simp [fanCumulant_def]

/-- Nonnegativity of `fanCumulant lam` for `lam < 1`. -/
theorem fanCumulant_nonneg {lam : ℝ} (hlam : lam < 1) : 0 ≤ fanCumulant lam :=
  Real.neg_log_one_sub_sub_nonneg hlam

/-- Quadratic lower bound `lam ^ 2 / 2 ≤ fanCumulant lam` for `0 ≤ lam < 1`. -/
theorem sq_div_two_le_fanCumulant {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    lam ^ 2 / 2 ≤ fanCumulant lam := by
  let f : ℝ → ℝ := fun x ↦ fanCumulant x - x ^ 2 / 2
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) lam, HasDerivAt f (x ^ 2 / (1 - x)) x := by
    intro x hx
    have hx1 : 0 < 1 - x := by linarith [hx.2, hlam1]
    have hlog : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) (1 / (1 - x)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      convert (h1.log hx1.ne').neg using 1; ring
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    have htot : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t) - t - t ^ 2 / 2)
        (1 / (1 - x) - 1 - x) x := (hlog.sub (hasDerivAt_id x)).sub hsq
    have hf_eq : f = fun t : ℝ ↦ -Real.log (1 - t) - t - t ^ 2 / 2 := rfl
    rw [hf_eq]
    convert htot using 1
    field_simp [hx1.ne']; ring
  have hf_mono : MonotoneOn f (Set.Icc 0 lam) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 lam)
      (fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hxIcc := interior_subset hx
    rw [(hf_deriv x hxIcc).deriv]
    exact div_nonneg (sq_nonneg x) (by linarith [hxIcc.2, hlam1])
  have hle := hf_mono ⟨le_rfl, hlam0⟩ ⟨hlam0, le_rfl⟩ hlam0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle
  dsimp [f] at hle
  linarith

/-- Rational Bernstein upper bound `fanCumulant lam ≤ lam ^ 2 / (2 * (1 - lam))` for
`0 ≤ lam < 1`. -/
theorem fanCumulant_le {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    fanCumulant lam ≤ lam ^ 2 / (2 * (1 - lam)) :=
  Real.neg_log_one_sub_sub_le hlam0 hlam1

/-- **Fan's one-sided exponential inequality (Fan–Grama–Liu 2015, Lem. 4.1)**: for every
`lam ∈ [0, 1)` and `xi ≥ -1`, `exp (lam * xi - fanCumulant lam * xi ^ 2) ≤ 1 + lam * xi`. -/
theorem exp_mul_sub_fanCumulant_le {lam xi : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hxi : -1 ≤ xi) :
    Real.exp (lam * xi - fanCumulant lam * xi ^ 2) ≤ 1 + lam * xi := by
  have hpos : 0 < 1 + lam * xi := by nlinarith
  rw [← Real.log_le_log_iff (Real.exp_pos _) hpos, Real.log_exp]
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + lam * x) - lam * x + fanCumulant lam * x ^ 2
  let h : ℝ → ℝ := fun x ↦ 2 * fanCumulant lam - lam ^ 2 / (1 + lam * x)
  have hg_deriv : ∀ x : ℝ, -1 ≤ x → HasDerivAt g (x * h x) x := fun x hx ↦ by
    have hx_pos : 0 < 1 + lam * x := by nlinarith
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + lam * t)) (lam / (1 + lam * x)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + lam * t) lam x := by
        simpa using ((hasDerivAt_id x).const_mul lam).const_add 1
      simpa [div_eq_mul_inv, mul_comm] using h1.log hx_pos.ne'
    have hlin : HasDerivAt (fun t : ℝ ↦ lam * t) lam x := by
      simpa using (hasDerivAt_id x).const_mul lam
    have hsq : HasDerivAt (fun t : ℝ ↦ fanCumulant lam * t ^ 2) (2 * fanCumulant lam * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (fanCumulant lam) using 1
      ring
    have htot : HasDerivAt g (lam / (1 + lam * x) - lam + 2 * fanCumulant lam * x) x :=
      (hlog.sub hlin).add hsq
    have hval : x * h x = lam / (1 + lam * x) - lam + 2 * fanCumulant lam * x := by
      dsimp [h]
      have hx_pos' : 1 + x * lam ≠ 0 := by linarith
      field_simp [hx_pos.ne', hx_pos']
      ring
    rwa [← hval] at htot
  have hg0 : g 0 = 0 := by simp [g]
  have hgm1 : g (-1) = 0 := by
    dsimp [g, fanCumulant]
    rw [show 1 + lam * (-1) = 1 - lam by ring]
    ring
  have hh_mono : MonotoneOn h (Set.Ici (-1)) := by
    intro x (hx : -1 ≤ x) y (hy : -1 ≤ y) hxy
    have hx_pos : 0 < 1 + lam * x := by nlinarith
    have hy_pos : 0 < 1 + lam * y := by nlinarith
    dsimp [h]
    gcongr
  have h_goal : 0 ≤ g xi := by
    rcases le_total 0 xi with h0 | h0
    · have hg_mono : MonotoneOn g (Set.Icc 0 xi) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 xi)
          (fun x hx ↦ (hg_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hg_deriv x
            (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        have hxI := interior_subset hx
        rw [(hg_deriv x (by linarith [hxI.1])).deriv]
        have hh0 : 0 ≤ h 0 := by
          dsimp [h]; rw [mul_zero, add_zero, div_one]
          linarith [sq_div_two_le_fanCumulant hlam0 hlam1]
        have h0m1 : (-1 : ℝ) ≤ 0 := by norm_num
        have hxm1 : (-1 : ℝ) ≤ x := by linarith [hxI.1]
        exact mul_nonneg hxI.1 (hh0.trans (hh_mono h0m1 hxm1 hxI.1))
      simpa [hg0] using hg_mono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
    · rcases le_total (h xi) 0 with hneg | hpos_h
      · have hg_mono : MonotoneOn g (Set.Icc (-1) xi) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) xi)
            (fun x hx ↦ (hg_deriv x hx.1).continuousAt.continuousWithinAt)
            (fun x hx ↦ (hg_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
            ?_
          intro x hx
          have hxI := interior_subset hx
          rw [(hg_deriv x hxI.1).deriv]
          have hle_xi : h x ≤ 0 := (hh_mono hxI.1 hxi hxI.2).trans hneg
          exact mul_nonneg_of_nonpos_of_nonpos (hxI.2.trans h0) hle_xi
        simpa [hgm1] using hg_mono ⟨le_rfl, hxi⟩ ⟨hxi, le_rfl⟩ hxi
      · have hg_anti : AntitoneOn g (Set.Icc xi 0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc xi 0)
            (fun x hx ↦ (hg_deriv x (hxi.trans hx.1)).continuousAt.continuousWithinAt)
            (fun x hx ↦ (hg_deriv x
              (hxi.trans (interior_subset hx).1)).differentiableAt.differentiableWithinAt) ?_
          intro x hx
          have hxI := interior_subset hx
          rw [(hg_deriv x (hxi.trans hxI.1)).deriv]
          have hge_xi : 0 ≤ h x := hpos_h.trans (hh_mono hxi (hxi.trans hxI.1) hxI.1)
          exact mul_nonpos_of_nonpos_of_nonneg hxI.2 hge_xi
        simpa [hg0] using hg_anti ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  dsimp [g] at h_goal
  linarith

end FanInequality

end ProbabilityTheory

/-! ### Binary Pinsker inequality -/

namespace InformationTheory

/-- **Binary Pinsker inequality**: for all `x ∈ [0, 1]` and `y ∈ (0, 1)`,
`2 * (x - y) ^ 2 ≤ binaryKLDiv x y`. -/
theorem two_mul_sq_sub_le_binaryKLDiv {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    2 * (x - y) ^ 2 ≤ binaryKLDiv x y := by
  let f : ℝ → ℝ := fun t ↦ binaryKLDiv x t - 2 * (x - t) ^ 2
  have hf_eqOn : EqOn (fun t ↦ binaryKLDiv x t)
      (fun t ↦ -Real.binEntropy x - x * Real.log t - (1 - x) * Real.log (1 - t)) (Set.Ioo 0 1) := by
    intro t ht
    dsimp only
    by_cases hx0 : x = 0
    · subst hx0
      simp [binaryKLDiv_zero_left]
    · by_cases hx1 : x = 1
      · subst hx1
        simp [binaryKLDiv_one_left]
      · rw [binaryKLDiv_def, Real.log_div hx0 ht.1.ne',
          Real.log_div (sub_ne_zero.mpr (Ne.symm hx1)) (sub_pos.mpr ht.2).ne',
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
        ring
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f ((t - x) * (1 - 2 * t) ^ 2 / (t * (1 - t))) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    let g : ℝ → ℝ := fun u ↦ -Real.binEntropy x - x * Real.log u - (1 - x) * Real.log (1 - u)
    have hg_deriv : HasDerivAt g (-x / t + (1 - x) / (1 - t)) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ x * Real.log u) (x * t⁻¹) t := by
        simpa using ((hasDerivAt_id t).log ht0.ne').const_mul x
      have h2 : HasDerivAt (fun u : ℝ ↦ (1 - x) * Real.log (1 - u))
          ((1 - x) * (-1 / (1 - t))) t := by
        have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub 1
        simpa [div_eq_mul_inv] using (hsub.log ht1.ne').const_mul (1 - x)
      have htot : HasDerivAt g (0 - x * t⁻¹ - (1 - x) * (-1 / (1 - t))) t :=
        ((hasDerivAt_const t (-Real.binEntropy x)).sub h1).sub h2
      convert htot using 1
      field_simp [ht0.ne', ht1.ne']; ring
    have hb_deriv : HasDerivAt (binaryKLDiv x) (-x / t + (1 - x) / (1 - t)) t :=
      hg_deriv.congr_of_eventuallyEq (hf_eqOn.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht))
    have hsq_deriv : HasDerivAt (fun u : ℝ ↦ 2 * (x - u) ^ 2) (-4 * (x - t)) t := by
      have hsub : HasDerivAt (fun u : ℝ ↦ x - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub x
      convert (hsub.pow 2).const_mul 2 using 1
      ring
    convert hb_deriv.sub hsq_deriv using 1
    field_simp [ht0.ne', ht1.ne']
    ring
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · have hf_cont : ContinuousOn f (Set.Ico (0 : ℝ) 1) := by
      have hb_cont : ContinuousOn (binaryKLDiv 0) (Set.Ico (0 : ℝ) 1) := by
        have heq : EqOn (binaryKLDiv 0) (fun t ↦ -Real.log (1 - t)) (Set.Ico 0 1) :=
          fun t _ ↦ binaryKLDiv_zero_left t
        refine ContinuousOn.congr ?_ heq
        exact (ContinuousOn.log (by fun_prop) fun t (ht : t ∈ Set.Ico (0 : ℝ) 1) ↦
          (sub_pos.mpr ht.2).ne').neg
      exact hb_cont.sub (by fun_prop)
    have hf_mono : MonotoneOn f (Set.Icc 0 y) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        (hf_cont.mono (Set.Icc_subset_Ico_right hy.2))
        (by rw [interior_Icc]; exact fun t ht ↦
          (hf_deriv t ⟨ht.1, ht.2.trans hy.2⟩).differentiableAt.differentiableWithinAt) ?_
      rw [interior_Icc]
      intro t ht
      have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hy.2⟩
      rw [(hf_deriv t htIoo).deriv]
      have h1t : 0 < 1 - t := sub_pos.mpr htIoo.2
      have htx : 0 ≤ t - 0 := ht.1.le.trans_eq (sub_zero t).symm
      exact div_nonneg (mul_nonneg htx (sq_nonneg _)) (mul_nonneg htIoo.1.le h1t.le)
    have hle := hf_mono ⟨le_rfl, hy.1.le⟩ ⟨hy.1.le, le_rfl⟩ hy.1.le
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0] at hle
    dsimp [f] at hle
    linarith
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · have hf_cont : ContinuousOn f (Set.Ioc (0 : ℝ) 1) := by
        have hb_cont : ContinuousOn (binaryKLDiv 1) (Set.Ioc (0 : ℝ) 1) := by
          have heq : EqOn (binaryKLDiv 1) (fun t ↦ -Real.log t) (Set.Ioc 0 1) :=
            fun t _ ↦ binaryKLDiv_one_left t
          refine ContinuousOn.congr ?_ heq
          exact (ContinuousOn.log continuousOn_id fun t (ht : t ∈ Set.Ioc (0 : ℝ) 1) ↦
            ht.1.ne').neg
        exact hb_cont.sub (by fun_prop)
      have hf_anti : AntitoneOn f (Set.Icc y 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc y 1)
          (hf_cont.mono (Set.Icc_subset_Ioc_left hy.1))
          (by rw [interior_Icc]; exact fun t ht ↦
            (hf_deriv t ⟨hy.1.trans ht.1, ht.2⟩).differentiableAt.differentiableWithinAt) ?_
        rw [interior_Icc]
        intro t ht
        have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1.trans ht.1, ht.2⟩
        rw [(hf_deriv t htIoo).deriv]
        have h1t : 0 < 1 - t := sub_pos.mpr htIoo.2
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2.le) (sq_nonneg _))
          (mul_nonneg htIoo.1.le h1t.le)
      have hle := hf_anti ⟨le_rfl, hy.2.le⟩ ⟨hy.2.le, le_rfl⟩ hy.2.le
      have hf1 : f 1 = 0 := by simp [f]
      rw [hf1] at hle
      dsimp [f] at hle
      linarith
    · have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
      have hf_cont : ContinuousOn f (Set.Ioo 0 1) :=
        (continuousOn_binaryKLDiv_right x).sub (by fun_prop)
      have hfx : f x = 0 := by simp [f]
      rcases le_total y x with hyx | hxy
      · have hf_anti : AntitoneOn f (Set.Icc y x) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc y x)
            (hf_cont.mono fun t ht ↦ ⟨lt_of_lt_of_le hy.1 ht.1, lt_of_le_of_lt ht.2 hxIoo.2⟩)
            (by rw [interior_Icc]; exact fun t ht ↦ (hf_deriv t
              ⟨hy.1.trans ht.1, ht.2.trans hxIoo.2⟩).differentiableAt.differentiableWithinAt) ?_
          rw [interior_Icc]
          intro t ht
          have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1.trans ht.1, ht.2.trans hxIoo.2⟩
          rw [(hf_deriv t htIoo).deriv]
          have h1t : 0 < 1 - t := sub_pos.mpr htIoo.2
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2.le) (sq_nonneg _))
            (mul_nonneg htIoo.1.le h1t.le)
        have hle := hf_anti ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩ hyx
        rw [hfx] at hle
        dsimp [f] at hle
        linarith
      · have hf_mono : MonotoneOn f (Set.Icc x y) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc x y)
            (hf_cont.mono fun t ht ↦ ⟨lt_of_lt_of_le hxIoo.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩)
            (by rw [interior_Icc]; exact fun t ht ↦ (hf_deriv t
              ⟨hxIoo.1.trans ht.1, ht.2.trans hy.2⟩).differentiableAt.differentiableWithinAt) ?_
          rw [interior_Icc]
          intro t ht
          have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hxIoo.1.trans ht.1, ht.2.trans hy.2⟩
          rw [(hf_deriv t htIoo).deriv]
          have h1t : 0 < 1 - t := sub_pos.mpr htIoo.2
          exact div_nonneg
            (mul_nonneg (sub_nonneg.mpr ht.1.le) (sq_nonneg _))
            (mul_nonneg htIoo.1.le h1t.le)
        have hle := hf_mono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
        rw [hfx] at hle
        dsimp [f] at hle
        linarith

end InformationTheory

/-! ### Conditional Hoeffding with measurable bounds and conditional Lebesgue Jensen -/

namespace ProbabilityTheory

section ConditionalHoeffdingMeasurable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma chord_eval_le_exp_add_sq_pt {a b y r : ℝ} (hab : a < b) (hy : y ∈ Set.Icc a b) :
    (b * Real.exp (r * a) - a * Real.exp (r * b)) / (b - a) +
        (Real.exp (r * b) - Real.exp (r * a)) / (b - a) * y ≤
      Real.exp (r * y + r ^ 2 * (b - a) ^ 2 / 8) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hchord := TauCeti.Probability.chord_le_exp (sub_nonpos.mpr hy.1) (sub_nonneg.mpr hy.2)
    (sub_lt_sub_right hab y) r
  rw [show (b - y) - (a - y) = b - a by ring] at hchord
  rw [show ((‖b - a‖₊ / 2) ^ 2 : ℝ) * r ^ 2 / 2 = r ^ 2 * (b - a) ^ 2 / 8 by
    rw [coe_nnNorm, Real.norm_eq_abs, abs_of_pos hba]; ring] at hchord
  have h1 : Real.exp (r * y) * Real.exp (r * (a - y)) = Real.exp (r * a) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (r * y) * Real.exp (r * (b - y)) = Real.exp (r * b) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfac : (b * Real.exp (r * a) - a * Real.exp (r * b)) / (b - a) +
      (Real.exp (r * b) - Real.exp (r * a)) / (b - a) * y =
      Real.exp (r * y) *
        (((b - y) * Real.exp (r * (a - y)) - (a - y) * Real.exp (r * (b - y))) / (b - a)) := by
    rw [← h1, ← h2]; field_simp [hba.ne']; ring
  rw [hfac, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hchord (Real.exp_pos _).le

/-- **Centered conditional Hoeffding's lemma with `m`-measurable interval bounds**: for
`m ≤ mΩ`, an integrable `D`, `m`-measurable `A, B` with `A ω ≤ D ω ≤ B ω` a.e. and uniform
width bound `B ω - A ω ≤ R` a.e., and any `r : ℝ`,
`P[fun ω ↦ Real.exp (r * (D ω - P[D | m] ω)) | m] ≤ᵐ[P]
  fun ω ↦ Real.exp (r ^ 2 * (B ω - A ω) ^ 2 / 8)`. -/
theorem condExp_exp_mul_sub_condExp_le_of_mem_Icc [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {D A B : Ω → ℝ} {R : ℝ} (hA : Measurable[m] A) (hB : Measurable[m] B)
    (hD_int : Integrable D P) (hAB : ∀ᵐ ω ∂P, D ω ∈ Set.Icc (A ω) (B ω))
    (hwidth : ∀ᵐ ω ∂P, B ω - A ω ≤ R) (r : ℝ) :
    P[fun ω ↦ Real.exp (r * (D ω - P[D | m] ω)) | m] ≤ᵐ[P]
      fun ω ↦ Real.exp (r ^ 2 * (B ω - A ω) ^ 2 / 8) := by
  have hDA_int : Integrable (fun ω ↦ D ω - A ω) P := by
    refine Integrable.of_bound
      (hD_int.aestronglyMeasurable.sub (hA.mono hm le_rfl).stronglyMeasurable.aestronglyMeasurable)
      R ?_
    filter_upwards [hAB, hwidth] with ω hω hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hω.1)]
    exact (sub_le_sub_right hω.2 (A ω)).trans hw
  have hA_int : Integrable A P :=
    (hD_int.sub hDA_int).congr (Eventually.of_forall fun ω ↦ by simp)
  have hBA_int : Integrable (fun ω ↦ B ω - A ω) P := by
    refine Integrable.of_bound
      ((hB.mono hm le_rfl).sub (hA.mono hm le_rfl)).stronglyMeasurable.aestronglyMeasurable R ?_
    filter_upwards [hAB, hwidth] with ω hω hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hω.1.trans hω.2))]
    exact hw
  have hB_int : Integrable B P :=
    (hA_int.add hBA_int).congr (Eventually.of_forall fun ω ↦ by simp)
  have hlo : A ≤ᵐ[P] P[D | m] := by
    have hmA : P[A | m] = A :=
      condExp_of_stronglyMeasurable hm hA.stronglyMeasurable hA_int
    simpa only [hmA] using condExp_mono (m := m) hA_int hD_int (hAB.mono fun _ hω ↦ hω.1)
  have hhi : P[D | m] ≤ᵐ[P] B := by
    have hmB : P[B | m] = B :=
      condExp_of_stronglyMeasurable hm hB.stronglyMeasurable hB_int
    simpa only [hmB] using condExp_mono (m := m) hD_int hB_int (hAB.mono fun _ hω ↦ hω.2)
  let Y : Ω → ℝ := fun ω ↦ D ω - P[D | m] ω
  let A' : Ω → ℝ := fun ω ↦ A ω - P[D | m] ω
  let B' : Ω → ℝ := fun ω ↦ B ω - P[D | m] ω
  have hA'_m : StronglyMeasurable[m] A' := hA.stronglyMeasurable.sub stronglyMeasurable_condExp
  have hB'_m : StronglyMeasurable[m] B' := hB.stronglyMeasurable.sub stronglyMeasurable_condExp
  have hY_int : Integrable Y P := hD_int.sub integrable_condExp
  have hY_bdd : ∀ᵐ ω ∂P, |Y ω| ≤ R := by
    filter_upwards [hAB, hlo, hhi, hwidth] with ω hω hloω hhiω hw
    dsimp only [Y]
    rw [abs_le]
    exact ⟨by linarith [hω.1, hhiω], by linarith [hω.2, hloω]⟩
  have hY_mean : P[Y | m] =ᵐ[P] 0 := by
    have hsub := condExp_sub hD_int (integrable_condExp (μ := P) (m := m) (f := D)) m
    have hself : P[P[D | m] | m] = P[D | m] :=
      condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp
    filter_upwards [hsub] with ω hω
    change P[D - P[D | m] | m] ω = 0
    rw [hω, Pi.sub_apply, hself, sub_self]
  have hexpY_int : Integrable (fun ω ↦ Real.exp (r * Y ω)) P :=
    Integrable.of_bound
      (Real.continuous_exp.comp_aestronglyMeasurable (hY_int.aestronglyMeasurable.const_mul r))
      (Real.exp (|r| * R)) (hY_bdd.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        exact (le_abs_self _).trans ((abs_mul r (Y ω)).symm ▸
          mul_le_mul_of_nonneg_left hω (abs_nonneg r)))
  let c₀ : Ω → ℝ := fun ω ↦
    if B' ω = A' ω then 1
    else (B' ω * Real.exp (r * A' ω) - A' ω * Real.exp (r * B' ω)) / (B' ω - A' ω)
  let c₁ : Ω → ℝ := fun ω ↦
    if B' ω = A' ω then 0
    else (Real.exp (r * B' ω) - Real.exp (r * A' ω)) / (B' ω - A' ω)
  have heq_m : MeasurableSet[m] {ω | B' ω = A' ω} := by
    let : MeasurableSpace Ω := m
    exact measurableSet_eq_fun hB'_m.measurable hA'_m.measurable
  have hc₀_m : StronglyMeasurable[m] c₀ := by
    refine StronglyMeasurable.ite heq_m stronglyMeasurable_const ?_
    exact ((hB'_m.mul (Real.continuous_exp.comp_stronglyMeasurable (hA'_m.const_mul r))).sub
      (hA'_m.mul (Real.continuous_exp.comp_stronglyMeasurable (hB'_m.const_mul r)))).div
      (hB'_m.sub hA'_m)
  have hc₁_m : StronglyMeasurable[m] c₁ := by
    refine StronglyMeasurable.ite heq_m stronglyMeasurable_const ?_
    exact ((Real.continuous_exp.comp_stronglyMeasurable (hB'_m.const_mul r)).sub
      (Real.continuous_exp.comp_stronglyMeasurable (hA'_m.const_mul r))).div (hB'_m.sub hA'_m)
  have hc₀_bdd : ∀ᵐ ω ∂P, ‖c₀ ω‖ ≤ Real.exp (|r| * R) + 1 := by
    filter_upwards [hlo, hhi, hwidth] with ω hloω hhiω hw
    rw [Real.norm_eq_abs]
    dsimp [c₀]
    split_ifs with heq
    · simpa using (by positivity : 0 ≤ Real.exp (|r| * R))
    · have hA'_np : A' ω ≤ 0 := sub_nonpos.mpr hloω
      have hB'_nn : 0 ≤ B' ω := sub_nonneg.mpr hhiω
      have hAB_lt : A' ω < B' ω := lt_of_le_of_ne (hA'_np.trans hB'_nn) (Ne.symm heq)
      have hden : 0 < B' ω - A' ω := sub_pos.mpr hAB_lt
      have hA'_abs : |r * A' ω| ≤ |r| * R := by
        rw [abs_mul, abs_of_nonpos hA'_np]
        exact mul_le_mul_of_nonneg_left (by dsimp [A', B'] at *; linarith) (abs_nonneg r)
      have hB'_abs : |r * B' ω| ≤ |r| * R := by
        rw [abs_mul, abs_of_nonneg hB'_nn]
        exact mul_le_mul_of_nonneg_left (by dsimp [A', B'] at *; linarith) (abs_nonneg r)
      have hexpA : Real.exp (r * A' ω) ≤ Real.exp (|r| * R) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans hA'_abs)
      have hexpB : Real.exp (r * B' ω) ≤ Real.exp (|r| * R) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans hB'_abs)
      have hnonneg : 0 ≤ (B' ω * Real.exp (r * A' ω) - A' ω * Real.exp (r * B' ω)) /
          (B' ω - A' ω) := by
        refine div_nonneg (sub_nonneg.mpr ?_) hden.le
        have h1 : 0 ≤ B' ω * Real.exp (r * A' ω) := mul_nonneg hB'_nn (Real.exp_pos _).le
        have h2 : A' ω * Real.exp (r * B' ω) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hA'_np (Real.exp_pos _).le
        linarith
      rw [abs_of_nonneg hnonneg, div_le_iff₀ hden]
      have hnum : B' ω * Real.exp (r * A' ω) - A' ω * Real.exp (r * B' ω) ≤
          (B' ω - A' ω) * Real.exp (|r| * R) := by
        have h1 : B' ω * Real.exp (r * A' ω) ≤ B' ω * Real.exp (|r| * R) :=
          mul_le_mul_of_nonneg_left hexpA hB'_nn
        have h2 : (-A' ω) * Real.exp (r * B' ω) ≤ (-A' ω) * Real.exp (|r| * R) :=
          mul_le_mul_of_nonneg_left hexpB (neg_nonneg.mpr hA'_np)
        linarith
      linarith [mul_le_mul_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num) hden.le]
  have hc₁_bdd : ∀ᵐ ω ∂P, ‖c₁ ω‖ ≤ |r| * Real.exp (|r| * R) := by
    filter_upwards [hlo, hhi, hwidth] with ω hloω hhiω hw
    rw [Real.norm_eq_abs]
    dsimp [c₁]
    split_ifs with heq
    · rw [abs_zero]; positivity
    · have hA'_np : A' ω ≤ 0 := sub_nonpos.mpr hloω
      have hB'_nn : 0 ≤ B' ω := sub_nonneg.mpr hhiω
      have hAB_lt : A' ω < B' ω := lt_of_le_of_ne (hA'_np.trans hB'_nn) (Ne.symm heq)
      have hAB_le : B' ω - A' ω ≤ R := by dsimp [B', A']; linarith
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ Real.exp (r * t))
        (fun t ↦ r * Real.exp (r * t)) hAB_lt
        (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (r * t)).continuousOn
        (fun t _ ↦ by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp)
      rw [← hmv, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      have hc_abs : |c| ≤ R := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
      calc
        r * c ≤ |r * c| := le_abs_self _
        _ = |r| * |c| := abs_mul r c
        _ ≤ |r| * R := mul_le_mul_of_nonneg_left hc_abs (abs_nonneg r)
  have hc₀_int : Integrable c₀ P :=
    Integrable.of_bound (hc₀_m.mono hm).aestronglyMeasurable _ hc₀_bdd
  have hc₁Y_int : Integrable (fun ω ↦ c₁ ω * Y ω) P := by
    refine (hY_int.norm.const_mul (|r| * Real.exp (|r| * R))).mono'
      (((hc₁_m.mono hm).aestronglyMeasurable).mul hY_int.aestronglyMeasurable) ?_
    filter_upwards [hc₁_bdd] with ω hω
    rw [Real.norm_eq_abs, abs_mul]
    rw [Real.norm_eq_abs] at hω
    exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)
  have hpt_chord : ∀ᵐ ω ∂P, Real.exp (r * Y ω) ≤ c₀ ω + c₁ ω * Y ω := by
    filter_upwards [hAB, hlo, hhi] with ω hω hloω hhiω
    dsimp [c₀, c₁]
    split_ifs with heq
    · have hBA_eq : B ω = A ω := by dsimp [B', A'] at heq; linarith
      have hDY : Y ω = 0 := by
        have hDA : D ω = A ω := le_antisymm (hBA_eq ▸ hω.2) hω.1
        have hPA : P[D | m] ω = A ω := le_antisymm (hBA_eq ▸ hhiω) hloω
        dsimp [Y]; linarith
      simp [hDY]
    · have hAB_lt : A' ω < B' ω :=
        lt_of_le_of_ne ((sub_nonpos.mpr hloω).trans (sub_nonneg.mpr hhiω)) (Ne.symm heq)
      exact Real.exp_mul_le_add_mul hAB_lt ⟨sub_le_sub_right hω.1 _, sub_le_sub_right hω.2 _⟩ r
  have hce_mono := condExp_mono (m := m) hexpY_int (hc₀_int.add hc₁Y_int) hpt_chord
  have hce_add := condExp_add hc₀_int hc₁Y_int m
  have hce_c₀ : P[c₀ | m] = c₀ := condExp_of_stronglyMeasurable hm hc₀_m hc₀_int
  have hce_c₁ : P[fun ω ↦ c₁ ω * Y ω | m] =ᵐ[P] fun ω ↦ c₁ ω * P[Y | m] ω :=
    condExp_mul_of_stronglyMeasurable_left hc₁_m hc₁Y_int hY_int
  filter_upwards [hce_mono, hce_add, hce_c₁, hY_mean, hlo, hhi] with
      ω h1 h2 h3 h4 hloω hhiω
  have hsum : P[fun ω' ↦ Real.exp (r * Y ω') | m] ω ≤ c₀ ω := by
    have h2' : P[c₀ + fun ω' ↦ c₁ ω' * Y ω' | m] ω =
        P[c₀ | m] ω + P[fun ω' ↦ c₁ ω' * Y ω' | m] ω := h2
    have h4' : P[Y | m] ω = 0 := h4
    calc
      P[fun ω' ↦ Real.exp (r * Y ω') | m] ω ≤ P[c₀ + fun ω' ↦ c₁ ω' * Y ω' | m] ω := h1
      _ = c₀ ω + c₁ ω * P[Y | m] ω := by rw [h2', hce_c₀, h3]
      _ = c₀ ω := by rw [h4', mul_zero, add_zero]
  refine hsum.trans ?_
  dsimp [c₀]
  split_ifs with heq
  · have hBA : B ω - A ω = 0 := by dsimp [B', A'] at heq; linarith
    simp [hBA]
  · have hA'_np : A' ω ≤ 0 := sub_nonpos.mpr hloω
    have hB'_nn : 0 ≤ B' ω := sub_nonneg.mpr hhiω
    have hAB_lt : A' ω < B' ω := lt_of_le_of_ne (hA'_np.trans hB'_nn) (Ne.symm heq)
    have h0mem : (0 : ℝ) ∈ Set.Icc (A' ω) (B' ω) := ⟨hA'_np, hB'_nn⟩
    have hch := chord_eval_le_exp_add_sq_pt (r := r) hAB_lt h0mem
    simp only [mul_zero, zero_add, add_zero] at hch
    simpa only [show B' ω - A' ω = B ω - A ω by dsimp [B', A']; ring] using hch

/-- **Uncentered conditional Hoeffding's lemma with `m`-measurable interval bounds**: under the
hypotheses of `condExp_exp_mul_sub_condExp_le_of_mem_Icc` together with
`Integrable (fun ω ↦ Real.exp (r * D ω)) P`,
`P[fun ω ↦ Real.exp (r * D ω) | m] ≤ᵐ[P]
  fun ω ↦ Real.exp (r * P[D | m] ω + r ^ 2 * (B ω - A ω) ^ 2 / 8)`. -/
theorem condExp_exp_mul_le_exp_condExp_add_sq_of_mem_Icc [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {D A B : Ω → ℝ} {R : ℝ} (hA : Measurable[m] A) (hB : Measurable[m] B)
    (hD_int : Integrable D P) (hAB : ∀ᵐ ω ∂P, D ω ∈ Set.Icc (A ω) (B ω))
    (hwidth : ∀ᵐ ω ∂P, B ω - A ω ≤ R) {r : ℝ}
    (hexp_int : Integrable (fun ω ↦ Real.exp (r * D ω)) P) :
    P[fun ω ↦ Real.exp (r * D ω) | m] ≤ᵐ[P]
      fun ω ↦ Real.exp (r * P[D | m] ω + r ^ 2 * (B ω - A ω) ^ 2 / 8) := by
  have hY_int : Integrable (fun ω ↦ D ω - P[D | m] ω) P := hD_int.sub integrable_condExp
  have hDA_int : Integrable (fun ω ↦ D ω - A ω) P := by
    refine Integrable.of_bound
      (hD_int.aestronglyMeasurable.sub (hA.mono hm le_rfl).stronglyMeasurable.aestronglyMeasurable)
      R ?_
    filter_upwards [hAB, hwidth] with ω hω hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hω.1)]
    exact (sub_le_sub_right hω.2 (A ω)).trans hw
  have hA_int : Integrable A P :=
    (hD_int.sub hDA_int).congr (Eventually.of_forall fun ω ↦ by simp)
  have hBA_int : Integrable (fun ω ↦ B ω - A ω) P := by
    refine Integrable.of_bound
      ((hB.mono hm le_rfl).sub (hA.mono hm le_rfl)).stronglyMeasurable.aestronglyMeasurable R ?_
    filter_upwards [hAB, hwidth] with ω hω hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hω.1.trans hω.2))]
    exact hw
  have hB_int : Integrable B P :=
    (hA_int.add hBA_int).congr (Eventually.of_forall fun ω ↦ by simp)
  have hlo : A ≤ᵐ[P] P[D | m] := by
    have hmA : P[A | m] = A := condExp_of_stronglyMeasurable hm hA.stronglyMeasurable hA_int
    simpa only [hmA] using condExp_mono (m := m) hA_int hD_int (hAB.mono fun _ hω ↦ hω.1)
  have hhi : P[D | m] ≤ᵐ[P] B := by
    have hmB : P[B | m] = B := condExp_of_stronglyMeasurable hm hB.stronglyMeasurable hB_int
    simpa only [hmB] using condExp_mono (m := m) hD_int hB_int (hAB.mono fun _ hω ↦ hω.2)
  have hexp_cent_int : Integrable (fun ω ↦ Real.exp (r * (D ω - P[D | m] ω))) P := by
    refine Integrable.of_bound
      (Real.continuous_exp.comp_aestronglyMeasurable (hY_int.aestronglyMeasurable.const_mul r))
      (Real.exp (|r| * R)) ?_
    filter_upwards [hAB, hlo, hhi, hwidth] with ω hω hloω hhiω hw
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have habs : |D ω - P[D | m] ω| ≤ R :=
      abs_le.mpr ⟨by linarith [hω.1, hhiω], by linarith [hω.2, hloω]⟩
    exact (le_abs_self _).trans ((abs_mul r _).symm ▸
      mul_le_mul_of_nonneg_left habs (abs_nonneg r))
  let W : Ω → ℝ := fun ω ↦ Real.exp (r * P[D | m] ω)
  let Z : Ω → ℝ := fun ω ↦ Real.exp (r * (D ω - P[D | m] ω))
  have hW_m : StronglyMeasurable[m] W :=
    Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_condExp.const_mul r)
  have hprod : (fun ω ↦ Real.exp (r * D ω)) = W * Z := by
    ext ω; dsimp [W, Z]; rw [← Real.exp_add]; congr 1; ring
  have hWZ_int : Integrable (W * Z) P := by rwa [← hprod]
  have hpull := condExp_mul_of_stronglyMeasurable_left hW_m hWZ_int hexp_cent_int
  have hbound := condExp_exp_mul_sub_condExp_le_of_mem_Icc hm hA hB hD_int hAB hwidth r
  filter_upwards [hpull, hbound] with ω hp hb
  have hp' : P[fun ω' ↦ Real.exp (r * D ω') | m] ω = W ω * P[Z | m] ω := by
    rw [hprod]; exact hp
  rw [hp', Real.exp_add]
  exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

end ConditionalHoeffdingMeasurable

/-! ### Conditional Lebesgue Jensen for exponential transforms -/

section CondLExpJensen

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : @Measure Ω m₀}

/-- **Conditional Lebesgue Jensen inequality for `exp (-s * L)`**: for `m ≤ m₀` on a probability
space, any `P`-integrable `L : Ω → ℝ`, and any `s : ℝ`,
`ENNReal.ofReal (Real.exp (-s * P[L | m] ω)) ≤
  P⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (-s * L ω')) | m] ω`
for `P`-almost every `ω`. -/
theorem ofReal_exp_neg_mul_condExp_le_condLExp [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ m₀) {L : Ω → ℝ} (hL : Integrable L P) (s : ℝ) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (-s * P[L | m] ω)) ≤
      P⁻[fun ω' ↦ ENNReal.ofReal (Real.exp (-s * L ω')) | m] ω := by
  let _ : MeasurableSpace Ω := m₀
  let X : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (-s * L ω))
  have hPL_meas : Measurable[m] P[L | m] := stronglyMeasurable_condExp.measurable
  have hcond_meas : Measurable[m] P⁻[X | m] := measurable_condLExp m P X
  have hbad_null : ∀ k n : ℕ,
      P {ω | P⁻[X | m] ω ≤ ENNReal.ofReal (Real.exp (-s * P[L | m] ω) - 1 / ((n : ℝ) + 1)) ∧
          |P[L | m] ω| ≤ (k : ℝ)} = 0 := by
    intro k n
    let A : Set Ω :=
      {ω | P⁻[X | m] ω ≤ ENNReal.ofReal (Real.exp (-s * P[L | m] ω) - 1 / ((n : ℝ) + 1)) ∧
        |P[L | m] ω| ≤ (k : ℝ)}
    have hA_m : MeasurableSet[m] A := by
      let : MeasurableSpace Ω := m
      exact (measurableSet_le hcond_meas
        ((Real.continuous_exp.measurable.comp (measurable_const.mul hPL_meas)).sub
          measurable_const).ennreal_ofReal).inter
        (measurableSet_le (continuous_abs.measurable.comp hPL_meas) measurable_const)
    have hA_m0 : MeasurableSet[m₀] A := hm A hA_m
    by_contra hpos
    have hPA_real_pos : 0 < P.real A := ENNReal.toReal_pos hpos (measure_ne_top P A)
    let M : ℝ := Real.exp (|s| * (k : ℝ))
    have hY_bdd : ∀ ω ∈ A, Real.exp (-s * P[L | m] ω) ≤ M := fun ω hω ↦ by
      refine Real.exp_le_exp.mpr ?_
      exact (le_abs_self _).trans ((abs_mul (-s) _).symm ▸
        (by simpa only [abs_neg] using mul_le_mul_of_nonneg_left hω.2 (abs_nonneg s)))
    have hX_lint : ∫⁻ ω in A, X ω ∂P ≤ ENNReal.ofReal M * P A := by
      rw [← setLIntegral_condLExp hm P X hA_m]
      calc
        ∫⁻ ω in A, P⁻[X | m] ω ∂P ≤ ∫⁻ _ in A, ENNReal.ofReal M ∂P := by
          refine setLIntegral_mono_ae' hA_m0 (Eventually.of_forall fun ω hω ↦ ?_)
          refine hω.1.trans (ENNReal.ofReal_le_ofReal ?_)
          have hsub :
              Real.exp (-s * P[L | m] ω) - 1 / ((n : ℝ) + 1) ≤ Real.exp (-s * P[L | m] ω) :=
            sub_le_self _ (by positivity)
          exact hsub.trans (hY_bdd ω hω)
        _ = ENNReal.ofReal M * P A := setLIntegral_const A (ENNReal.ofReal M)
    have hX_lint_ne_top : ∫⁻ ω in A, X ω ∂P ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P A)) hX_lint
    have hX_intOn : IntegrableOn (fun ω ↦ Real.exp (-s * L ω)) A P := by
      have hsm : AEStronglyMeasurable (fun ω ↦ Real.exp (-s * L ω)) (P.restrict A) :=
        (Real.continuous_exp.comp_aestronglyMeasurable
          (hL.aestronglyMeasurable.const_mul (-s))).restrict
      refine ⟨hsm, ?_⟩
      change ∫⁻ ω in A, ‖Real.exp (-s * L ω)‖ₑ ∂P < ⊤
      simpa only [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)] using hX_lint_ne_top.lt_top
    let g : Ω → ℝ := A.indicator (fun ω ↦ Real.exp (-s * P[L | m] ω))
    have hg_m : StronglyMeasurable[m] g :=
      (Real.continuous_exp.comp_stronglyMeasurable
        (stronglyMeasurable_condExp.const_mul (-s))).indicator hA_m
    have hg_bdd : ∀ ω, |g ω| ≤ M := fun ω ↦ by
      by_cases hω : ω ∈ A
      · simp only [g, Set.indicator_of_mem hω, abs_of_pos (Real.exp_pos _)]
        exact hY_bdd ω hω
      · simp only [g, Set.indicator_of_notMem hω, abs_zero]
        exact (Real.exp_pos _).le
    have hg_int : Integrable g P :=
      Integrable.of_bound (hg_m.mono hm).aestronglyMeasurable M
        (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hg_bdd ω)
    have hgL_int : Integrable (fun ω ↦ g ω * L ω) P :=
      hL.bdd_mul (hg_m.mono hm).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hg_bdd ω)
    have hgPL_int : Integrable (fun ω ↦ g ω * P[L | m] ω) P :=
      integrable_condExp.bdd_mul (hg_m.mono hm).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hg_bdd ω)
    have hpull := condExp_mul_of_stronglyMeasurable_left hg_m hgL_int hL
    have hint_eq : ∫ ω, g ω * L ω ∂P = ∫ ω, g ω * P[L | m] ω ∂P := by
      rw [← integral_condExp hm (f := fun ω ↦ g ω * L ω)]
      exact integral_congr_ae hpull
    have hset_int_eq : ∫ ω in A, Real.exp (-s * P[L | m] ω) * (L ω - P[L | m] ω) ∂P = 0 := by
      have h1 : A.indicator (fun ω ↦ Real.exp (-s * P[L | m] ω) * (L ω - P[L | m] ω)) =
          fun ω ↦ g ω * L ω - g ω * P[L | m] ω := by
        ext ω; by_cases hω : ω ∈ A <;> simp [g, hω, mul_sub]
      rw [← integral_indicator hA_m0, h1, integral_sub hgL_int hgPL_int, hint_eq, sub_self]
    have h1_on : IntegrableOn (fun ω ↦ Real.exp (-s * P[L | m] ω)) A P :=
      hg_int.integrableOn.congr_fun (fun ω hω ↦ by simp [g, hω]) hA_m0
    have h2_on :
        IntegrableOn (fun ω ↦ s * (Real.exp (-s * P[L | m] ω) * (L ω - P[L | m] ω))) A P :=
      (((hgL_int.sub hgPL_int).integrableOn.congr_fun
        (fun ω hω ↦ by simp [g, hω, mul_sub]) hA_m0)).const_mul s
    have htan_intOn :
        IntegrableOn (fun ω ↦ Real.exp (-s * P[L | m] ω) * (1 - s * (L ω - P[L | m] ω))) A P :=
      (h1_on.sub h2_on).congr_fun (fun ω _ ↦ by simp only [Pi.sub_apply]; ring) hA_m0
    have hpt_le : ∀ ω ∈ A,
        Real.exp (-s * P[L | m] ω) * (1 - s * (L ω - P[L | m] ω)) ≤ Real.exp (-s * L ω) := by
      intro ω _
      have hexp := Real.add_one_le_exp (-s * (L ω - P[L | m] ω))
      calc
        Real.exp (-s * P[L | m] ω) * (1 - s * (L ω - P[L | m] ω))
          ≤ Real.exp (-s * P[L | m] ω) * Real.exp (-s * (L ω - P[L | m] ω)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = Real.exp (-s * L ω) := by rw [← Real.exp_add]; congr 1; ring
    have hle_int := setIntegral_mono_on htan_intOn hX_intOn hA_m0 hpt_le
    have htan_eval :
        ∫ ω in A, Real.exp (-s * P[L | m] ω) * (1 - s * (L ω - P[L | m] ω)) ∂P =
          ∫ ω in A, Real.exp (-s * P[L | m] ω) ∂P := by
      rw [show (fun ω ↦ Real.exp (-s * P[L | m] ω) * (1 - s * (L ω - P[L | m] ω))) =
          fun ω ↦ Real.exp (-s * P[L | m] ω) -
            s * (Real.exp (-s * P[L | m] ω) * (L ω - P[L | m] ω)) by ext ω; ring]
      rw [integral_sub h1_on h2_on, integral_const_mul, hset_int_eq, mul_zero, sub_zero]
    have hX_eval : ∫ ω in A, Real.exp (-s * L ω) ∂P = (∫⁻ ω in A, P⁻[X | m] ω ∂P).toReal := by
      rw [setLIntegral_condLExp hm P X hA_m]
      have hl := ofReal_integral_eq_lintegral_ofReal hX_intOn
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      change ∫ ω in A, Real.exp (-s * L ω) ∂P =
        (∫⁻ ω in A, ENNReal.ofReal (Real.exp (-s * L ω)) ∂P).toReal
      rw [← hl, ENNReal.toReal_ofReal (setIntegral_nonneg hA_m0 fun _ _ ↦ (Real.exp_pos _).le)]
    have hupper_lint : ∫⁻ ω in A, P⁻[X | m] ω ∂P ≤
        ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-s * P[L | m] ω) - 1 / ((n : ℝ) + 1)) ∂P :=
      setLIntegral_mono_ae' hA_m0 (Eventually.of_forall fun ω hω ↦ hω.1)
    have hsub_int : IntegrableOn
        (fun ω ↦ max (Real.exp (-s * P[L | m] ω) - 1 / ((n : ℝ) + 1)) 0) A P :=
      (h1_on.sub (integrableOn_const (by finiteness))).sup (integrableOn_const (by finiteness))
    have hupper_real : (∫⁻ ω in A, P⁻[X | m] ω ∂P).toReal ≤
        ∫ ω in A, max (Real.exp (-s * P[L | m] ω) - 1 / ((n : ℝ) + 1)) 0 ∂P := by
      have hle_ofReal : ∫⁻ ω in A, P⁻[X | m] ω ∂P ≤
          ENNReal.ofReal
            (∫ ω in A, max (Real.exp (-s * P[L | m] ω) - 1 / ((n : ℝ) + 1)) 0 ∂P) := by
        have hmono : ∫⁻ ω in A, P⁻[X | m] ω ∂P ≤
            ∫⁻ ω in A, ENNReal.ofReal (max (Real.exp (-s * P[L | m] ω) - 1 / ((n : ℝ) + 1)) 0) ∂P :=
          hupper_lint.trans (setLIntegral_mono_ae' hA_m0 (Eventually.of_forall fun ω _ ↦
            ENNReal.ofReal_le_ofReal (le_max_left _ _)))
        rw [← ofReal_integral_eq_lintegral_ofReal hsub_int
          (Eventually.of_forall fun _ ↦ le_max_right _ _)] at hmono
        exact hmono
      have hne_top :
          ENNReal.ofReal
            (∫ ω in A, max (Real.exp (-s * P[L | m] ω) - 1 / ((n : ℝ) + 1)) 0 ∂P) ≠ ⊤ :=
        ENNReal.ofReal_ne_top
      exact ((ENNReal.toReal_le_toReal
          (by rwa [setLIntegral_condLExp hm P X hA_m]) hne_top).mpr hle_ofReal).trans_eq
        (ENNReal.toReal_ofReal (setIntegral_nonneg hA_m0 fun _ _ ↦ le_max_right _ _))
    have hstrict : ∫ ω in A, max (Real.exp (-s * P[L | m] ω) - 1 / ((n : ℝ) + 1)) 0 ∂P <
        ∫ ω in A, Real.exp (-s * P[L | m] ω) ∂P := by
      let ε : ℝ := min (1 / ((n : ℝ) + 1)) (Real.exp (-|s| * (k : ℝ)) / 2)
      have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
      have hε1 : ε ≤ 1 / ((n : ℝ) + 1) := min_le_left _ _
      have hε2 : ε ≤ Real.exp (-|s| * (k : ℝ)) / 2 := min_le_right _ _
      have hpt_gap : ∀ ω ∈ A,
          max (Real.exp (-s * P[L | m] ω) - 1 / ((n : ℝ) + 1)) 0 + ε ≤
            Real.exp (-s * P[L | m] ω) := fun ω hω ↦ by
        have hlb : Real.exp (-|s| * (k : ℝ)) ≤ Real.exp (-s * P[L | m] ω) := by
          refine Real.exp_le_exp.mpr ?_
          have habs : |s * P[L | m] ω| ≤ |s| * (k : ℝ) := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω.2 (abs_nonneg s)
          linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]
        have hle_max : max (Real.exp (-s * P[L | m] ω) - 1 / ((n : ℝ) + 1)) 0 ≤
            Real.exp (-s * P[L | m] ω) - ε :=
          max_le (by linarith) (by linarith)
        linarith
      have hsum_le :=
        setIntegral_mono_on (hsub_int.add (integrableOn_const (by finiteness))) h1_on hA_m0 hpt_gap
      change ∫ ω in A, (max (Real.exp (-s * P[L | m] ω) - 1 / ((n : ℝ) + 1)) 0 + ε) ∂P ≤
        ∫ ω in A, Real.exp (-s * P[L | m] ω) ∂P at hsum_le
      have hadd_eq :
          ∫ ω in A, (max (Real.exp (-s * P[L | m] ω) - 1 / ((n : ℝ) + 1)) 0 + ε) ∂P =
            ∫ ω in A, max (Real.exp (-s * P[L | m] ω) - 1 / ((n : ℝ) + 1)) 0 ∂P +
              P.real A * ε := by
        rw [integral_add hsub_int (integrableOn_const (by finiteness)), setIntegral_const,
          smul_eq_mul]
      rw [hadd_eq] at hsum_le
      linarith [mul_pos hPA_real_pos hε_pos]
    linarith [htan_eval ▸ hle_int, hX_eval]
  rw [ae_iff]
  have hsub : {ω | ¬ (ENNReal.ofReal (Real.exp (-s * P[L | m] ω)) ≤ P⁻[X | m] ω)} ⊆
      ⋃ (k : ℕ) (n : ℕ),
        {ω | P⁻[X | m] ω ≤ ENNReal.ofReal (Real.exp (-s * P[L | m] ω) - 1 / ((n : ℝ) + 1)) ∧
          |P[L | m] ω| ≤ (k : ℝ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_le] at hω
    obtain ⟨k, hk⟩ := exists_nat_ge |P[L | m] ω|
    have hne_top : P⁻[X | m] ω ≠ ⊤ := ne_top_of_lt hω
    have hlt_real : (P⁻[X | m] ω).toReal < Real.exp (-s * P[L | m] ω) := by
      have h1 := hω
      rw [← ENNReal.ofReal_toReal hne_top,
        ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)] at h1
      exact h1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt_real)
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨n, ⟨?_, hk⟩⟩⟩
    calc
      P⁻[X | m] ω = ENNReal.ofReal (P⁻[X | m] ω).toReal := (ENNReal.ofReal_toReal hne_top).symm
      _ ≤ ENNReal.ofReal (Real.exp (-s * P[L | m] ω) - 1 / ((n : ℝ) + 1)) :=
        ENNReal.ofReal_le_ofReal (by linarith)
  exact measure_mono_null hsub (measure_iUnion_null fun k ↦ measure_iUnion_null (hbad_null k))

end CondLExpJensen

end ProbabilityTheory
