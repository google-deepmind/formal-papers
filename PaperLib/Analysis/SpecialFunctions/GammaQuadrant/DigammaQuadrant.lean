module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Positive Critical Point of Real Gamma, the Shifted Quadrant, and Digamma Bounds

This module locates the unique positive critical point `Real.gammaMinPos` (`1 < α < 2`) of
`Real.Gamma` (equivalently, the unique positive zero of `Real.digamma`), introduces the open
shifted upper right quadrant `Complex.gammaQuadrant = {z ∈ ℂ | Real.gammaMinPos < z.re ∧ 0 < z.im}`,
and derives Gauss-series formulas and quantitative bounds for the real and imaginary parts of
`Complex.digamma` in the right half-plane.

## Main declarations

* `Real.gammaMinPos`, `Real.existsUnique_pos_digamma_eq_zero`, `Real.digamma_gammaMinPos`,
  `Real.one_lt_gammaMinPos`, `Real.gammaMinPos_lt_two`, `Real.deriv_Gamma_gammaMinPos`,
  `Real.digamma_pos_iff_gammaMinPos_lt`, `Real.strictMonoOn_Gamma_Ici_gammaMinPos`:
  existence, uniqueness, localization, and monotonicity consequences for the unique positive zero
  of `Real.digamma` / `deriv Real.Gamma`.
* `Complex.gammaQuadrant`, `Complex.nonpole_of_mem_gammaQuadrant`,
  `Complex.norm_Gamma_pos_of_mem`, `Complex.hasDerivAt_Gamma_of_mem`:
  the open shifted quadrant `{z : ℂ | Real.gammaMinPos < z.re ∧ 0 < z.im}`, with convexity,
  openness, slit-plane inclusion, pole avoidance, positivity, differentiability, and witnesses.
* `Complex.digamma_re_eq_tsum`, `Complex.digamma_re_sub_real_digamma_eq_tsum`,
  `Complex.real_digamma_le_digamma_re`, `Complex.real_digamma_lt_digamma_re`,
  `Complex.digamma_re_pos_of_gammaMinPos_le`, `Complex.digamma_im_eq_tsum`,
  `Complex.digamma_im_pos`, `Complex.digamma_im_le_add_pi_div_two_sub_arctan`,
  `Complex.digamma_im_lt_pi_div_two_add_inv_two_mul`, `Complex.digamma_ne_zero_of_re_pos_of_im_pos`:
  real and imaginary parts of `Complex.digamma` from Gauss's series, yielding strict positivity of
  both parts on `Complex.gammaQuadrant` and the uniform bound `Im ψ(x + iy) < π / 2 + 1 / (2x)`.

## References

* Sebastian Eterović, Adele Padgett, *Some equations involving the gamma function*,
  arXiv:2310.01658 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Set Topology
open scoped Real

namespace Real

section GammaMinPos

/-- `Real.digamma 1 = -γ < 0`. -/
theorem digamma_one_neg : digamma 1 < 0 := by
  have h1 : digamma 1 ≤ 0 := by simpa using (digamma_le_log_le one_pos).1
  by_contra hge
  have h0 : digamma 1 = 0 := le_antisymm h1 (not_lt.mp hge)
  have h2 : digamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num,
      digamma_apply_add_one (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]), h0]
    norm_num
  have h2le : digamma 2 ≤ Real.log 2 := (digamma_le_log_le (by norm_num)).1
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  linarith

/-- `Real.digamma 2 > 0`. -/
theorem digamma_two_pos : 0 < digamma 2 := by
  have h := abs_le.mp (abs_digamma_sub_log_le (by norm_num : (0 : ℝ) < 2))
  linarith [Real.log_two_gt_d9]

/-- `Real.digamma` has a unique positive zero, lying strictly between `1` and `2`. -/
theorem existsUnique_pos_digamma_eq_zero : ∃! x : ℝ, 0 < x ∧ digamma x = 0 := by
  have hcont : ContinuousOn digamma (Icc 1 2) := by
    have hc : ContinuousOn digamma (Ioi 0) := by
      simpa [funext polygamma_zero] using (contDiffOn_polygamma_Ioi 0).continuousOn
    exact hc.mono fun x hx ↦ mem_Ioi.mpr (by linarith [hx.1])
  have h0mem : (0 : ℝ) ∈ Icc (digamma 1) (digamma 2) := ⟨digamma_one_neg.le, digamma_two_pos.le⟩
  obtain ⟨α, hαIcc, hα0⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont h0mem
  refine ⟨α, ⟨by linarith [hαIcc.1], hα0⟩, fun x ⟨hxpos, hx0⟩ ↦ ?_⟩
  exact strictMonoOn_digamma_Ioi.injOn hxpos (mem_Ioi.mpr (by linarith [hαIcc.1]))
    (hx0.trans hα0.symm)

/-- The unique positive critical point of `Real.Gamma` (equivalently, the unique positive zero of
`Real.digamma`), satisfying `1 < gammaMinPos < 2`. -/
def gammaMinPos : ℝ := Classical.choose existsUnique_pos_digamma_eq_zero

/-- Definitional unfolding of `Real.gammaMinPos`. -/
theorem gammaMinPos_def :
    gammaMinPos = Classical.choose existsUnique_pos_digamma_eq_zero := (rfl)

/-- `Real.gammaMinPos` is strictly positive. -/
theorem gammaMinPos_pos : 0 < gammaMinPos :=
  (Classical.choose_spec existsUnique_pos_digamma_eq_zero).1.1

/-- `Real.digamma` vanishes at `Real.gammaMinPos`. -/
@[simp, grind =]
theorem digamma_gammaMinPos : digamma gammaMinPos = 0 :=
  (Classical.choose_spec existsUnique_pos_digamma_eq_zero).1.2

/-- Any positive zero of `Real.digamma` equals `Real.gammaMinPos`. -/
theorem eq_gammaMinPos_of_digamma_eq_zero {x : ℝ} (hx : 0 < x) (h : digamma x = 0) :
    x = gammaMinPos :=
  (Classical.choose_spec existsUnique_pos_digamma_eq_zero).2 x ⟨hx, h⟩

/-- `1 < Real.gammaMinPos`. -/
theorem one_lt_gammaMinPos : 1 < gammaMinPos := by
  by_contra h
  have hle : digamma gammaMinPos ≤ digamma 1 :=
    strictMonoOn_digamma_Ioi.monotoneOn gammaMinPos_pos one_pos (not_lt.mp h)
  linarith [digamma_gammaMinPos, digamma_one_neg]

/-- `Real.gammaMinPos < 2`. -/
theorem gammaMinPos_lt_two : gammaMinPos < 2 := by
  by_contra h
  have hle : digamma 2 ≤ digamma gammaMinPos :=
    strictMonoOn_digamma_Ioi.monotoneOn (by norm_num) gammaMinPos_pos (not_lt.mp h)
  linarith [digamma_gammaMinPos, digamma_two_pos]

/-- `deriv Real.Gamma` vanishes at `Real.gammaMinPos`. -/
@[simp, grind =]
theorem deriv_Gamma_gammaMinPos : deriv Gamma gammaMinPos = 0 := by
  have hne : Gamma gammaMinPos ≠ 0 := (Gamma_pos_of_pos gammaMinPos_pos).ne'
  have hd : digamma gammaMinPos = deriv Gamma gammaMinPos / Gamma gammaMinPos := by
    rw [digamma_def, logDeriv_apply]
  rw [digamma_gammaMinPos] at hd
  exact (div_eq_zero_iff.mp hd.symm).resolve_right hne

/-- For `x > 0`, `Real.digamma x > 0` if and only if `Real.gammaMinPos < x`. -/
theorem digamma_pos_iff_gammaMinPos_lt {x : ℝ} (hx : 0 < x) :
    0 < digamma x ↔ gammaMinPos < x := by
  rw [← digamma_gammaMinPos]
  exact strictMonoOn_digamma_Ioi.lt_iff_lt gammaMinPos_pos hx

/-- For `x > 0`, `0 ≤ Real.digamma x` if and only if `Real.gammaMinPos ≤ x`. -/
theorem digamma_nonneg_iff_gammaMinPos_le {x : ℝ} (hx : 0 < x) :
    0 ≤ digamma x ↔ gammaMinPos ≤ x := by
  rw [← digamma_gammaMinPos]
  exact strictMonoOn_digamma_Ioi.le_iff_le gammaMinPos_pos hx

/-- For `x > 0`, `Real.digamma x < 0` if and only if `x < Real.gammaMinPos`. -/
theorem digamma_neg_iff_lt_gammaMinPos {x : ℝ} (hx : 0 < x) :
    digamma x < 0 ↔ x < gammaMinPos := by
  rw [← digamma_gammaMinPos]
  exact strictMonoOn_digamma_Ioi.lt_iff_lt hx gammaMinPos_pos

private theorem real_ne_neg_nat_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) : x ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- `Real.Gamma` is strictly increasing on `[Real.gammaMinPos, ∞)`. -/
theorem strictMonoOn_Gamma_Ici_gammaMinPos : StrictMonoOn Gamma (Ici gammaMinPos) := by
  have hcont : ContinuousOn Gamma (Ici gammaMinPos) :=
    fun x hx ↦ (differentiableAt_Gamma (real_ne_neg_nat_of_pos
      (gammaMinPos_pos.trans_le hx))).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici gammaMinPos) hcont fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hxpos : 0 < x := gammaMinPos_pos.trans hx
  have hdig : 0 < digamma x := (digamma_pos_iff_gammaMinPos_lt hxpos).mpr hx
  have hgam : 0 < Gamma x := Gamma_pos_of_pos hxpos
  rw [show deriv Gamma x = digamma x * Gamma x by
    rw [digamma_def, logDeriv_apply, div_mul_cancel₀ _ hgam.ne']]
  exact mul_pos hdig hgam

/-- `Real.Gamma` is strictly decreasing on `(0, Real.gammaMinPos]`. -/
theorem strictAntiOn_Gamma_Ioc_gammaMinPos : StrictAntiOn Gamma (Ioc 0 gammaMinPos) := by
  have hcont : ContinuousOn Gamma (Ioc 0 gammaMinPos) := fun x hx ↦
    (differentiableAt_Gamma (real_ne_neg_nat_of_pos hx.1)).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 gammaMinPos) hcont fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  have hdig : digamma x < 0 := (digamma_neg_iff_lt_gammaMinPos hx.1).mpr hx.2
  have hgam : 0 < Gamma x := Gamma_pos_of_pos hx.1
  rw [show deriv Gamma x = digamma x * Gamma x by
    rw [digamma_def, logDeriv_apply, div_mul_cancel₀ _ hgam.ne']]
  exact mul_neg_of_neg_of_pos hdig hgam

/-- `Real.gammaMinPos` is the global minimizer of `Real.Gamma` on `(0, ∞)`. -/
theorem Gamma_gammaMinPos_le {x : ℝ} (hx : 0 < x) : Gamma gammaMinPos ≤ Gamma x := by
  rcases le_total gammaMinPos x with hle | hle
  · exact strictMonoOn_Gamma_Ici_gammaMinPos.monotoneOn (le_refl _) hle hle
  · exact strictAntiOn_Gamma_Ioc_gammaMinPos.antitoneOn ⟨hx, hle⟩
      ⟨gammaMinPos_pos, le_refl _⟩ hle

/-- `Real.digamma x → +∞` as `x → +∞`. -/
theorem tendsto_digamma_atTop : Tendsto digamma atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_log_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have h := (abs_le.mp (abs_digamma_sub_log_le (by linarith : 0 < x))).1
  have hinv : 1 / x ≤ 1 := div_le_one_of_le₀ hx (by linarith)
  linarith

/-- `Real.Gamma x → +∞` as `x → +∞`. -/
theorem tendsto_Gamma_atTop : Tendsto Gamma atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_exp_atTop.comp
    (tendsto_atTop_add_const_right atTop (Real.log (Gamma 2) - digamma 2 * 2)
      (tendsto_id.const_mul_atTop digamma_two_pos)))
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hxpos : 0 < x := by linarith
  have hlog_le : Real.log (Gamma 2) + digamma 2 * (x - 2) ≤ Real.log (Gamma x) := by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (Real.log ∘ Gamma)
        (fun t ↦ digamma t) hlt
        (fun t ht ↦ (hasDerivAt_log_Gamma (real_ne_neg_nat_of_pos
          (by linarith [ht.1]))).continuousAt.continuousWithinAt)
        (fun t ht ↦ hasDerivAt_log_Gamma (real_ne_neg_nat_of_pos (by linarith [ht.1])))
      have hcdig : digamma 2 ≤ digamma c :=
        strictMonoOn_digamma_Ioi.monotoneOn (by norm_num) (mem_Ioi.mpr (by linarith [hc.1])) hc.1.le
      have hsub : 0 < x - 2 := by linarith
      rw [eq_div_iff hsub.ne'] at hslope
      simp only [Function.comp_apply] at hslope
      nlinarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (Gamma_pos_of_pos hxpos)] at hexp
  have heq : Real.exp (digamma 2 * x + (Real.log (Gamma 2) - digamma 2 * 2)) =
      Real.exp (Real.log (Gamma 2) + digamma 2 * (x - 2)) := by congr 1; ring
  simpa only [Function.comp_apply, id_eq, heq] using hexp

end GammaMinPos

end Real

namespace Complex

section GammaQuadrantSet

/-- The open shifted upper right quadrant `Q_{α,0} = {z ∈ ℂ | Real.gammaMinPos < z.re ∧ 0 < z.im}`,
where `α = Real.gammaMinPos` is the unique positive zero of `Real.digamma`. -/
def gammaQuadrant : Set ℂ := {z : ℂ | Real.gammaMinPos < z.re ∧ 0 < z.im}

/-- Definitional unfolding of `Complex.gammaQuadrant`. -/
theorem gammaQuadrant_def :
    gammaQuadrant = {z : ℂ | Real.gammaMinPos < z.re ∧ 0 < z.im} := (rfl)

/-- Membership criterion for `Complex.gammaQuadrant`. -/
@[simp, grind =]
theorem mem_gammaQuadrant_iff {z : ℂ} :
    z ∈ gammaQuadrant ↔ Real.gammaMinPos < z.re ∧ 0 < z.im := Iff.rfl

/-- `Complex.gammaQuadrant` is open in `ℂ`. -/
theorem isOpen_gammaQuadrant : IsOpen gammaQuadrant :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)

/-- `Complex.gammaQuadrant` is convex. -/
theorem convex_gammaQuadrant : Convex ℝ gammaQuadrant := by
  intro z hz w hw a b ha hb hab
  simp only [mem_gammaQuadrant_iff, add_re, smul_re, smul_eq_mul, add_im, smul_im] at hz hw ⊢
  constructor
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hw.1
    · have h1 : a * Real.gammaMinPos < a * z.re := mul_lt_mul_of_pos_left hz.1 ha'
      have h2 : b * Real.gammaMinPos ≤ b * w.re := mul_le_mul_of_nonneg_left hw.1.le hb
      have h3 : a * Real.gammaMinPos + b * Real.gammaMinPos = Real.gammaMinPos := by
        linear_combination Real.gammaMinPos * hab
      linarith
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hw.2
    · have h1 : 0 < a * z.im := mul_pos ha' hz.2
      have h2 : 0 ≤ b * w.im := mul_nonneg hb hw.2.le
      linarith

/-- Every point of `Complex.gammaQuadrant` lies in `Complex.slitPlane`. -/
theorem gammaQuadrant_subset_slitPlane : gammaQuadrant ⊆ slitPlane := fun _ hz ↦
  mem_slitPlane_iff.mpr (Or.inl (Real.gammaMinPos_pos.trans hz.1))

/-- Positive witness: `2 + I ∈ Complex.gammaQuadrant`. -/
theorem two_add_I_mem_gammaQuadrant : (2 : ℂ) + I ∈ gammaQuadrant := by
  simp [Real.gammaMinPos_lt_two]

/-- Negative witness: `1 + I ∉ Complex.gammaQuadrant`. -/
theorem one_add_I_not_mem_gammaQuadrant : (1 : ℂ) + I ∉ gammaQuadrant := by
  simp [not_lt.mpr Real.one_lt_gammaMinPos.le]

/-- Negative witness: the real point `2` does not lie in `Complex.gammaQuadrant`. -/
theorem two_not_mem_gammaQuadrant : (2 : ℂ) ∉ gammaQuadrant := by
  simp

/-- Every point of `Complex.gammaQuadrant` avoids all nonpositive integer poles `-m` (`m : ℕ`). -/
theorem nonpole_of_mem_gammaQuadrant {z : ℂ} (hz : z ∈ gammaQuadrant) (m : ℕ) :
    z ≠ -(m : ℂ) := by
  intro h
  have hr := congrArg Complex.re h
  simp only [neg_re, natCast_re] at hr
  have hzre : 0 < z.re := Real.gammaMinPos_pos.trans hz.1
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- `‖Complex.Gamma z‖` is strictly positive on `Complex.gammaQuadrant`. -/
theorem norm_Gamma_pos_of_mem {z : ℂ} (hz : z ∈ gammaQuadrant) : 0 < ‖Gamma z‖ :=
  norm_pos_iff.mpr (Gamma_ne_zero (nonpole_of_mem_gammaQuadrant hz))

/-- Exact complex derivative of `Complex.Gamma` on `Complex.gammaQuadrant`. -/
theorem hasDerivAt_Gamma_of_mem {z : ℂ} (hz : z ∈ gammaQuadrant) :
    HasDerivAt Gamma (Gamma z * digamma z) z := by
  have hslit := gammaQuadrant_subset_slitPlane hz
  have hlog : HasDerivAt TauCeti.logGamma (digamma z) z := by
    rw [← TauCeti.deriv_logGamma hslit]
    exact (TauCeti.differentiableOn_logGamma.differentiableAt
      (isOpen_slitPlane.mem_nhds hslit)).hasDerivAt
  have hexp := hlog.cexp
  rw [TauCeti.exp_logGamma hslit] at hexp
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_slitPlane.mem_nhds hslit] with ζ hζ
  exact (TauCeti.exp_logGamma hζ).symm

end GammaQuadrantSet

section DigammaParts

private theorem nonpole_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  have hr := congrArg Complex.re h
  simp only [neg_re, natCast_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem gaussTerm_re (x y : ℝ) (n : ℕ) :
    (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + (y : ℂ) * I + n)).re =
      1 / ((n : ℝ) + 1) - (x + n) / ((x + n) ^ 2 + y ^ 2) := by
  have h1 : (1 / ((n : ℂ) + 1)).re = 1 / ((n : ℝ) + 1) := by
    rw [one_div, one_div, inv_re, normSq_apply]
    simp only [add_re, natCast_re, one_re, add_im, natCast_im, one_im, add_zero, mul_zero]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have h2 : (1 / ((x : ℂ) + (y : ℂ) * I + n)).re = (x + n) / ((x + n) ^ 2 + y ^ 2) := by
    rw [one_div, inv_re, normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      natCast_re, add_im, mul_im, zero_add, natCast_im, add_zero]
    ring
  rw [sub_re, h1, h2]

private theorem gaussTerm_im (x y : ℝ) (n : ℕ) :
    (1 / ((n : ℂ) + 1) - 1 / ((x : ℂ) + (y : ℂ) * I + n)).im =
      y / ((x + n) ^ 2 + y ^ 2) := by
  have h1 : (1 / ((n : ℂ) + 1)).im = 0 := by rw [one_div, inv_im]; simp
  have h2 : (1 / ((x : ℂ) + (y : ℂ) * I + n)).im = -y / ((x + n) ^ 2 + y ^ 2) := by
    rw [one_div, inv_im, normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      natCast_re, add_im, mul_im, zero_add, natCast_im, add_zero]
    ring
  rw [sub_im, h1, h2]; ring

/-- Series representation for the real part of `Complex.digamma (x + y * I)` for `x > 0`. -/
theorem digamma_re_eq_tsum {x y : ℝ} (hx : 0 < x) :
    (digamma ((x : ℂ) + (y : ℂ) * I)).re =
      -Real.eulerMascheroniConstant +
        ∑' n : ℕ, (1 / ((n : ℝ) + 1) - (x + n) / ((x + n) ^ 2 + y ^ 2)) := by
  have hre : 0 < ((x : ℂ) + (y : ℂ) * I).re := by simpa using hx
  rw [digamma_eq_gaussSeries (nonpole_of_re_pos hre), add_re, neg_re, ofReal_re,
    Complex.re_tsum (summable_gaussSeries _)]
  congr 1
  exact tsum_congr (gaussTerm_re x y)

/-- Series representation for the imaginary part of `Complex.digamma (x + y * I)` for `x > 0`. -/
theorem digamma_im_eq_tsum {x y : ℝ} (hx : 0 < x) :
    (digamma ((x : ℂ) + (y : ℂ) * I)).im = ∑' n : ℕ, y / ((x + n) ^ 2 + y ^ 2) := by
  have hre : 0 < ((x : ℂ) + (y : ℂ) * I).re := by simpa using hx
  rw [digamma_eq_gaussSeries (nonpole_of_re_pos hre), add_im, neg_im, ofReal_im, neg_zero,
    zero_add, Complex.im_tsum (summable_gaussSeries _)]
  exact tsum_congr (gaussTerm_im x y)

private theorem summable_digamma_re_terms (x y : ℝ) :
    Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - (x + n) / ((x + n) ^ 2 + y ^ 2) := by
  have h := Complex.hasSum_re (summable_gaussSeries ((x : ℂ) + (y : ℂ) * I)).hasSum
  exact (h.congr_fun fun n ↦ (gaussTerm_re x y n).symm).summable

private theorem summable_digamma_im_terms (x y : ℝ) :
    Summable fun n : ℕ ↦ y / ((x + n) ^ 2 + y ^ 2) := by
  have h := Complex.hasSum_im (summable_gaussSeries ((x : ℂ) + (y : ℂ) * I)).hasSum
  exact (h.congr_fun fun n ↦ (gaussTerm_im x y n).symm).summable

/-- Exact positive-term series for `Re ψ(x + iy) - ψ(x)` when `x > 0`. -/
theorem digamma_re_sub_real_digamma_eq_tsum {x y : ℝ} (hx : 0 < x) :
    (digamma ((x : ℂ) + (y : ℂ) * I)).re - Real.digamma x =
      ∑' n : ℕ, y ^ 2 / ((x + n) * ((x + n) ^ 2 + y ^ 2)) := by
  have hreal : Real.digamma x = (digamma ((x : ℂ) + (0 : ℝ) * I)).re := by
    simp [digamma_ofReal]
  rw [hreal, digamma_re_eq_tsum hx, digamma_re_eq_tsum hx]
  have hsub := (summable_digamma_re_terms x y).tsum_sub (summable_digamma_re_terms x 0)
  rw [show -Real.eulerMascheroniConstant +
        (∑' n : ℕ, (1 / ((n : ℝ) + 1) - (x + n) / ((x + n) ^ 2 + y ^ 2))) -
      (-Real.eulerMascheroniConstant +
        ∑' n : ℕ, (1 / ((n : ℝ) + 1) - (x + n) / ((x + n) ^ 2 + (0 : ℝ) ^ 2))) =
      (∑' n : ℕ, (1 / ((n : ℝ) + 1) - (x + n) / ((x + n) ^ 2 + y ^ 2))) -
        ∑' n : ℕ, (1 / ((n : ℝ) + 1) - (x + n) / ((x + n) ^ 2 + (0 : ℝ) ^ 2)) by ring,
    ← hsub]
  refine tsum_congr fun n ↦ ?_
  have hxn : 0 < x + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hden : 0 < (x + n) ^ 2 + y ^ 2 := by positivity
  field_simp [hxn.ne', hden.ne']; ring

/-- Quantitative lower bound for `Re ψ(x + iy)` via the `n = 0` term of the difference series:
`ψ(x) + y² / (x (x² + y²)) ≤ Re ψ(x + iy)` for `x > 0`. -/
theorem real_digamma_add_le_digamma_re {x y : ℝ} (hx : 0 < x) :
    Real.digamma x + y ^ 2 / (x * (x ^ 2 + y ^ 2)) ≤ (digamma ((x : ℂ) + (y : ℂ) * I)).re := by
  have hs : Summable fun n : ℕ ↦ y ^ 2 / ((x + n) * ((x + n) ^ 2 + y ^ 2)) := by
    have hsub := (summable_digamma_re_terms x y).sub (summable_digamma_re_terms x 0)
    refine hsub.congr fun n ↦ ?_
    have hxn : 0 < x + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden : 0 < (x + n) ^ 2 + y ^ 2 := by positivity
    field_simp [hxn.ne', hden.ne']; ring
  have hle : y ^ 2 / (x * (x ^ 2 + y ^ 2)) ≤
      ∑' n : ℕ, y ^ 2 / ((x + n) * ((x + n) ^ 2 + y ^ 2)) := by
    have h0 := hs.le_tsum (0 : ℕ) fun n _ ↦ by
      have hxn : 0 < x + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
      positivity
    simpa using h0
  linarith [digamma_re_sub_real_digamma_eq_tsum (y := y) hx]

/-- For every `x > 0` and `y ∈ ℝ`, `Real.digamma x ≤ (Complex.digamma (x + y * I)).re`. -/
theorem real_digamma_le_digamma_re {x y : ℝ} (hx : 0 < x) :
    Real.digamma x ≤ (digamma ((x : ℂ) + (y : ℂ) * I)).re := by
  have hnn : 0 ≤ y ^ 2 / (x * (x ^ 2 + y ^ 2)) := by positivity
  linarith [real_digamma_add_le_digamma_re (y := y) hx]

/-- For every `x > 0` and `y ≠ 0`, `Real.digamma x < (Complex.digamma (x + y * I)).re`. -/
theorem real_digamma_lt_digamma_re {x y : ℝ} (hx : 0 < x) (hy : y ≠ 0) :
    Real.digamma x < (digamma ((x : ℂ) + (y : ℂ) * I)).re := by
  have hpos : 0 < y ^ 2 / (x * (x ^ 2 + y ^ 2)) := by positivity
  linarith [real_digamma_add_le_digamma_re (y := y) hx]

/-- For `x ≥ Real.gammaMinPos` and `y ≠ 0`, `(Complex.digamma (x + y * I)).re > 0`. -/
theorem digamma_re_pos_of_gammaMinPos_le {x y : ℝ} (hx : Real.gammaMinPos ≤ x) (hy : y ≠ 0) :
    0 < (digamma ((x : ℂ) + (y : ℂ) * I)).re := by
  have hxpos : 0 < x := Real.gammaMinPos_pos.trans_le hx
  have h0 : 0 ≤ Real.digamma x := (Real.digamma_nonneg_iff_gammaMinPos_le hxpos).mpr hx
  exact h0.trans_lt (real_digamma_lt_digamma_re hxpos hy)

/-- In the open upper right quadrant (`x > 0`, `y > 0`), `(Complex.digamma (x + y * I)).im > 0`. -/
theorem digamma_im_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < (digamma ((x : ℂ) + (y : ℂ) * I)).im := by
  rw [digamma_im_eq_tsum hx]
  have hs := summable_digamma_im_terms x y
  have h0 := hs.le_tsum (0 : ℕ) fun n _ ↦ by positivity
  have hterm : 0 < y / ((x + (0 : ℕ)) ^ 2 + y ^ 2) := by positivity
  exact hterm.trans_le h0

/-- Sharp arctangent comparison upper bound for the imaginary part of `Complex.digamma` in the
upper right quadrant: for `x > 0` and `y > 0`,
`(digamma (x + y * I)).im ≤ y / (x² + y²) + (π / 2 - arctan (x / y))`. -/
theorem digamma_im_le_add_pi_div_two_sub_arctan {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (digamma ((x : ℂ) + (y : ℂ) * I)).im ≤
      y / (x ^ 2 + y ^ 2) + (Real.pi / 2 - Real.arctan (x / y)) := by
  rw [digamma_im_eq_tsum hx]
  have hs := summable_digamma_im_terms x y
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, add_zero]
  gcongr
  have hstep (n : ℕ) : y / ((x + (n + 1 : ℕ)) ^ 2 + y ^ 2) ≤
      Real.arctan ((x + (n + 1 : ℕ)) / y) - Real.arctan ((x + (n : ℕ)) / y) := by
    let f : ℝ → ℝ := fun t ↦ Real.arctan ((x + t) / y)
    have hderiv (t : ℝ) : HasDerivAt f (y / ((x + t) ^ 2 + y ^ 2)) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ (x + u) / y) (1 / y) t := by
        simpa using ((hasDerivAt_id t).const_add x).div_const y
      refine ((Real.hasDerivAt_arctan ((x + t) / y)).comp t hlin).congr_deriv ?_
      have hden : (x + t) ^ 2 + y ^ 2 ≠ 0 := by positivity
      field_simp [hy.ne', hden]; ring
    have hlt : (n : ℝ) < (n + 1 : ℕ) := by push_cast; linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ y / ((x + t) ^ 2 + y ^ 2)) hlt
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
    have hdiff : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hdiff, div_one] at hslope; rw [← hslope]
    have hc_le : x + c ≤ x + (n + 1 : ℕ) := by linarith [hc.2]
    have hc_pos : 0 ≤ x + c := by linarith [hc.1, Nat.cast_nonneg (α := ℝ) n]
    have hsq : (x + c) ^ 2 + y ^ 2 ≤ (x + (n + 1 : ℕ)) ^ 2 + y ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left hy.le (by positivity) hsq
  have hs_shift : Summable fun n : ℕ ↦ y / ((x + (n + 1 : ℕ)) ^ 2 + y ^ 2) :=
    (summable_nat_add_iff 1).mpr hs
  refine hs_shift.tsum_le_of_sum_range_le fun N ↦ ?_
  calc ∑ n ∈ Finset.range N, y / ((x + (n + 1 : ℕ)) ^ 2 + y ^ 2)
      ≤ ∑ n ∈ Finset.range N,
          (Real.arctan ((x + (n + 1 : ℕ)) / y) - Real.arctan ((x + (n : ℕ)) / y)) :=
        Finset.sum_le_sum fun n _ ↦ hstep n
    _ = Real.arctan ((x + (N : ℕ)) / y) - Real.arctan (x / y) := by
        simpa using Finset.sum_range_sub (fun k : ℕ ↦ Real.arctan ((x + (k : ℕ)) / y)) N
    _ ≤ Real.pi / 2 - Real.arctan (x / y) := by
        linarith [Real.arctan_lt_pi_div_two ((x + (N : ℕ)) / y)]

/-- Uniform upper bound for `(Complex.digamma (x + y * I)).im` in the upper right quadrant,
independent of `y > 0`: `(digamma (x + y * I)).im < π / 2 + 1 / (2 * x)`. -/
theorem digamma_im_lt_pi_div_two_add_inv_two_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (digamma ((x : ℂ) + (y : ℂ) * I)).im < Real.pi / 2 + 1 / (2 * x) := by
  have h1 := digamma_im_le_add_pi_div_two_sub_arctan hx hy
  have h2 : y / (x ^ 2 + y ^ 2) ≤ 1 / (2 * x) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (x - y)]
  have h3 : 0 < Real.arctan (x / y) := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (div_pos hx hy)
  linarith

/-- `Complex.digamma z ≠ 0` everywhere in the open upper right quadrant (`0 < z.re` and
`0 < z.im`). -/
theorem digamma_ne_zero_of_re_pos_of_im_pos {z : ℂ} (hx : 0 < z.re) (hy : 0 < z.im) :
    digamma z ≠ 0 := by
  intro h0
  have him := digamma_im_pos hx hy
  rw [re_add_im z, h0, zero_im] at him
  exact lt_irrefl 0 him

end DigammaParts

end Complex
