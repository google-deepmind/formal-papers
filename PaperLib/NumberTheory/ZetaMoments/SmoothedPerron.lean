module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Smoothed Perron Kernel, Left-Plane `ζ'/ζ` Bounds, and Conditional Vertical Estimate

Develops the truncated smoothed Perron kernel
`u ↦ (2π)⁻¹ ∫_{-H}^H u^{c + iy} / (c + iy)^2 dy`,
simple trivial zeros at negative even integers, uniform `O(log (|Im z| + 2M + 4))` left-plane
bounds for `logDeriv riemannZeta`, and the conditional `RiemannHypothesis` vertical bound on
`Re z ≥ 3 / 4`.

## Main declarations

- `RiemannZeta.smoothedPerronKernel`, `RiemannZeta.smoothedPerronKernel_def`,
  `RiemannZeta.norm_smoothedPerronKernel_sub_max_log_le`: truncated smoothed Perron kernel and its
  `u^c / H` approximation to `max 0 (Real.log u)`.
- `RiemannZeta.meromorphicOrderAt_riemannZeta_neg_two_mul`: simple trivial zeros at `-(2 * n)`.
- `RiemannZeta.norm_logDeriv_riemannZeta_neg_odd_le`,
  `RiemannZeta.norm_logDeriv_riemannZeta_horizontal_left_le`: uniform `O(log (|Im z| + 2M + 4))`
  bounds on `Re z = -(2M + 1)` and on left horizontal segments `Re z ∈ [-(2M + 1), -1/2]`.
- `RiemannZeta.exists_norm_logDeriv_riemannZeta_le_of_re_ge_three_fourths_of_rh`: conditional
  vertical bound `‖logDeriv riemannZeta z‖ ≤ C log (|Im z| + 2)` for `Re z ≥ 3 / 4` under
  `RiemannHypothesis`.

## References

* Tingyu Tao, *Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
  zeta Function*, arXiv:2407.20023 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction LSeries.notation

namespace RiemannZeta

/-! ### Section 1: Smoothed Perron kernel `u^w / w^2` -/

/-- Truncated smoothed Perron kernel `(2π)⁻¹ ∫_{-H}^H u^{c + iy} / (c + iy)^2 dy`. -/
noncomputable def smoothedPerronKernel (u c H : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ y in (-H)..H, (u : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I) ^ 2

/-- Definitional unfolding of `smoothedPerronKernel`. -/
theorem smoothedPerronKernel_def (u c H : ℝ) :
    smoothedPerronKernel u c H = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y in (-H)..H, (u : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I) ^ 2 := rfl

@[simp]
theorem smoothedPerronKernel_zero_height (u c : ℝ) : smoothedPerronKernel u c 0 = 0 := by
  simp [smoothedPerronKernel]

@[simp]
theorem smoothedPerronKernel_zero {c H : ℝ} (hc : c ≠ 0) : smoothedPerronKernel 0 c H = 0 := by
  rw [smoothedPerronKernel]
  have hfn : (fun y : ℝ ↦
      ((0 : ℝ) : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I) ^ 2) = fun _ ↦ 0 := by
    ext y
    have hne : (c : ℂ) + (y : ℂ) * I ≠ 0 := fun h ↦ hc (by simpa using congrArg Complex.re h)
    simp [Complex.zero_cpow hne]
  rw [hfn, intervalIntegral.integral_zero, mul_zero]

/-- Reversing the truncation height negates `smoothedPerronKernel`. -/
theorem smoothedPerronKernel_neg_height (u c H : ℝ) :
    smoothedPerronKernel u c (-H) = -smoothedPerronKernel u c H := by
  rw [smoothedPerronKernel, smoothedPerronKernel, neg_neg, intervalIntegral.integral_symm, mul_neg]

/-- For `0 ≤ u`, `smoothedPerronKernel u c H` is conjugation-invariant (real-valued). -/
theorem conj_smoothedPerronKernel {u : ℝ} (hu : 0 ≤ u) (c H : ℝ) :
    (starRingEnd ℂ) (smoothedPerronKernel u c H) = smoothedPerronKernel u c H := by
  rw [smoothedPerronKernel, map_mul, map_inv₀, Complex.conj_ofReal,
    ← intervalIntegral.intervalIntegral_conj]
  congr 1
  have hconj : ∀ y : ℝ,
      (starRingEnd ℂ) ((u : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I) ^ 2) =
        (u : ℂ) ^ ((c : ℂ) + ((-y : ℝ) : ℂ) * I) / ((c : ℂ) + ((-y : ℝ) : ℂ) * I) ^ 2 := by
    intro y
    have hline : (starRingEnd ℂ) ((c : ℂ) + (y : ℂ) * I) = (c : ℂ) + ((-y : ℝ) : ℂ) * I := by
      simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have harg : (u : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hu]; exact Real.pi_ne_zero.symm
    have hcp : (starRingEnd ℂ) ((u : ℂ) ^ ((c : ℂ) + (y : ℂ) * I)) =
        (u : ℂ) ^ ((c : ℂ) + ((-y : ℝ) : ℂ) * I) := by
      simpa [Complex.conj_ofReal, hline] using
        (Complex.cpow_conj (u : ℂ) ((c : ℂ) + (y : ℂ) * I) harg).symm
    rw [map_div₀, map_pow, hcp, hline]
  simp_rw [hconj]
  simpa only [neg_neg] using (intervalIntegral.integral_comp_neg
    (fun y : ℝ ↦ (u : ℂ) ^ ((c : ℂ) + (y : ℂ) * I) / ((c : ℂ) + (y : ℂ) * I) ^ 2)
    (a := -H) (b := H))

private noncomputable def smoothedFn (u : ℝ) (w : ℂ) : ℂ := (u : ℂ) ^ w / w ^ 2

private lemma norm_smoothedFn {u : ℝ} (hu : 0 < u) (w : ℂ) :
    ‖smoothedFn u w‖ = u ^ w.re / (w.re ^ 2 + w.im ^ 2) := by
  rw [smoothedFn, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu, norm_pow,
    Complex.sq_norm, Complex.normSq_apply, sq, sq]

private lemma differentiableOn_smoothedFn {u : ℝ} (hu : 0 < u) :
    DifferentiableOn ℂ (smoothedFn u) {w : ℂ | w ≠ 0} := fun w hw ↦
  (((differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))) w).div
    (differentiableAt_id.pow 2) (pow_ne_zero 2 hw)).differentiableWithinAt

private lemma integral_inv_sq_add_sq_le {H : ℝ} (hH : 0 < H) (a b : ℝ) :
    ∫ σ in a..b, (σ ^ 2 + H ^ 2)⁻¹ ≤ Real.pi / H := by
  rcases le_or_gt a b with hab | hab
  · have hcont : Continuous (fun σ : ℝ ↦ (σ ^ 2 + H ^ 2)⁻¹) :=
      ((continuous_pow 2).add continuous_const).inv₀ fun σ ↦ (by positivity : 0 < σ ^ 2 + H ^ 2).ne'
    have hderiv : ∀ σ ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ ↦ Real.arctan (x / H) / H) ((σ ^ 2 + H ^ 2)⁻¹) σ := fun σ _ ↦ by
      refine (((hasDerivAt_id' σ).div_const H).arctan.div_const H).congr_deriv ?_
      field_simp [hH.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
    have hdiff : Real.arctan (b / H) - Real.arctan (a / H) ≤ Real.pi := by
      linarith [Real.neg_pi_div_two_lt_arctan (a / H), Real.arctan_lt_pi_div_two (b / H)]
    calc Real.arctan (b / H) / H - Real.arctan (a / H) / H
        = (Real.arctan (b / H) - Real.arctan (a / H)) / H := by ring
      _ ≤ Real.pi / H := div_le_div_of_nonneg_right hdiff hH.le
  · rw [intervalIntegral.integral_symm]
    have hnn : 0 ≤ ∫ σ in b..a, (σ ^ 2 + H ^ 2)⁻¹ :=
      intervalIntegral.integral_nonneg hab.le fun σ _ ↦ by positivity
    linarith [div_nonneg Real.pi_pos.le hH.le]

private lemma norm_integral_smoothedFn_horiz_le {u H : ℝ} (hu : 0 < u) (hH : 0 < H)
    {a b y : ℝ} (hab : a ≤ b) (hy : |y| = H) {M : ℝ} (hM : ∀ σ ∈ Set.Icc a b, u ^ σ ≤ M) :
    ‖∫ σ in a..b, smoothedFn u ((σ : ℂ) + (y : ℂ) * I)‖ ≤ M * Real.pi / H := by
  have hy2 : y ^ 2 = H ^ 2 := by rw [← sq_abs y, hy]
  have hmaj : Continuous (fun σ : ℝ ↦ M * (σ ^ 2 + H ^ 2)⁻¹) := continuous_const.mul
    (((continuous_pow 2).add continuous_const).inv₀ fun σ ↦ (by positivity : 0 < σ ^ 2 + H ^ 2).ne')
  have hnorm : ∀ σ ∈ Set.Ioc a b,
      ‖smoothedFn u ((σ : ℂ) + (y : ℂ) * I)‖ ≤ M * (σ ^ 2 + H ^ 2)⁻¹ := fun σ hσ ↦ by
    rw [norm_smoothedFn hu, show ((σ : ℂ) + (y : ℂ) * I).re = σ by simp,
      show ((σ : ℂ) + (y : ℂ) * I).im = y by simp, hy2, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hM σ ⟨hσ.1.le, hσ.2⟩) (by positivity)
  have hM0 : 0 ≤ M := le_trans (Real.rpow_nonneg hu.le a) (hM a (left_mem_Icc.mpr hab))
  calc ‖∫ σ in a..b, smoothedFn u ((σ : ℂ) + (y : ℂ) * I)‖
      ≤ ∫ σ in a..b, M * (σ ^ 2 + H ^ 2)⁻¹ :=
        intervalIntegral.norm_integral_le_of_norm_le hab
          (Eventually.of_forall hnorm) (hmaj.intervalIntegrable a b)
    _ = M * ∫ σ in a..b, (σ ^ 2 + H ^ 2)⁻¹ := intervalIntegral.integral_const_mul M _
    _ ≤ M * (Real.pi / H) := mul_le_mul_of_nonneg_left (integral_inv_sq_add_sq_le hH a b) hM0
    _ = M * Real.pi / H := by ring

private lemma norm_integral_smoothedFn_vert_le {u H : ℝ} (hu : 0 < u) (hH : 0 < H)
    {b : ℝ} (hb : 1 ≤ |b|) (hub : u ^ b ≤ 1) :
    ‖∫ y in (-H)..H, smoothedFn u ((b : ℂ) + (y : ℂ) * I)‖ ≤ 2 * H / b ^ 2 := by
  have hb2_pos : 0 < b ^ 2 := by nlinarith [sq_abs b]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y : ℝ ↦ smoothedFn u ((b : ℂ) + (y : ℂ) * I)) (a := -H) (b := H) (C := 1 / b ^ 2)
    fun y _ ↦ by
      rw [norm_smoothedFn hu, show ((b : ℂ) + (y : ℂ) * I).re = b by simp,
        show ((b : ℂ) + (y : ℂ) * I).im = y by simp]
      exact div_le_div₀ zero_le_one hub hb2_pos (by linarith [sq_nonneg y])
  rw [show |H - -H| = 2 * H by rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring] at hint
  linarith [show 1 / b ^ 2 * (2 * H) = 2 * H / b ^ 2 by ring]

private lemma norm_two_pi_I_inv_horiz_vert {u c H R : ℝ} (hH : 0 < H) (hR : 0 < R)
    {A B C : ℂ} (hA : ‖A‖ ≤ u ^ c * Real.pi / H) (hB : ‖B‖ ≤ u ^ c * Real.pi / H)
    (hC : ‖C‖ ≤ 2 * H / R ^ 2) :
    ‖(2 * (Real.pi : ℂ) * I)⁻¹ * (A - B + I * C)‖ ≤ u ^ c / H + H / (Real.pi * R ^ 2) := by
  have hnorm_2piI : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hedges : ‖A - B + I * C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ :=
    (norm_add_le _ _).trans (by
      rw [norm_mul, Complex.norm_I, one_mul]; gcongr; exact norm_sub_le A B)
  rw [norm_mul, hnorm_2piI]
  calc (2 * Real.pi)⁻¹ * ‖A - B + I * C‖
      ≤ (2 * Real.pi)⁻¹ * (u ^ c * Real.pi / H + u ^ c * Real.pi / H + 2 * H / R ^ 2) := by
        gcongr; linarith
    _ = u ^ c / H + H / (Real.pi * R ^ 2) := by
        field_simp [Real.pi_ne_zero, hH.ne', hR.ne']; ring

/-- **Smoothed Perron kernel approximation**: for all `u > 0`, `c > 0`, and `H > 0`,
`‖smoothedPerronKernel u c H - ((max 0 (Real.log u) : ℝ) : ℂ)‖ ≤ u ^ c / H`. -/
theorem norm_smoothedPerronKernel_sub_max_log_le {u c H : ℝ}
    (hu : 0 < u) (hc : 0 < c) (hH : 0 < H) :
    ‖smoothedPerronKernel u c H - ((max 0 (Real.log u) : ℝ) : ℂ)‖ ≤ u ^ c / H := by
  have h2piI_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have htend_tail : Tendsto (fun R : ℝ ↦ u ^ c / H + H / (Real.pi * R ^ 2))
      atTop (𝓝 (u ^ c / H)) := by
    have hsq := Tendsto.const_mul_atTop Real.pi_pos (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa [div_eq_mul_inv] using (hsq.inv_tendsto_atTop.const_mul H).const_add (u ^ c / H)
  rcases le_or_gt 1 u with hu1 | hu1
  · rw [max_eq_right (Real.log_nonneg hu1)]
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend_tail ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR_pos : 0 < R := by linarith
    set z_bl : ℂ := (-R : ℂ) - (H : ℂ) * I
    set w_tr : ℂ := (c : ℂ) + (H : ℂ) * I
    set U : Set ℂ := Set.Ioo (-(R + 1)) (c + 1) ×ℂ Set.Ioo (-(H + 1)) (H + 1)
    have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := fun w hw ↦ by
      rw [Complex.Rectangle, Complex.mem_reProdIm, show z_bl.re = -R by simp [z_bl],
        show w_tr.re = c by simp [w_tr], show z_bl.im = -H by simp [z_bl],
        show w_tr.im = H by simp [w_tr], Set.uIcc_of_le (by linarith),
        Set.uIcc_of_le (by linarith)] at hw
      exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
        ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
    set S0 : Finset ℂ := {0}
    have hF_diff : DifferentiableOn ℂ (smoothedFn u) (U \ (S0 : Set ℂ)) :=
      (differentiableOn_smoothedFn hu).mono fun w hw ↦ by simpa [S0] using hw.2
    have hfront_off : ∀ w ∈ frontier (Complex.Rectangle z_bl w_tr), w ∉ (S0 : Set ℂ) := by
      intro w hw h0; rw [Finset.coe_singleton, Set.mem_singleton_iff] at h0; subst h0
      rw [Complex.frontier_rectangle, show z_bl.re = -R by simp [z_bl],
        show w_tr.re = c by simp [w_tr], show z_bl.im = -H by simp [z_bl],
        show w_tr.im = H by simp [w_tr], Set.uIcc_of_le (by linarith),
        Set.uIcc_of_le (by linarith)] at hw
      simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_Icc, zero_re, zero_im] at hw
      rcases hw with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
      (isOpen_Ioo.reProdIm isOpen_Ioo) hF_diff
      (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr).absolutelyContinuousOnInterval
      (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
      (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
      (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
    have hres0 : TauCeti.Contour.residue (smoothedFn u) 0 = (Real.log u : ℂ) := by
      have hg_an : AnalyticAt ℂ (fun w : ℂ ↦ (u : ℂ) ^ w) 0 :=
        ((differentiable_id (𝕜 := ℂ)).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))).analyticAt 0
      rw [show smoothedFn u = fun w : ℂ ↦ (u : ℂ) ^ w / (w - 0) ^ (1 + 1) by
          ext w; simp [smoothedFn],
        TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_an 1, iteratedDeriv_one]
      have hd : HasDerivAt (fun w : ℂ ↦ (u : ℂ) ^ w) ((Real.log u : ℂ)) 0 := by
        simpa [Complex.cpow_zero, Complex.ofReal_log hu.le] using
          ((hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne')))
      simp [hd.deriv]
    have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 0 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, show z_bl.re = -R by simp [z_bl],
          show w_tr.re = c by simp [w_tr], show z_bl.im = -H by simp [z_bl],
          show w_tr.im = H by simp [w_tr]]
        simp only [zero_re, zero_im, Set.mem_Ioo]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
    have hrect := Complex.integral_rectBoundary (hF_diff.continuousOn.mono fun w hw ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hw), hfront_off w hw⟩)
    rw [show z_bl.re = -R by simp [z_bl], show w_tr.re = c by simp [w_tr],
      show z_bl.im = -H by simp [z_bl], show w_tr.im = H by simp [w_tr]] at hrect
    rw [hrect, Finset.sum_singleton, hw0, one_smul, hres0] at hres
    set I_bot := ∫ σ in (-R)..c, smoothedFn u ((σ : ℂ) + (-H : ℝ) * I)
    set I_top := ∫ σ in (-R)..c, smoothedFn u ((σ : ℂ) + (H : ℂ) * I)
    set I_right := ∫ y in (-H)..H, smoothedFn u ((c : ℂ) + (y : ℂ) * I)
    set I_left := ∫ y in (-H)..H, smoothedFn u (((-R : ℝ) : ℂ) + (y : ℂ) * I)
    have hsplit : smoothedPerronKernel u c H - (Real.log u : ℂ) =
        (2 * (Real.pi : ℂ) * I)⁻¹ * (I_top - I_bot + I * I_left) := by
      have hI_right : I * I_right =
          2 * (Real.pi : ℂ) * I * (Real.log u : ℂ) + (I_top - I_bot + I * I_left) := by
        have hres' : I_bot - I_top + I * I_right - I * I_left =
            2 * (Real.pi : ℂ) * I * (Real.log u : ℂ) := by
          simpa only [I_bot, I_top, I_left, I_right, smul_eq_mul, Complex.ofReal_neg] using hres
        linear_combination hres'
      have hmul := congrArg (fun v ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * v) hI_right
      have hlhs : (2 * (Real.pi : ℂ) * I)⁻¹ * (I * I_right) = smoothedPerronKernel u c H := by
        rw [smoothedPerronKernel_def,
          show (2 * (Real.pi : ℂ) * I)⁻¹ * (I * I_right) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_right by
            push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]]; rfl
      rw [hlhs, mul_add, ← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hmul
      linear_combination hmul
    have hleft := norm_integral_smoothedFn_vert_le hu hH
      (by rwa [abs_neg, abs_of_pos hR_pos]) (Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith))
    rw [neg_sq] at hleft
    rw [hsplit]
    exact norm_two_pi_I_inv_horiz_vert hH hR_pos
      (norm_integral_smoothedFn_horiz_le hu hH (by linarith) (abs_of_pos hH)
        fun _ hσ ↦ Real.rpow_le_rpow_of_exponent_le hu1 hσ.2)
      (norm_integral_smoothedFn_horiz_le hu hH (by linarith) (by rw [abs_neg, abs_of_pos hH])
        fun _ hσ ↦ Real.rpow_le_rpow_of_exponent_le hu1 hσ.2) hleft
  · rw [max_eq_left (Real.log_neg hu hu1).le, Complex.ofReal_zero, sub_zero]
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend_tail ?_
    filter_upwards [eventually_ge_atTop (max (c + 1) 1)] with R hR
    have hcR : c ≤ R := le_trans (by linarith) (le_trans (le_max_left (c + 1) 1) hR)
    have hR1 : 1 ≤ R := le_trans (le_max_right (c + 1) 1) hR
    have hR_pos : 0 < R := by linarith
    have hcauchy :
        ((∫ σ in c..R, smoothedFn u ((σ : ℂ) + (-H : ℝ) * I)) -
            ∫ σ in c..R, smoothedFn u ((σ : ℂ) + (H : ℝ) * I)) +
          I * (∫ y in (-H)..H, smoothedFn u ((R : ℂ) + (y : ℂ) * I)) -
          I * (∫ y in (-H)..H, smoothedFn u ((c : ℂ) + (y : ℂ) * I)) = 0 := by
      have hdiff : DifferentiableOn ℂ (smoothedFn u) (Set.uIcc (c : ℝ) R ×ℂ Set.uIcc (-H) H) :=
        (differentiableOn_smoothedFn hu).mono fun w hw ↦ by
          have hre := hw.1; rw [Set.uIcc_of_le hcR] at hre
          exact Complex.ne_zero_of_re_pos (lt_of_lt_of_le hc hre.1)
      simpa [smul_eq_mul] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (smoothedFn u) ⟨c, -H⟩ ⟨R, H⟩ (by simpa using hdiff)
    set I_bot := ∫ σ in c..R, smoothedFn u ((σ : ℂ) + (-H : ℝ) * I)
    set I_top := ∫ σ in c..R, smoothedFn u ((σ : ℂ) + (H : ℂ) * I)
    set I_right := ∫ y in (-H)..H, smoothedFn u ((R : ℂ) + (y : ℂ) * I)
    set I_left := ∫ y in (-H)..H, smoothedFn u ((c : ℂ) + (y : ℂ) * I)
    have hsplit : smoothedPerronKernel u c H =
        (2 * (Real.pi : ℂ) * I)⁻¹ * (I_bot - I_top + I * I_right) := by
      have hI_left : I * I_left = I_bot - I_top + I * I_right := by linear_combination -hcauchy
      have hmul := congrArg (fun v ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * v) hI_left
      have hlhs : (2 * (Real.pi : ℂ) * I)⁻¹ * (I * I_left) = smoothedPerronKernel u c H := by
        rw [smoothedPerronKernel_def,
          show (2 * (Real.pi : ℂ) * I)⁻¹ * (I * I_left) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * I_left by
            push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]]; rfl
      rwa [hlhs] at hmul
    rw [hsplit]
    exact norm_two_pi_I_inv_horiz_vert hH hR_pos
      (norm_integral_smoothedFn_horiz_le hu hH hcR (by rw [abs_neg, abs_of_pos hH])
        fun _ hσ ↦ Real.rpow_le_rpow_of_exponent_ge hu hu1.le hσ.1)
      (norm_integral_smoothedFn_horiz_le hu hH hcR (abs_of_pos hH)
        fun _ hσ ↦ Real.rpow_le_rpow_of_exponent_ge hu hu1.le hσ.1)
      (norm_integral_smoothedFn_vert_le hu hH (by rw [abs_of_pos hR_pos]; exact hR1)
        (Real.rpow_le_one hu.le hu1.le hR_pos.le))

/-! ### Section 2: Trivial zeros and left-half-plane `logDeriv riemannZeta` bounds -/

/-- Every negative even integer `-(2 * n)` (`1 ≤ n`) is a simple zero of `riemannZeta`. -/
theorem meromorphicOrderAt_riemannZeta_neg_two_mul {n : ℕ} (hn : 1 ≤ n) :
    meromorphicOrderAt riemannZeta (-(2 * (n : ℂ))) = (1 : ℤ) := by
  set w₀ : ℂ := 1 + 2 * (n : ℂ)
  have hw₀_re : 3 ≤ w₀.re := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [w₀, add_re, one_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im,
      mul_zero, sub_zero]; linarith
  have hw₀_gt1 : 1 < w₀.re := by linarith
  let A : ℂ → ℂ := fun w ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w * riemannZeta w
  let B : ℂ → ℂ := fun w ↦ Complex.cos ((Real.pi : ℂ) * w / 2)
  have hgerm : (fun w ↦ riemannZeta (1 - w)) =ᶠ[𝓝 w₀] fun w ↦ A w * B w := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw₀_gt1]
      with w (hw : 1 < w.re)
    have hnot_neg : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h ↦ by
      have hre := congrArg Complex.re h; simp only [neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hfe := riemannZeta_one_sub hnot_neg fun h ↦ by rw [h, one_re] at hw; linarith
    dsimp only [A, B]; linear_combination hfe
  have h2pi : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hA_an : AnalyticAt ℂ A w₀ := by
    have hp := (differentiable_id (𝕜 := ℂ)).neg.const_cpow (Or.inl h2pi)
    have hG : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := fun w hw ↦
      (Complex.differentiableAt_Gamma w fun m hm ↦ by
        have hre := congrArg Complex.re hm; simp only [neg_re, natCast_re] at hre
        have hw' : 0 < w.re := hw
        linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
    have hG_an := hG.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by change 0 < w₀.re; linarith))
    exact ((analyticAt_const.mul (hp.analyticAt w₀)).mul hG_an).mul
      (analyticOn_riemannZeta w₀ fun h ↦ by rw [h, one_re] at hw₀_gt1; linarith)
  have hA_ne : A w₀ ≠ 0 := by
    have hpow : (2 * (Real.pi : ℂ)) ^ (-w₀) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h2pi]; exact Complex.exp_ne_zero _
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow)
      (Complex.Gamma_ne_zero_of_re_pos (by linarith)))
      (riemannZeta_ne_zero_of_one_le_re (by linarith))
  have hB_an : AnalyticAt ℂ B w₀ :=
    (Complex.differentiable_cos.comp
      (((differentiable_id (𝕜 := ℂ)).const_mul (Real.pi : ℂ)).div_const 2)).analyticAt w₀
  have hB_zero : B w₀ = 0 := by
    rw [show B w₀ = Complex.cos ((Real.pi : ℂ) * w₀ / 2) from rfl, Complex.cos_eq_zero_iff]
    exact ⟨(n : ℤ), by dsimp only [w₀]; push_cast; ring⟩
  have hB_deriv : deriv B w₀ ≠ 0 := by
    have harg : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * w / 2) ((Real.pi : ℂ) / 2) w₀ := by
      simpa using ((hasDerivAt_id w₀).const_mul (Real.pi : ℂ)).div_const 2
    rw [show B = Complex.cos ∘ fun w ↦ (Real.pi : ℂ) * w / 2 from rfl,
      ((Complex.hasDerivAt_cos _).comp w₀ harg).deriv]
    have hsin_sq : Complex.sin ((Real.pi : ℂ) * w₀ / 2) ^ 2 = 1 := by
      have h1 := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * w₀ / 2)
      have hc : Complex.cos ((Real.pi : ℂ) * w₀ / 2) = 0 := hB_zero
      rwa [hc, zero_pow two_ne_zero, add_zero] at h1
    exact mul_ne_zero (neg_ne_zero.mpr fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hsin_sq; exact zero_ne_one hsin_sq)
      (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero)
  have hcomp := meromorphicOrderAt_comp_of_deriv_ne_zero (f := riemannZeta)
    (g := fun w : ℂ ↦ 1 - w) (x := w₀) (by fun_prop) (by simp)
  rw [show 1 - w₀ = -(2 * (n : ℂ)) by dsimp only [w₀]; ring] at hcomp
  rw [← hcomp]
  change meromorphicOrderAt (fun w ↦ riemannZeta (1 - w)) w₀ = (1 : ℤ)
  rw [meromorphicOrderAt_congr (hgerm.filter_mono nhdsWithin_le_nhds)]
  change meromorphicOrderAt (A * B) w₀ = (1 : ℤ)
  rw [meromorphicOrderAt_mul hA_an.meromorphicAt hB_an.meromorphicAt,
    hA_an.meromorphicOrderAt_eq, hA_an.analyticOrderAt_eq_zero.mpr hA_ne,
    hB_an.meromorphicOrderAt_eq,
    hB_an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hB_zero hB_deriv]
  rfl

private lemma norm_logDeriv_riemannZeta_le_of_three_halves_le_re {s : ℂ}
    (hs : (3 / 2 : ℝ) ≤ s.re) :
    ‖logDeriv riemannZeta s‖ ≤ (-logDeriv riemannZeta (3 / 2 : ℂ)).re := by
  have hs1 : 1 < s.re := by linarith
  have h32 : (1 : ℝ) < (3 / 2 : ℂ).re := by norm_num
  have hL_s : -logDeriv riemannZeta s = LSeries (↗ArithmeticFunction.vonMangoldt) s := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1, logDeriv_apply,
      neg_div]
  have hL_32 : -logDeriv riemannZeta (3 / 2 : ℂ) =
      LSeries (↗ArithmeticFunction.vonMangoldt) (3 / 2 : ℂ) := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h32, logDeriv_apply,
      neg_div]
  have hsum_s := ArithmeticFunction.LSeriesSummable_vonMangoldt hs1
  have hsum_32 := ArithmeticFunction.LSeriesSummable_vonMangoldt h32
  have hre_32 : (LSeries (↗ArithmeticFunction.vonMangoldt) (3 / 2 : ℂ)).re =
      ∑' n : ℕ, (LSeries.term (↗ArithmeticFunction.vonMangoldt) (3 / 2 : ℂ) n).re := by
    rw [LSeries, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum_32]; rfl
  rw [← norm_neg, hL_s, hL_32, hre_32]
  refine (norm_tsum_le_tsum_norm hsum_s.norm).trans
    (hsum_s.norm.tsum_le_tsum (fun n ↦ ?_) (Complex.reCLM.summable hsum_32))
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have hpow : ((n : ℂ) ^ (3 / 2 : ℂ)) = (((n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    rw [show ((ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ (3 / 2 : ℂ)).re =
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ) by
      rw [hpow, ← Complex.ofReal_div, Complex.ofReal_re]]
    exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 hs)

private lemma logDeriv_riemannZeta_of_re_le_neg_half {z : ℂ}
    (hz : z.re ≤ -1 / 2) (hcos : Complex.cos ((Real.pi : ℂ) * (1 - z) / 2) ≠ 0) :
    logDeriv riemannZeta z =
      -logDeriv riemannZeta (1 - z) + Complex.log (2 * (Real.pi : ℂ)) -
        Complex.digamma (1 - z) +
          (Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * (1 - z) / 2) := by
  set s : ℂ := 1 - z
  have hs_re : 3 / 2 ≤ s.re := by simp [s]; linarith
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs_re; linarith
  have h1s_eq : 1 - s = z := by simp [s]
  have h1s_ne1 : 1 - s ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; rw [h1s_eq, one_re] at this; linarith
  have hnot_neg : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m h ↦ by
    have hre := congrArg Complex.re h; simp only [neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2pi : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow_ne : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h2pi]; exact Complex.exp_ne_zero _
  have hG_ne := Complex.Gamma_ne_zero_of_re_pos (by linarith : 0 < s.re)
  have hζs := riemannZeta_ne_zero_of_one_le_re (by linarith : 1 ≤ s.re)
  have hfe : (riemannZeta ∘ (1 - ·)) =ᶠ[𝓝 s]
      fun w ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w *
        Complex.cos ((Real.pi : ℂ) * w / 2) * riemannZeta w := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by change 1 < s.re; linarith)] with w (hw : 1 < w.re)
    have hwn : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h ↦ by
      have hre := congrArg Complex.re h; simp only [neg_re, natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact riemannZeta_one_sub hwn fun h ↦ by rw [h, one_re] at hw; linarith
  have hlog := (logDeriv_congr_nhds hfe).eq_of_nhds
  have harg : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * w / 2) ((Real.pi : ℂ) / 2) s := by
    simpa using ((hasDerivAt_id s).const_mul (Real.pi : ℂ)).div_const 2
  have hpow_diff : DifferentiableAt ℂ (fun w : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-w)) s :=
    (hasDerivAt_neg' s).differentiableAt.const_cpow (Or.inl h2pi)
  have hG_diff := Complex.differentiableAt_Gamma s hnot_neg
  have hcos_diff : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.cos ((Real.pi : ℂ) * w / 2)) s := by
    fun_prop
  rw [logDeriv_comp (differentiableAt_riemannZeta h1s_ne1) (by fun_prop),
    logDeriv_fun_mul (f := fun w ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w *
        Complex.cos ((Real.pi : ℂ) * w / 2)) (g := riemannZeta) s
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpow_ne) hG_ne) hcos) hζs
      ((((differentiableAt_const (2 : ℂ)).mul hpow_diff).mul hG_diff).mul hcos_diff)
      (differentiableAt_riemannZeta hs1),
    logDeriv_fun_mul (f := fun w ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w)
      (g := fun w ↦ Complex.cos ((Real.pi : ℂ) * w / 2)) s
      (mul_ne_zero (mul_ne_zero two_ne_zero hpow_ne) hG_ne) hcos
      (((differentiableAt_const (2 : ℂ)).mul hpow_diff).mul hG_diff) hcos_diff,
    logDeriv_fun_mul (f := fun w ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-w)) (g := Complex.Gamma) s
      (mul_ne_zero two_ne_zero hpow_ne) hG_ne
      ((differentiableAt_const (2 : ℂ)).mul hpow_diff) hG_diff,
    logDeriv_fun_comp (Complex.hasDerivAt_cos _).differentiableAt harg.differentiableAt,
    ← Complex.digamma_def] at hlog
  have hlhs : logDeriv riemannZeta (1 - s) * deriv (1 - ·) s = -logDeriv riemannZeta z := by
    have hd : deriv (fun w : ℂ ↦ 1 - w) s = -1 := by
      simp
    rw [h1s_eq, hd, mul_neg_one]
  have hlog2pi : logDeriv (fun w : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-w)) s =
      -Complex.log (2 * (Real.pi : ℂ)) := by
    have hd := ((hasDerivAt_neg' s).const_cpow (Or.inl h2pi)).const_mul (2 : ℂ)
    rw [logDeriv_apply, hd.deriv]; field_simp [hpow_ne]
  have hcos_ld : logDeriv Complex.cos ((Real.pi : ℂ) * s / 2) *
      deriv (fun w : ℂ ↦ (Real.pi : ℂ) * w / 2) s =
      -((Real.pi : ℂ) / 2) * Complex.tan ((Real.pi : ℂ) * s / 2) := by
    rw [logDeriv_apply, (Complex.hasDerivAt_cos _).deriv, harg.deriv, Complex.tan_eq_sin_div_cos]
    ring
  rw [hlhs, hlog2pi, hcos_ld] at hlog
  linear_combination -hlog

private lemma sq_norm_sin_add_mul_I (a b : ℝ) :
    ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  have hsin : Complex.sin ((a : ℂ) + (b : ℂ) * I) =
      ((Real.sin a * Real.cosh b : ℝ) : ℂ) + ((Real.cos a * Real.sinh b : ℝ) : ℂ) * I := by
    rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I]
    simp only [Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_cosh, Complex.ofReal_sinh,
      Complex.ofReal_mul]; ring
  rw [hsin, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  nlinarith [Real.cosh_sq_sub_sinh_sq b, Real.sin_sq_add_cos_sq a]

private lemma sq_norm_cos_add_mul_I (a b : ℝ) :
    ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 = Real.cos a ^ 2 + Real.sinh b ^ 2 := by
  have hcos : Complex.cos ((a : ℂ) + (b : ℂ) * I) =
      ((Real.cos a * Real.cosh b : ℝ) : ℂ) - ((Real.sin a * Real.sinh b : ℝ) : ℂ) * I := by
    rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I]
    simp only [Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_cosh, Complex.ofReal_sinh,
      Complex.ofReal_mul]; ring
  rw [hcos, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im, Complex.mul_im,
    zero_sub]
  nlinarith [Real.cosh_sq_sub_sinh_sq b, Real.sin_sq_add_cos_sq a]

private lemma norm_tan_add_mul_I_le_two {a b : ℝ} (hb : Real.pi / 2 ≤ |b|) :
    Complex.cos ((a : ℂ) + (b : ℂ) * I) ≠ 0 ∧ ‖Complex.tan ((a : ℂ) + (b : ℂ) * I)‖ ≤ 2 := by
  have hsinh_pi2 : 1 < Real.sinh (Real.pi / 2) := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (2.7 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
    have he3 : (16 : ℝ) < Real.exp 1 ^ 3 := by nlinarith
    have h3 : (4 : ℝ) ^ 2 < Real.exp (3 / 2 : ℝ) ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num
      rwa [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_natCast_mul]; norm_num]
    have hexp_pos : 0 < Real.exp (3 / 2 : ℝ) := Real.exp_pos _
    have hexp_gt : 4 < Real.exp (Real.pi / 2) :=
      (by nlinarith : (4 : ℝ) < Real.exp (3 / 2 : ℝ)).trans_le
        (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three]))
    have hexp_neg : Real.exp (-(Real.pi / 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    rw [Real.sinh_eq]; linarith
  have hsinh_abs : 1 ≤ Real.sinh b ^ 2 := by
    have h1 := lt_of_lt_of_le hsinh_pi2 (Real.sinh_strictMono.monotone hb)
    have h2 : |Real.sinh b| = Real.sinh |b| := by
      rcases le_total 0 b with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
      · rw [abs_of_nonpos h, Real.sinh_neg, abs_of_nonpos (by
          have := Real.sinh_nonneg_iff.mpr (neg_nonneg.mpr h)
          rw [Real.sinh_neg] at this; linarith)]
    nlinarith [sq_abs (Real.sinh b)]
  have hcos_sq : 1 ≤ ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 := by
    rw [sq_norm_cos_add_mul_I]; linarith [sq_nonneg (Real.cos a)]
  have hcos_ne : Complex.cos ((a : ℂ) + (b : ℂ) * I) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, sq, mul_zero] at hcos_sq; linarith
  refine ⟨hcos_ne, ?_⟩
  rw [Complex.tan_eq_sin_div_cos, norm_div, div_le_iff₀ (norm_pos_iff.mpr hcos_ne)]
  have hsin_sq : ‖Complex.sin ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 ≤
      4 * ‖Complex.cos ((a : ℂ) + (b : ℂ) * I)‖ ^ 2 := by
    rw [sq_norm_sin_add_mul_I, sq_norm_cos_add_mul_I]
    nlinarith [Real.sin_sq_add_cos_sq a, sq_nonneg (Real.cos a)]
  nlinarith [norm_nonneg (Complex.sin ((a : ℂ) + (b : ℂ) * I)),
    norm_nonneg (Complex.cos ((a : ℂ) + (b : ℂ) * I))]

private lemma norm_tan_nat_mul_pi_add_mul_I_le_one (k : ℕ) (b : ℝ) :
    Complex.cos (((Real.pi * k : ℝ) : ℂ) + (b : ℂ) * I) ≠ 0 ∧
      ‖Complex.tan (((Real.pi * k : ℝ) : ℂ) + (b : ℂ) * I)‖ ≤ 1 := by
  have hsin_k : Real.sin (Real.pi * k) = 0 := by rw [mul_comm]; exact Real.sin_nat_mul_pi k
  have hcos_k : Real.cos (Real.pi * k) ^ 2 = 1 := by
    have h := Real.sin_sq_add_cos_sq (Real.pi * k); rw [hsin_k] at h; linarith
  have hcos_sq : ‖Complex.cos (((Real.pi * k : ℝ) : ℂ) + (b : ℂ) * I)‖ ^ 2 =
      1 + Real.sinh b ^ 2 := by rw [sq_norm_cos_add_mul_I, hcos_k]
  have hsin_sq : ‖Complex.sin (((Real.pi * k : ℝ) : ℂ) + (b : ℂ) * I)‖ ^ 2 =
      Real.sinh b ^ 2 := by rw [sq_norm_sin_add_mul_I, hsin_k]; ring
  have hcos_pos : 0 < ‖Complex.cos (((Real.pi * k : ℝ) : ℂ) + (b : ℂ) * I)‖ := by
    nlinarith [sq_nonneg (Real.sinh b),
      norm_nonneg (Complex.cos (((Real.pi * k : ℝ) : ℂ) + (b : ℂ) * I))]
  refine ⟨norm_pos_iff.mp hcos_pos, ?_⟩
  rw [Complex.tan_eq_sin_div_cos, norm_div, div_le_one hcos_pos]
  nlinarith [norm_nonneg (Complex.sin (((Real.pi * k : ℝ) : ℂ) + (b : ℂ) * I))]

private lemma norm_logDeriv_riemannZeta_left_aux {M : ℕ} (hM : 1 ≤ M) {z : ℂ}
    (hz_lo : -(2 * (M : ℝ) + 1) ≤ z.re) (hz_hi : z.re ≤ -1 / 2)
    (hcos : Complex.cos ((Real.pi : ℂ) * (1 - z) / 2) ≠ 0)
    (htan : ‖Complex.tan ((Real.pi : ℂ) * (1 - z) / 2)‖ ≤ 2) :
    ‖logDeriv riemannZeta z‖ ≤
      ((-logDeriv riemannZeta (3 / 2 : ℂ)).re +
        ‖Complex.log (2 * (Real.pi : ℂ))‖ + 5 + 2 * Real.pi) *
        Real.log (|z.im| + (2 * (M : ℝ) + 4)) := by
  set s : ℂ := 1 - z
  have hs_re_lo : 3 / 2 ≤ s.re := by simp [s]; linarith
  have hs_re_hi : s.re ≤ 2 * (M : ℝ) + 2 := by simp [s]; linarith
  have hs_norm_lo : 3 / 2 ≤ ‖s‖ := hs_re_lo.trans (Complex.re_le_norm s)
  have hs_norm_hi : ‖s‖ ≤ |z.im| + (2 * (M : ℝ) + 4) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im s
    have him : |s.im| = |z.im| := by simp [s]
    rw [abs_of_nonneg (by linarith), him] at h1; linarith
  have hdig : ‖Complex.digamma s‖ ≤ Real.log (|z.im| + (2 * (M : ℝ) + 4)) + Real.pi / 2 + 4 := by
    have harg : |s.arg| ≤ Real.pi - Real.pi / 2 := by
      rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Complex.abs_arg_le_pi_div_two_iff]
      linarith
    have hsec := @Complex.norm_digamma_sub_log_le_of_abs_arg_le s (Real.pi / 2)
      (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) harg
    rw [Real.cos_pi_div_two] at hsec
    have hsec' : ‖Complex.digamma s - Complex.log s‖ ≤ 4 :=
      hsec.trans (by rw [show (1 + 4 / (1 - (0 : ℝ)) ^ 2) / ‖s‖ = 5 / ‖s‖ by norm_num,
        div_le_iff₀ (by linarith)]; linarith)
    have hlog_s : ‖Complex.log s‖ ≤ Real.log (|z.im| + (2 * (M : ℝ) + 4)) + Real.pi / 2 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log s)
      rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg (by linarith))] at h1
      have hlog_le := Real.log_le_log (by linarith) hs_norm_hi
      have harg2 := Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith : 0 ≤ s.re)
      linarith
    calc ‖Complex.digamma s‖ = ‖(Complex.digamma s - Complex.log s) + Complex.log s‖ := by ring_nf
      _ ≤ ‖Complex.digamma s - Complex.log s‖ + ‖Complex.log s‖ := norm_add_le _ _
      _ ≤ Real.log (|z.im| + (2 * (M : ℝ) + 4)) + Real.pi / 2 + 4 := by linarith
  have hlog_ge1 : 1 ≤ Real.log (|z.im| + (2 * (M : ℝ) + 4)) := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (|z.im| + (2 * (M : ℝ) + 4)) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, abs_nonneg z.im])
  have hld := norm_logDeriv_riemannZeta_le_of_three_halves_le_re hs_re_lo
  have h32_nn : 0 ≤ (-logDeriv riemannZeta (3 / 2 : ℂ)).re := le_trans (norm_nonneg _) hld
  rw [logDeriv_riemannZeta_of_re_le_neg_half hz_hi hcos]
  have htri : ‖-logDeriv riemannZeta s + Complex.log (2 * (Real.pi : ℂ)) -
        Complex.digamma s + (Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * s / 2)‖ ≤
      ‖logDeriv riemannZeta s‖ + ‖Complex.log (2 * (Real.pi : ℂ))‖ +
        ‖Complex.digamma s‖ + Real.pi / 2 * ‖Complex.tan ((Real.pi : ℂ) * s / 2)‖ := by
    have h1 := norm_add_le (-logDeriv riemannZeta s + Complex.log (2 * (Real.pi : ℂ)) -
      Complex.digamma s) ((Real.pi : ℂ) / 2 * Complex.tan ((Real.pi : ℂ) * s / 2))
    have h2 := norm_sub_le (-logDeriv riemannZeta s + Complex.log (2 * (Real.pi : ℂ)))
      (Complex.digamma s)
    have h3 := norm_add_le (-logDeriv riemannZeta s) (Complex.log (2 * (Real.pi : ℂ)))
    rw [norm_neg] at h3
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos] at h1
    linarith
  have hnn : 0 ≤ (-logDeriv riemannZeta (3 / 2 : ℂ)).re +
      ‖Complex.log (2 * (Real.pi : ℂ))‖ + 4 + 3 * Real.pi / 2 := by positivity
  have hconst : (-logDeriv riemannZeta (3 / 2 : ℂ)).re + ‖Complex.log (2 * (Real.pi : ℂ))‖ +
      4 + Real.pi / 2 + Real.pi / 2 * 2 ≤
      ((-logDeriv riemannZeta (3 / 2 : ℂ)).re +
        ‖Complex.log (2 * (Real.pi : ℂ))‖ + 4 + 3 * Real.pi / 2) *
        Real.log (|z.im| + (2 * (M : ℝ) + 4)) := by nlinarith
  have hpi_le : 3 * Real.pi / 2 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hlog_pos : 0 ≤ Real.log (|z.im| + (2 * (M : ℝ) + 4)) := by linarith
  calc ‖_‖ ≤ ‖logDeriv riemannZeta s‖ + ‖Complex.log (2 * (Real.pi : ℂ))‖ +
          ‖Complex.digamma s‖ + Real.pi / 2 * ‖Complex.tan ((Real.pi : ℂ) * s / 2)‖ := htri
    _ ≤ (-logDeriv riemannZeta (3 / 2 : ℂ)).re + ‖Complex.log (2 * (Real.pi : ℂ))‖ +
          (Real.log (|z.im| + (2 * (M : ℝ) + 4)) + Real.pi / 2 + 4) + Real.pi / 2 * 2 := by gcongr
    _ ≤ ((-logDeriv riemannZeta (3 / 2 : ℂ)).re +
          ‖Complex.log (2 * (Real.pi : ℂ))‖ + 5 + 2 * Real.pi) *
          Real.log (|z.im| + (2 * (M : ℝ) + 4)) := by nlinarith

/-- Uniform logarithmic bound on `logDeriv riemannZeta` along vertical lines
`Re z = -(2 * M + 1)` (`1 ≤ M`). -/
theorem norm_logDeriv_riemannZeta_neg_odd_le :
    ∃ C > 0, ∀ M : ℕ, 1 ≤ M → ∀ y : ℝ,
      ‖logDeriv riemannZeta (-(2 * (M : ℂ) + 1) + (y : ℂ) * I)‖ ≤
        C * Real.log (|y| + (2 * (M : ℝ) + 4)) := by
  refine ⟨(-logDeriv riemannZeta (3 / 2 : ℂ)).re +
      ‖Complex.log (2 * (Real.pi : ℂ))‖ + 5 + 2 * Real.pi, by
      have h0 := le_trans (norm_nonneg _)
        (norm_logDeriv_riemannZeta_le_of_three_halves_le_re (s := (3 / 2 : ℂ)) (by simp))
      positivity, fun M hM y ↦ ?_⟩
  set z : ℂ := -(2 * (M : ℂ) + 1) + (y : ℂ) * I
  have harg_eq : (Real.pi : ℂ) * (1 - z) / 2 =
      ((Real.pi * (M + 1 : ℕ) : ℝ) : ℂ) + ((-Real.pi * y / 2 : ℝ) : ℂ) * I := by
    simp only [z]; push_cast; ring
  obtain ⟨hcos, htan⟩ := norm_tan_nat_mul_pi_add_mul_I_le_one (M + 1) (-Real.pi * y / 2)
  rw [← harg_eq] at hcos htan
  have : (1 : ℝ) ≤ M := by exact_mod_cast hM
  simpa only [show z.im = y by simp [z]] using norm_logDeriv_riemannZeta_left_aux hM
    (by simp [z]) (by simp [z]; linarith) hcos (htan.trans (by norm_num))

/-- Uniform logarithmic bound on `logDeriv riemannZeta` on left horizontal segments
`-(2 * M + 1) ≤ z.re ≤ -1 / 2` with `1 ≤ |z.im|` (`1 ≤ M`). -/
theorem norm_logDeriv_riemannZeta_horizontal_left_le :
    ∃ C > 0, ∀ M : ℕ, 1 ≤ M → ∀ z : ℂ,
      -(2 * (M : ℝ) + 1) ≤ z.re → z.re ≤ -1 / 2 → 1 ≤ |z.im| →
      ‖logDeriv riemannZeta z‖ ≤ C * Real.log (|z.im| + (2 * (M : ℝ) + 4)) := by
  refine ⟨(-logDeriv riemannZeta (3 / 2 : ℂ)).re +
      ‖Complex.log (2 * (Real.pi : ℂ))‖ + 5 + 2 * Real.pi, by
      have h0 := le_trans (norm_nonneg _)
        (norm_logDeriv_riemannZeta_le_of_three_halves_le_re (s := (3 / 2 : ℂ)) (by simp))
      positivity, fun M hM z hz_lo hz_hi him ↦ ?_⟩
  have harg_eq : (Real.pi : ℂ) * (1 - z) / 2 =
      ((Real.pi * (1 - z.re) / 2 : ℝ) : ℂ) + ((-Real.pi * z.im / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext
    · simp
    · simp
  have hb : Real.pi / 2 ≤ |-Real.pi * z.im / 2| := by
    rw [show -Real.pi * z.im / 2 = -(Real.pi / 2) * z.im by ring, abs_mul, abs_neg,
      abs_of_pos (half_pos Real.pi_pos)]
    exact le_mul_of_one_le_right (half_pos Real.pi_pos).le him
  obtain ⟨hcos, htan⟩ := norm_tan_add_mul_I_le_two (a := Real.pi * (1 - z.re) / 2) hb
  rw [← harg_eq] at hcos htan
  exact norm_logDeriv_riemannZeta_left_aux hM hz_lo hz_hi hcos htan

/-! ### Section 3: Conditional RH vertical bound on `Re z ≥ 3 / 4` -/

/-- Under `RiemannHypothesis`, `‖logDeriv riemannZeta z‖ ≤ C * Real.log (|z.im| + 2)`
uniformly for `3 / 4 ≤ z.re` and `2 ≤ |z.im|`. -/
theorem exists_norm_logDeriv_riemannZeta_le_of_re_ge_three_fourths_of_rh
    (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ z : ℂ, (3 / 4 : ℝ) ≤ z.re → 2 ≤ |z.im| →
      ‖logDeriv riemannZeta z‖ ≤ C * Real.log (|z.im| + 2) := by
  obtain ⟨C₁, hC₁, hpf⟩ := exists_norm_logDeriv_riemannZeta_sub_sum_le
  obtain ⟨C₂, hC₂, hcnt⟩ := exists_sum_zetaZeroOrder_closedBall_le
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set C_two : ℝ := max 0 (-logDeriv riemannZeta 2).re
  set C_tot : ℝ := max (C_two / Real.log 4 + 1) (C₁ + 4 * C₂ + 1 / Real.log 4)
  refine ⟨C_tot, by positivity, fun z hz_re hz_im ↦ ?_⟩
  have hlog_ge : Real.log 4 ≤ Real.log (|z.im| + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hlog_pos : 0 < Real.log (|z.im| + 2) := hlog4.trans_le hlog_ge
  by_cases hz2 : 2 ≤ z.re
  · have h2 := norm_neg_logDeriv_riemannZeta_le_of_two_le_re hz2; rw [norm_neg] at h2
    have hle_two : ‖logDeriv riemannZeta z‖ ≤ C_two := h2.trans (le_max_right _ _)
    have h1 : (1 : ℝ) ≤ Real.log (|z.im| + 2) / Real.log 4 := (one_le_div hlog4).mpr hlog_ge
    have hC2_nn : 0 ≤ C_two := le_max_left _ _
    have hmul : C_two * 1 ≤ C_two * (Real.log (|z.im| + 2) / Real.log 4) :=
      mul_le_mul_of_nonneg_left h1 hC2_nn
    have hC_ge : C_two / Real.log 4 ≤ C_tot := le_trans (by linarith) (le_max_left _ _)
    have h_rw : C_two * (Real.log (|z.im| + 2) / Real.log 4) =
        (C_two / Real.log 4) * Real.log (|z.im| + 2) := by ring
    calc ‖logDeriv riemannZeta z‖ ≤ C_two := hle_two
      _ ≤ (C_two / Real.log 4) * Real.log (|z.im| + 2) := by linarith
      _ ≤ C_tot * Real.log (|z.im| + 2) := mul_le_mul_of_nonneg_right hC_ge hlog_pos.le
  · push Not at hz2
    set c : ℂ := (2 : ℂ) + (z.im : ℂ) * I
    have hz_ball : z ∈ closedBall c 3 := by
      rw [mem_closedBall, dist_eq_norm,
        show z - c = ((z.re - 2 : ℝ) : ℂ) by apply Complex.ext <;> simp [c],
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hz1 : z ≠ 1 := fun h ↦ by rw [h, one_im, abs_zero] at hz_im; linarith
    have hζz : riemannZeta z ≠ 0 := by
      rcases le_or_gt 1 z.re with h1 | h1
      · exact riemannZeta_ne_zero_of_one_le_re h1
      · intro h0
        have hnot_triv : ¬∃ n : ℕ, z = -2 * (n + 1) := by
          rintro ⟨n, hn⟩; have hre := congrArg Complex.re hn; simp at hre
          linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [hRH z h0 hnot_triv hz1]
    have hpf_z := hpf z.im z hz_ball hz1 hζz
    have hinv_le : ‖(z - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]; refine inv_le_one_of_one_le₀ ?_
      calc (1 : ℝ) ≤ 2 := by norm_num
        _ ≤ |z.im| := hz_im
        _ = |(z - 1).im| := by simp
        _ ≤ ‖z - 1‖ := Complex.abs_im_le_norm _
    have hsum_le : ‖∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (z - ρ)‖ ≤
        4 * C₂ * Real.log (|z.im| + 2) := by
      calc ‖∑ ρ ∈ zetaZerosInClosedBall c 4, _‖
          ≤ ∑ ρ ∈ zetaZerosInClosedBall c 4, ‖(zetaZeroOrder ρ : ℂ) / (z - ρ)‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ zetaZerosInClosedBall c 4, 4 * (zetaZeroOrder ρ : ℝ) := by
            refine Finset.sum_le_sum fun ρ hρ ↦ ?_
            have hζ₁ : riemannZeta₁ ρ = 0 := (mem_zetaZerosInClosedBall.mp hρ).2
            have hdist : (1 / 4 : ℝ) ≤ ‖z - ρ‖ := by
              have hre_le := Complex.abs_re_le_norm (z - ρ); rw [sub_re] at hre_le
              rcases re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hζ₁ with hle | ⟨_, hlt1⟩
              · rw [abs_of_nonneg (by linarith)] at hre_le; linarith
              · have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hlt1; linarith
                have hnot_triv : ¬∃ n : ℕ, ρ = -2 * (n + 1) := by
                  rintro ⟨n, hn⟩; have hre := congrArg Complex.re hn; simp at hre
                  linarith [Nat.cast_nonneg (α := ℝ) n]
                have hρ_half := hRH ρ ((riemannZeta₁_eq_zero_iff hρ1).mp hζ₁) hnot_triv hρ1
                rw [abs_of_nonneg (by linarith)] at hre_le; linarith
            rw [norm_div, Complex.norm_natCast]
            calc (zetaZeroOrder ρ : ℝ) / ‖z - ρ‖ ≤ (zetaZeroOrder ρ : ℝ) / (1 / 4) :=
                  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hdist
              _ = 4 * (zetaZeroOrder ρ : ℝ) := by ring
        _ = 4 * ((∑ ρ ∈ zetaZerosInClosedBall c 4, zetaZeroOrder ρ : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]; push_cast; rfl
        _ ≤ 4 * (C₂ * Real.log (|z.im| + 2)) := by gcongr; exact hcnt z.im
        _ = 4 * C₂ * Real.log (|z.im| + 2) := by ring
    have h1_le : (1 : ℝ) ≤ (1 / Real.log 4) * Real.log (|z.im| + 2) := by
      rw [one_div_mul_eq_div, one_le_div hlog4]; exact hlog_ge
    have htri : logDeriv riemannZeta z =
        (logDeriv riemannZeta z + (z - 1)⁻¹ -
          ∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (z - ρ)) -
        (z - 1)⁻¹ + ∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (z - ρ) := by ring
    have hna := norm_add_le ((logDeriv riemannZeta z + (z - 1)⁻¹ -
        ∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (z - ρ)) - (z - 1)⁻¹)
      (∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (z - ρ))
    have hns := norm_sub_le (logDeriv riemannZeta z + (z - 1)⁻¹ -
        ∑ ρ ∈ zetaZerosInClosedBall c 4, (zetaZeroOrder ρ : ℂ) / (z - ρ)) (z - 1)⁻¹
    have hC_ge : C₁ + 4 * C₂ + 1 / Real.log 4 ≤ C_tot := le_max_right _ _
    have hbd1 : ‖logDeriv riemannZeta z‖ ≤ C₁ * Real.log (|z.im| + 2) + 1 +
        4 * C₂ * Real.log (|z.im| + 2) := by rw [htri]; linarith
    calc ‖logDeriv riemannZeta z‖
        ≤ (C₁ + 4 * C₂ + 1 / Real.log 4) * Real.log (|z.im| + 2) := by linarith
      _ ≤ C_tot * Real.log (|z.im| + 2) := mul_le_mul_of_nonneg_right hC_ge hlog_pos.le


/-- Non-vacuity witness for `norm_smoothedPerronKernel_sub_max_log_le` at `u = 2, c = 1, H = 10`
and `u = 1 / 2, c = 1, H = 10`. -/
theorem smoothedPerronKernel_nonvacuous :
    ‖smoothedPerronKernel 2 1 10 - (Real.log 2 : ℂ)‖ ≤ (1 / 5 : ℝ) ∧
      ‖smoothedPerronKernel (1 / 2) 1 10‖ ≤ (1 / 20 : ℝ) := by
  have h1 := norm_smoothedPerronKernel_sub_max_log_le (u := 2) (c := 1) (H := 10)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := norm_smoothedPerronKernel_sub_max_log_le (u := 1 / 2) (c := 1) (H := 10)
    (by norm_num) (by norm_num) (by norm_num)
  rw [max_eq_right (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)), Real.rpow_one] at h1
  rw [max_eq_left (Real.log_neg (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).le,
    Complex.ofReal_zero, sub_zero, Real.rpow_one] at h2
  exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩


end RiemannZeta
