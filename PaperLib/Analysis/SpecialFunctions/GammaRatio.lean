module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Sectorial Complex Gamma Ratio Asymptotics and Unit-Interval Gamma/Beta Integrals

This module develops two complementary analytic tools around Euler's complex Gamma function:

1. **Complex sectorial Tricomi–Erdélyi Gamma ratio asymptotics**: for any sector margin
   `0 < δ < π` and complex shift `α : ℂ`, integrating the second-order sectorial digamma bound
   `Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le` along the segment
   `u ↦ s + u * α` (`u ∈ [0, 1]`) via `TauCeti.logGamma` yields the 2-term logarithmic and
   multiplicative expansions
   `Γ(s + α) / (Γ(s) * s ^ α) = 1 + α * (α - 1) / (2 * s) + O(‖s‖⁻²)`,
   together with the 1-term expansion `1 + O(‖s‖⁻¹)`, modulus bound `O(‖s‖ ^ α.re)`, and the
   two-shift ratio corollaries for `Γ(s + α) / Γ(s + β)`.
2. **Unit-interval complex Mellin–logarithmic Gamma and Euler Beta integrals**: integrability and
   exact evaluation on `Set.Ioc (0 : ℝ) 1` of
   `∫ t in Set.Ioc 0 1, (t : ℂ) ^ (z - 1) * ((-Real.log t : ℝ) : ℂ) ^ (α - 1) = Γ(α) * z ^ (-α)`
   (`0 < z.re`, `0 < α.re`) and
   `∫ t in Set.Ioc 0 1, (t : ℂ) ^ (u - 1) * ((1 - t : ℝ) : ℂ) ^ (v - 1) = Γ(u) * Γ(v) / Γ(u + v)`
   (`0 < u.re`, `0 < v.re`), together with concrete evaluations and sharpness witnesses.

## Main declarations

* `Complex.exists_sector_add_unit_segment`: geometric sector-preservation lemma for the line
  segment `s + u * α` (`u ∈ [0, 1]`).
* `Complex.exists_norm_logGamma_add_sub_logGamma_sub_le`: uniform sectorial 2-term expansion of
  `TauCeti.logGamma (s + α) - TauCeti.logGamma s`.
* `Complex.exists_norm_Gamma_add_div_Gamma_mul_cpow_sub_one_sub_le`: Tricomi–Erdélyi 2-term
  sectorial expansion of `Γ(s + α) / (Γ(s) * s ^ α)`.
* `Complex.exists_norm_Gamma_add_div_Gamma_mul_cpow_sub_one_le`,
  `Complex.exists_norm_Gamma_add_div_Gamma_le`: 1-term sectorial expansion and modulus bound for
  `Γ(s + α) / Γ(s)`.
* `Complex.exists_norm_Gamma_add_div_Gamma_add_mul_cpow_sub_one_le`,
  `Complex.exists_norm_Gamma_add_div_Gamma_add_le`: shifted sectorial ratio expansion and modulus
  bound for `Γ(s + α) / Γ(s + β)`.
* `Complex.integrableOn_cpow_mul_neg_log_cpow_Ioc`,
  `Complex.integral_Ioc_cpow_mul_neg_log_cpow`: unit-interval complex Mellin–logarithmic Gamma
  integral.
* `Complex.integrableOn_cpow_mul_one_sub_cpow_Ioc`,
  `Complex.integral_Ioc_cpow_mul_one_sub_cpow`: unit-interval complex Euler Beta integral.
* `Complex.Gamma_add_one_div_Gamma_mul_cpow_one`,
  `Complex.Gamma_add_two_div_Gamma_mul_cpow_two`,
  `Complex.norm_Gamma_add_two_div_Gamma_mul_cpow_two_sub_one`,
  `Complex.integral_Ioc_cpow_mul_neg_log_cpow_one_one`,
  `Complex.integral_Ioc_cpow_mul_one_sub_cpow_one_one`: concrete witnesses and 1-term sharpness.

## References

* Zakaria Derbazi, *A Probabilistic Sign Rule for Quotients of Positive Series and Integral
  Transforms*, arXiv:2607.02511 (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace Complex

/-! ### Sectorial geometry and Tricomi–Erdélyi Gamma ratio asymptotics -/

section SectorialGammaRatio

private lemma abs_arg_one_add_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    |(1 + w).arg| ≤ Real.pi * ‖w‖ := by
  have hre : 0 < (1 + w).re := by
    have h := Complex.re_le_norm (-w)
    rw [norm_neg, neg_re] at h
    rw [add_re, one_re]; linarith
  have hnorm : 1 / 2 ≤ ‖1 + w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-w)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h; linarith
  rw [arg_of_re_nonneg hre.le]
  have him : |(1 + w).im / ‖1 + w‖| ≤ 2 * ‖w‖ := by
    rw [abs_div, abs_of_pos (by linarith : 0 < ‖1 + w‖), add_im, one_im, zero_add]
    calc |w.im| / ‖1 + w‖ ≤ ‖w‖ / (1 / 2) := by gcongr; exact abs_im_le_norm w
      _ = 2 * ‖w‖ := by ring
  set x := (1 + w).im / ‖1 + w‖
  have hx : |x| ≤ 1 := by linarith
  have hsin_eq : Real.sin |Real.arcsin x| = |x| := by
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg (Real.arcsin_nonneg.mpr hx0), abs_of_nonneg hx0,
        Real.sin_arcsin (abs_le.mp hx).1 (abs_le.mp hx).2]
    · rw [abs_of_nonpos (Real.arcsin_nonpos.mpr hx0), abs_of_nonpos hx0,
        Real.sin_neg, Real.sin_arcsin (abs_le.mp hx).1 (abs_le.mp hx).2]
  have hmul := Real.mul_le_sin (abs_nonneg _)
    (abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin x, Real.arcsin_le_pi_div_two x⟩)
  rw [hsin_eq] at hmul
  have hpi : 0 < Real.pi := Real.pi_pos
  calc |Real.arcsin x| = (Real.pi / 2) * (2 / Real.pi * |Real.arcsin x|) := by field_simp
    _ ≤ (Real.pi / 2) * |x| := by gcongr
    _ ≤ (Real.pi / 2) * (2 * ‖w‖) := by gcongr
    _ = Real.pi * ‖w‖ := by ring

/-- For `‖s‖ ≥ max 1 (max (2 * ‖α‖) (2 * π * ‖α‖ / δ))` and `u ∈ [0, 1]`, the relative
perturbation `w = u * α / s` satisfies `‖w‖ ≤ ‖α‖ / ‖s‖`, `‖w‖ ≤ 1 / 2`, `1 + w ≠ 0`, and
`|(1 + w).arg| ≤ δ / 2`. -/
private lemma unit_segment_ratio_bounds {δ : ℝ} (hδ : 0 < δ) {α s : ℂ} {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hs1 : 1 ≤ ‖s‖) (h2α : 2 * ‖α‖ ≤ ‖s‖)
    (hpiα : 2 * Real.pi * ‖α‖ / δ ≤ ‖s‖) :
    let w : ℂ := (u : ℂ) * α / s
    ‖w‖ ≤ ‖α‖ / ‖s‖ ∧ ‖w‖ ≤ 1 / 2 ∧ 1 + w ≠ 0 ∧ |(1 + w).arg| ≤ δ / 2 := by
  intro w
  have hs_pos : 0 < ‖s‖ := by linarith
  have hw_norm : ‖w‖ ≤ ‖α‖ / ‖s‖ := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
    exact div_le_div_of_nonneg_right (by nlinarith [hu.2, norm_nonneg α]) hs_pos.le
  have hw_half : ‖w‖ ≤ 1 / 2 := hw_norm.trans ((div_le_div_iff₀ hs_pos two_pos).mpr (by linarith))
  have h1w_ne : 1 + w ≠ 0 := fun h0 ↦ by
    have : ‖w‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    linarith
  have hw_arg : |(1 + w).arg| ≤ δ / 2 := by
    have h2 : Real.pi * ‖α‖ / ‖s‖ ≤ δ / 2 := by
      rw [div_le_div_iff₀ hs_pos two_pos]
      have h3 : 2 * Real.pi * ‖α‖ ≤ ‖s‖ * δ := (div_le_iff₀ hδ).mp hpiα
      linarith
    calc |(1 + w).arg| ≤ Real.pi * ‖w‖ := abs_arg_one_add_le hw_half
      _ ≤ Real.pi * (‖α‖ / ‖s‖) := by gcongr
      _ = Real.pi * ‖α‖ / ‖s‖ := by ring
      _ ≤ δ / 2 := h2
  exact ⟨hw_norm, hw_half, h1w_ne, hw_arg⟩

/-- **Geometric sector-preservation along a unit segment.** Given a sector margin `0 < δ` and
shift `α : ℂ`, there exists `R > 0` such that for all `s` with `|arg s| ≤ π - δ` and `R ≤ ‖s‖`,
every point `s + u * α` (`u ∈ [0, 1]`) stays in the slit plane with `|arg (s + u * α)| ≤ π - δ / 2`
and `‖s‖ / 2 ≤ ‖s + u * α‖`. -/
theorem exists_sector_add_unit_segment {δ : ℝ} (hδ : 0 < δ) (α : ℂ) :
    ∃ R > 0, ∀ s : ℂ, |s.arg| ≤ Real.pi - δ → R ≤ ‖s‖ → ∀ u ∈ Icc (0 : ℝ) 1,
      s + (u : ℂ) * α ∈ slitPlane ∧
        |(s + (u : ℂ) * α).arg| ≤ Real.pi - δ / 2 ∧
        ‖s‖ / 2 ≤ ‖s + (u : ℂ) * α‖ := by
  let R : ℝ := max 1 (max (2 * ‖α‖) (2 * Real.pi * ‖α‖ / δ))
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨R, hRpos, fun s hs hRs u hu ↦ ?_⟩
  have h1s : 1 ≤ ‖s‖ := (le_max_left _ _).trans hRs
  have hR2 : 2 * ‖α‖ ≤ ‖s‖ := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hRs
  have hRpi : 2 * Real.pi * ‖α‖ / δ ≤ ‖s‖ :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hRs
  have hs_pos : 0 < ‖s‖ := by linarith
  have hs0 : s ≠ 0 := norm_pos_iff.mp hs_pos
  obtain ⟨_, _, h1w_ne, hw_arg⟩ := unit_segment_ratio_bounds hδ hu h1s hR2 hRpi
  let w : ℂ := (u : ℂ) * α / s
  have harg_sum : |s.arg + (1 + w).arg| ≤ Real.pi - δ / 2 := (abs_add_le _ _).trans (by linarith)
  have harg_bound : |(s + (u : ℂ) * α).arg| ≤ Real.pi - δ / 2 := by
    have hfac : s + (u : ℂ) * α = s * (1 + w) := by dsimp only [w]; field_simp [hs0]
    have hle := abs_le.mp harg_sum
    rw [hfac, arg_mul hs0 h1w_ne ⟨by linarith, by linarith⟩]
    exact harg_sum
  have hnorm_bound : ‖s‖ / 2 ≤ ‖s + (u : ℂ) * α‖ := by
    have hsub := norm_sub_norm_le s (-((u : ℂ) * α))
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.1] at hsub
    nlinarith [hu.2, norm_nonneg α]
  have hne : s + (u : ℂ) * α ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (half_pos hs_pos) hnorm_bound)
  exact ⟨mem_slitPlane_of_abs_arg_le (half_pos hδ) harg_bound hne, harg_bound, hnorm_bound⟩

private lemma hasDerivAt_logGamma_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt TauCeti.logGamma (digamma z) z := by
  rw [← TauCeti.deriv_logGamma hz]
  exact (TauCeti.differentiableOn_logGamma.differentiableAt
    (isOpen_slitPlane.mem_nhds hz)).hasDerivAt

private lemma norm_inv_add_sub_inv_le {s w : ℂ} (hs : s ≠ 0) (hsw : ‖s‖ / 2 ≤ ‖s + w‖) :
    ‖(s + w)⁻¹ - s⁻¹‖ ≤ 2 * ‖w‖ / ‖s‖ ^ 2 := by
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hsw0 : s + w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hs_pos) hsw)
  have heq : (s + w)⁻¹ - s⁻¹ = -w / ((s + w) * s) := by field_simp [hs, hsw0]; ring
  rw [heq, norm_div, norm_neg, norm_mul]
  calc ‖w‖ / (‖s + w‖ * ‖s‖) ≤ ‖w‖ / ((‖s‖ / 2) * ‖s‖) := by gcongr
    _ = 2 * ‖w‖ / ‖s‖ ^ 2 := by field_simp

private lemma norm_exp_sub_one_sub_add_le {w r : ℂ} (hw : ‖w‖ ≤ 1 / 2) (hr : ‖r‖ ≤ 1 / 2) :
    ‖exp (w + r) - (1 + w)‖ ≤ 2 * ‖w‖ ^ 2 + 4 * ‖r‖ := by
  have hwr : ‖w + r‖ ≤ 1 := (norm_add_le w r).trans (by linarith)
  have hexp := norm_exp_sub_one_sub_id_le hwr
  have heq : exp (w + r) - (1 + w) = (exp (w + r) - 1 - (w + r)) + r := by ring
  rw [heq]
  have hsq : ‖w + r‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖r‖ ^ 2 := by
    have h1 := norm_add_le w r
    nlinarith [sq_nonneg (‖w‖ - ‖r‖), norm_nonneg w, norm_nonneg r, norm_nonneg (w + r)]
  calc ‖(exp (w + r) - 1 - (w + r)) + r‖
      ≤ ‖exp (w + r) - 1 - (w + r)‖ + ‖r‖ := norm_add_le _ _
    _ ≤ ‖w + r‖ ^ 2 + ‖r‖ := by gcongr
    _ ≤ 2 * ‖w‖ ^ 2 + 4 * ‖r‖ := by nlinarith [norm_nonneg r]

private lemma norm_cpow_le_exp_pi_mul_rpow {s : ℂ} (hs0 : s ≠ 0) (γ : ℂ) :
    ‖s ^ γ‖ ≤ Real.exp (Real.pi * |γ.im|) * ‖s‖ ^ γ.re := by
  rw [norm_cpow_of_ne_zero hs0]
  have hre_exp : -s.arg * γ.im ≤ Real.pi * |γ.im| := by
    calc -s.arg * γ.im ≤ |-s.arg * γ.im| := le_abs_self _
      _ = |s.arg| * |γ.im| := by rw [abs_mul, abs_neg]
      _ ≤ Real.pi * |γ.im| := mul_le_mul_of_nonneg_right (abs_arg_le_pi s) (abs_nonneg _)
  calc ‖s‖ ^ γ.re / Real.exp (s.arg * γ.im)
      = Real.exp (-s.arg * γ.im) * ‖s‖ ^ γ.re := by
          rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_comm]
    _ ≤ Real.exp (Real.pi * |γ.im|) * ‖s‖ ^ γ.re := by gcongr

private lemma exists_norm_div_le_of_ratio_sub_one {f g : ℂ → ℂ} {δ : ℝ} (γ : ℂ)
    (h1 : ∃ R > 0, ∃ C > 0, ∀ s : ℂ, |s.arg| ≤ Real.pi - δ → R ≤ ‖s‖ →
      ‖f s / (g s * s ^ γ) - 1‖ ≤ C / ‖s‖) :
    ∃ R > 0, ∃ C > 0, ∀ s : ℂ, |s.arg| ≤ Real.pi - δ → R ≤ ‖s‖ →
      ‖f s / g s‖ ≤ C * ‖s‖ ^ γ.re := by
  obtain ⟨R₀, _, C₀, _, h1⟩ := h1
  let R : ℝ := max R₀ (max 1 C₀)
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) (le_max_right _ _))
  let C : ℝ := 2 * Real.exp (Real.pi * |γ.im|)
  refine ⟨R, hRpos, C, by positivity, fun s hs hRs ↦ ?_⟩
  have hR₀s : R₀ ≤ ‖s‖ := (le_max_left _ _).trans hRs
  have h1s : 1 ≤ ‖s‖ := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hRs
  have hC₀s : C₀ ≤ ‖s‖ := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hRs
  have hs_pos : 0 < ‖s‖ := by linarith
  have hs0 : s ≠ 0 := norm_pos_iff.mp hs_pos
  have hpow_ne : s ^ γ ≠ 0 := by rw [cpow_def_of_ne_zero hs0]; exact exp_ne_zero _
  have hratio_le : ‖f s / (g s * s ^ γ)‖ ≤ 2 := by
    have hsub := h1 s hs hR₀s
    have hCdiv : C₀ / ‖s‖ ≤ 1 := (div_le_one hs_pos).mpr hC₀s
    have htri : ‖f s / (g s * s ^ γ)‖ ≤ ‖f s / (g s * s ^ γ) - 1‖ + ‖(1 : ℂ)‖ := by
      simpa using norm_add_le (f s / (g s * s ^ γ) - 1) 1
    rw [norm_one] at htri; linarith
  have hfac : f s / g s = (f s / (g s * s ^ γ)) * s ^ γ := by field_simp [hpow_ne]
  rw [hfac, norm_mul]
  calc ‖f s / (g s * s ^ γ)‖ * ‖s ^ γ‖
      ≤ 2 * (Real.exp (Real.pi * |γ.im|) * ‖s‖ ^ γ.re) := by
        gcongr; exact norm_cpow_le_exp_pi_mul_rpow hs0 γ
    _ = C * ‖s‖ ^ γ.re := by dsimp only [C]; ring

/-- **Uniform sectorial 2-term expansion of `log Γ(s + α) - log Γ(s)`.**
For every sector margin `0 < δ < π` and shift `α : ℂ`, there exist `R > 0` and `C > 0` such that
for all `s` with `|arg s| ≤ π - δ` and `R ≤ ‖s‖`, both `s` and `s + α` lie in `Complex.slitPlane`
and `‖logGamma (s + α) - logGamma s - α * log s - α * (α - 1) / (2 * s)‖ ≤ C / ‖s‖ ^ 2`. -/
theorem exists_norm_logGamma_add_sub_logGamma_sub_le {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (α : ℂ) :
    ∃ R > 0, ∃ C > 0, ∀ s : ℂ, |s.arg| ≤ Real.pi - δ → R ≤ ‖s‖ →
      s ∈ slitPlane ∧ s + α ∈ slitPlane ∧
        ‖TauCeti.logGamma (s + α) - TauCeti.logGamma s - α * Complex.log s -
            α * (α - 1) / (2 * s)‖ ≤ C / ‖s‖ ^ 2 := by
  obtain ⟨R₀, _, hseg⟩ := exists_sector_add_unit_segment hδ α
  let R : ℝ := max R₀ (max 1 (max (2 * ‖α‖) (2 * Real.pi * ‖α‖ / δ)))
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) (le_max_right _ _))
  let K : ℝ := 1 / (8 * Real.sin (δ / 4) ^ 3)
  have hsin_pos : 0 < Real.sin (δ / 4) := by
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
  have hKpos : 0 < K := by positivity
  let C : ℝ := 1 + ‖α‖ * (4 * K + ‖α‖ ^ 2 + ‖α‖)
  refine ⟨R, hRpos, C, by positivity, fun s hs hRs ↦ ?_⟩
  have hR₀s : R₀ ≤ ‖s‖ := (le_max_left _ _).trans hRs
  have h1s : 1 ≤ ‖s‖ := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hRs
  have h2αs : 2 * ‖α‖ ≤ ‖s‖ :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hRs
  have hpiαs : 2 * Real.pi * ‖α‖ / δ ≤ ‖s‖ :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hRs
  have hs_pos : 0 < ‖s‖ := by linarith
  have hs0 : s ≠ 0 := norm_pos_iff.mp hs_pos
  refine ⟨by simpa using (hseg s hs hR₀s 0 ⟨le_rfl, zero_le_one⟩).1,
    by simpa using (hseg s hs hR₀s 1 ⟨zero_le_one, le_rfl⟩).1, ?_⟩
  let F : ℝ → ℂ := fun u ↦ TauCeti.logGamma (s + (u : ℂ) * α)
  let G : ℝ → ℂ := fun u ↦
    (u : ℂ) * α * Complex.log s + ((u : ℂ) ^ 2 * α ^ 2 - (u : ℂ) * α) / (2 * s)
  let F' : ℝ → ℂ := fun u ↦ α * digamma (s + (u : ℂ) * α)
  let G' : ℝ → ℂ := fun u ↦ α * (Complex.log s + (u : ℂ) * α / s - (2 * s)⁻¹)
  have hF_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' u) u := fun u hu ↦ by
    have hlin : HasDerivAt (fun t : ℂ ↦ s + t * α) α (u : ℂ) := by
      simpa using ((hasDerivAt_id (u : ℂ)).mul_const α).const_add s
    exact (((hasDerivAt_logGamma_of_mem_slitPlane (hseg s hs hR₀s u hu).1).comp
      (u : ℂ) hlin).comp_ofReal).congr_deriv (by dsimp only [F']; ring)
  have hG_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt G (G' u) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * α * Complex.log s) (α * Complex.log s) u := by
      simpa [mul_assoc] using
        ((hasDerivAt_id (u : ℂ)).comp_ofReal.mul_const α).mul_const (Complex.log s)
    have h2 : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) ^ 2 * α ^ 2 - (t : ℂ) * α) / (2 * s))
        ((2 * (u : ℂ) * α ^ 2 - α) / (2 * s)) u := by
      have ha : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2 * α ^ 2) (2 * (u : ℂ) * α ^ 2) u := by
        simpa [pow_one, mul_assoc] using
          (((hasDerivAt_pow 2 (u : ℂ)).comp_ofReal).mul_const (α ^ 2))
      have hb : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * α) α u := by
        simpa using (hasDerivAt_id (u : ℂ)).comp_ofReal.mul_const α
      exact (ha.sub hb).div_const (2 * s)
    exact (h1.add h2).congr_deriv (by dsimp only [G']; field_simp [hs0]; ring)
  have hbound : ∀ u ∈ Icc (0 : ℝ) 1, ‖F' u - G' u‖ ≤ C / ‖s‖ ^ 2 := fun u hu ↦ by
    obtain ⟨_, hu_arg, hu_norm⟩ := hseg s hs hR₀s u hu
    obtain ⟨hw_norm, hw_half, h1w_ne, hw_arg⟩ := unit_segment_ratio_bounds hδ hu h1s h2αs hpiαs
    let w : ℂ := (u : ℂ) * α / s
    have hlog_add : Complex.log (s + (u : ℂ) * α) = Complex.log s + Complex.log (1 + w) := by
      have hfac : s + (u : ℂ) * α = s * (1 + w) := by dsimp only [w]; field_simp [hs0]
      have hsum_abs : |s.arg + (1 + w).arg| ≤ Real.pi - δ / 2 :=
        (abs_add_le s.arg (1 + w).arg).trans (by linarith)
      have hle := abs_le.mp hsum_abs
      rw [hfac]
      exact Complex.log_mul hs0 h1w_ne ⟨by linarith, by linarith⟩
    have hsplit : F' u - G' u =
        α * ((digamma (s + (u : ℂ) * α) - Complex.log (s + (u : ℂ) * α) +
            (2 * (s + (u : ℂ) * α))⁻¹) + (Complex.log (1 + w) - w) -
          (2 : ℂ)⁻¹ * ((s + (u : ℂ) * α)⁻¹ - s⁻¹)) := by
      dsimp only [F', G']
      rw [hlog_add, mul_inv (2 : ℂ) (s + (u : ℂ) * α), mul_inv (2 : ℂ) s]
      dsimp only [w]; ring
    rw [hsplit, norm_mul]
    have hterm1 : ‖digamma (s + (u : ℂ) * α) - Complex.log (s + (u : ℂ) * α) +
        (2 * (s + (u : ℂ) * α))⁻¹‖ ≤ 4 * K / ‖s‖ ^ 2 := by
      have hd := norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le (half_pos hδ) hu_arg
      rw [show (δ / 2) / 2 = δ / 4 by ring] at hd
      calc _ ≤ 1 / (8 * Real.sin (δ / 4) ^ 3 * ‖s + (u : ℂ) * α‖ ^ 2) := hd
        _ ≤ 1 / (8 * Real.sin (δ / 4) ^ 3 * (‖s‖ / 2) ^ 2) := by gcongr
        _ = 4 * K / ‖s‖ ^ 2 := by dsimp only [K]; field_simp [hsin_pos.ne', hs_pos.ne']; ring
    have hterm2 : ‖Complex.log (1 + w) - w‖ ≤ ‖α‖ ^ 2 / ‖s‖ ^ 2 := by
      have hl := norm_log_one_add_sub_self_le (lt_of_le_of_lt hw_half one_half_lt_one)
      have h1w_pos : 0 < 1 - ‖w‖ := by linarith
      have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := (inv_le_comm₀ h1w_pos two_pos).mpr (by linarith)
      calc ‖Complex.log (1 + w) - w‖ ≤ ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 := hl
        _ ≤ (‖α‖ / ‖s‖) ^ 2 * 2 / 2 := by gcongr
        _ = ‖α‖ ^ 2 / ‖s‖ ^ 2 := by field_simp
    have hterm3 : ‖(2 : ℂ)⁻¹ * ((s + (u : ℂ) * α)⁻¹ - s⁻¹)‖ ≤ ‖α‖ / ‖s‖ ^ 2 := by
      rw [norm_mul, norm_inv, Complex.norm_two]
      have hinv := norm_inv_add_sub_inv_le hs0 hu_norm
      have hunorm : ‖(u : ℂ) * α‖ ≤ ‖α‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]; nlinarith [hu.2, norm_nonneg α]
      calc 2⁻¹ * ‖(s + (u : ℂ) * α)⁻¹ - s⁻¹‖ ≤ 2⁻¹ * (2 * ‖(u : ℂ) * α‖ / ‖s‖ ^ 2) := by gcongr
        _ ≤ 2⁻¹ * (2 * ‖α‖ / ‖s‖ ^ 2) := by gcongr
        _ = ‖α‖ / ‖s‖ ^ 2 := by ring
    have hsum_norm :
        ‖(digamma (s + (u : ℂ) * α) - Complex.log (s + (u : ℂ) * α) +
            (2 * (s + (u : ℂ) * α))⁻¹) + (Complex.log (1 + w) - w) -
          (2 : ℂ)⁻¹ * ((s + (u : ℂ) * α)⁻¹ - s⁻¹)‖ ≤ (4 * K + ‖α‖ ^ 2 + ‖α‖) / ‖s‖ ^ 2 := by
      have htri1 := norm_sub_le
        ((digamma (s + (u : ℂ) * α) - Complex.log (s + (u : ℂ) * α) +
            (2 * (s + (u : ℂ) * α))⁻¹) + (Complex.log (1 + w) - w))
        ((2 : ℂ)⁻¹ * ((s + (u : ℂ) * α)⁻¹ - s⁻¹))
      have htri2 := norm_add_le
        (digamma (s + (u : ℂ) * α) - Complex.log (s + (u : ℂ) * α) +
            (2 * (s + (u : ℂ) * α))⁻¹) (Complex.log (1 + w) - w)
      have hsum_eq : 4 * K / ‖s‖ ^ 2 + ‖α‖ ^ 2 / ‖s‖ ^ 2 + ‖α‖ / ‖s‖ ^ 2 =
          (4 * K + ‖α‖ ^ 2 + ‖α‖) / ‖s‖ ^ 2 := by ring
      linarith
    calc ‖α‖ * _ ≤ ‖α‖ * ((4 * K + ‖α‖ ^ 2 + ‖α‖) / ‖s‖ ^ 2) := by gcongr
      _ = ‖α‖ * (4 * K + ‖α‖ ^ 2 + ‖α‖) / ‖s‖ ^ 2 := by ring
      _ ≤ C / ‖s‖ ^ 2 := by dsimp only [C]; gcongr; linarith
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ F t - G t) (C := C / ‖s‖ ^ 2)
    (fun u hu ↦ ((hF_deriv u hu).sub (hG_deriv u hu)).hasDerivWithinAt) hbound
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have h0 : F 0 - G 0 = TauCeti.logGamma s := by simp [F, G]
  have h1 : F 1 - G 1 = TauCeti.logGamma (s + α) -
      (α * Complex.log s + (α ^ 2 - α) / (2 * s)) := by simp [F, G]
  have hsub : (F 1 - G 1) - (F 0 - G 0) =
      TauCeti.logGamma (s + α) - TauCeti.logGamma s - α * Complex.log s -
        α * (α - 1) / (2 * s) := by rw [h1, h0]; ring
  rw [hsub] at hmv
  simpa only [sub_zero, norm_one, mul_one] using hmv

/-- **Tricomi–Erdélyi 2-term sectorial Gamma ratio expansion.**
For every sector margin `0 < δ < π` and shift `α : ℂ`, there exist `R > 0` and `C > 0` such that
for all `s` with `|arg s| ≤ π - δ` and `R ≤ ‖s‖`,
`‖Γ(s + α) / (Γ(s) * s ^ α) - (1 + α * (α - 1) / (2 * s))‖ ≤ C / ‖s‖ ^ 2`. -/
theorem exists_norm_Gamma_add_div_Gamma_mul_cpow_sub_one_sub_le
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) (α : ℂ) :
    ∃ R > 0, ∃ C > 0, ∀ s : ℂ, |s.arg| ≤ Real.pi - δ → R ≤ ‖s‖ →
      ‖Gamma (s + α) / (Gamma s * s ^ α) - (1 + α * (α - 1) / (2 * s))‖ ≤ C / ‖s‖ ^ 2 := by
  obtain ⟨R₀, _, C₀, hC₀, hlog⟩ := exists_norm_logGamma_add_sub_logGamma_sub_le hδ hδπ α
  let R : ℝ := max R₀ (max 1 (max (2 * ‖α * (α - 1)‖) (2 * C₀)))
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) (le_max_right _ _))
  let C : ℝ := 2 * (‖α * (α - 1)‖ / 2) ^ 2 + 4 * C₀
  refine ⟨R, hRpos, C, by positivity, fun s hs hRs ↦ ?_⟩
  have hR₀s : R₀ ≤ ‖s‖ := (le_max_left _ _).trans hRs
  have h1s : 1 ≤ ‖s‖ := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hRs
  have hαs : 2 * ‖α * (α - 1)‖ ≤ ‖s‖ :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hRs
  have hCs : 2 * C₀ ≤ ‖s‖ :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hRs
  have hs_pos : 0 < ‖s‖ := by linarith
  have hs0 : s ≠ 0 := norm_pos_iff.mp hs_pos
  obtain ⟨hs_slit, hsα_slit, hrem⟩ := hlog s hs hR₀s
  let w : ℂ := α * (α - 1) / (2 * s)
  let r : ℂ := TauCeti.logGamma (s + α) - TauCeti.logGamma s - α * Complex.log s - w
  have hexp_eq : Gamma (s + α) / (Gamma s * s ^ α) = exp (w + r) := by
    have hwr : w + r = TauCeti.logGamma (s + α) - (TauCeti.logGamma s + α * Complex.log s) := by
      dsimp only [w, r]; ring
    rw [hwr, Complex.exp_sub, Complex.exp_add, TauCeti.exp_logGamma hsα_slit,
      TauCeti.exp_logGamma hs_slit, cpow_def_of_ne_zero hs0, mul_comm (Complex.log s) α]
  have hw_norm : ‖w‖ = (‖α * (α - 1)‖ / 2) / ‖s‖ := by
    dsimp only [w]; rw [norm_div, norm_mul (2 : ℂ) s, Complex.norm_two]; ring
  have hw_half : ‖w‖ ≤ 1 / 2 := by rw [hw_norm, div_le_div_iff₀ hs_pos two_pos]; linarith
  have hr_half : ‖r‖ ≤ 1 / 2 := by
    have hsq : ‖s‖ ≤ ‖s‖ ^ 2 := by nlinarith
    calc ‖r‖ ≤ C₀ / ‖s‖ ^ 2 := hrem
      _ ≤ C₀ / ‖s‖ := by gcongr
      _ ≤ 1 / 2 := (div_le_div_iff₀ hs_pos two_pos).mpr (by linarith)
  rw [hexp_eq]
  calc ‖exp (w + r) - (1 + w)‖
      ≤ 2 * ‖w‖ ^ 2 + 4 * ‖r‖ := norm_exp_sub_one_sub_add_le hw_half hr_half
    _ ≤ 2 * ((‖α * (α - 1)‖ / 2) / ‖s‖) ^ 2 + 4 * (C₀ / ‖s‖ ^ 2) := by
        rw [hw_norm]; gcongr
    _ = C / ‖s‖ ^ 2 := by dsimp only [C]; field_simp [hs_pos.ne']

/-- **Tricomi–Erdélyi 1-term sectorial Gamma ratio expansion.**
For every sector margin `0 < δ < π` and shift `α : ℂ`, there exist `R > 0` and `C > 0` such that
for all `s` with `|arg s| ≤ π - δ` and `R ≤ ‖s‖`,
`‖Γ(s + α) / (Γ(s) * s ^ α) - 1‖ ≤ C / ‖s‖`. -/
theorem exists_norm_Gamma_add_div_Gamma_mul_cpow_sub_one_le
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) (α : ℂ) :
    ∃ R > 0, ∃ C > 0, ∀ s : ℂ, |s.arg| ≤ Real.pi - δ → R ≤ ‖s‖ →
      ‖Gamma (s + α) / (Gamma s * s ^ α) - 1‖ ≤ C / ‖s‖ := by
  obtain ⟨R₀, _, C₀, hC₀, h2⟩ :=
    exists_norm_Gamma_add_div_Gamma_mul_cpow_sub_one_sub_le hδ hδπ α
  let R : ℝ := max R₀ 1
  let C : ℝ := C₀ + ‖α * (α - 1)‖ / 2
  refine ⟨R, lt_of_lt_of_le one_pos (le_max_right _ _), C, by positivity, fun s hs hRs ↦ ?_⟩
  have hR₀s : R₀ ≤ ‖s‖ := (le_max_left _ _).trans hRs
  have h1s : 1 ≤ ‖s‖ := (le_max_right _ _).trans hRs
  have hs_pos : 0 < ‖s‖ := by linarith
  have heq : Gamma (s + α) / (Gamma s * s ^ α) - 1 =
      (Gamma (s + α) / (Gamma s * s ^ α) - (1 + α * (α - 1) / (2 * s))) +
        α * (α - 1) / (2 * s) := by ring
  rw [heq]
  have hsq : ‖s‖ ≤ ‖s‖ ^ 2 := by nlinarith
  have hterm : ‖α * (α - 1) / (2 * s)‖ = (‖α * (α - 1)‖ / 2) / ‖s‖ := by
    rw [norm_div, norm_mul (2 : ℂ) s, Complex.norm_two]; ring
  have htri := norm_add_le
    (Gamma (s + α) / (Gamma s * s ^ α) - (1 + α * (α - 1) / (2 * s))) (α * (α - 1) / (2 * s))
  have hbound2 := h2 s hs hR₀s
  have hCdiv : C₀ / ‖s‖ ^ 2 ≤ C₀ / ‖s‖ := by gcongr
  have hCsum : C₀ / ‖s‖ + (‖α * (α - 1)‖ / 2) / ‖s‖ = C / ‖s‖ := by dsimp only [C]; ring
  linarith

/-- **Sectorial modulus bound for `Γ(s + α) / Γ(s)`.**
For every sector margin `0 < δ < π` and shift `α : ℂ`, there exist `R > 0` and `C > 0` such that
for all `s` with `|arg s| ≤ π - δ` and `R ≤ ‖s‖`,
`‖Γ(s + α) / Γ(s)‖ ≤ C * ‖s‖ ^ α.re`. -/
theorem exists_norm_Gamma_add_div_Gamma_le
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) (α : ℂ) :
    ∃ R > 0, ∃ C > 0, ∀ s : ℂ, |s.arg| ≤ Real.pi - δ → R ≤ ‖s‖ →
      ‖Gamma (s + α) / Gamma s‖ ≤ C * ‖s‖ ^ α.re :=
  exists_norm_div_le_of_ratio_sub_one α
    (exists_norm_Gamma_add_div_Gamma_mul_cpow_sub_one_le hδ hδπ α)

/-- **Shifted 1-term sectorial Gamma ratio expansion.**
For every sector margin `0 < δ < π` and shifts `α β : ℂ`, there exist `R > 0` and `C > 0` such that
for all `s` with `|arg s| ≤ π - δ` and `R ≤ ‖s‖`,
`‖Γ(s + α) / (Γ(s + β) * s ^ (α - β)) - 1‖ ≤ C / ‖s‖`. -/
theorem exists_norm_Gamma_add_div_Gamma_add_mul_cpow_sub_one_le
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) (α β : ℂ) :
    ∃ R > 0, ∃ C > 0, ∀ s : ℂ, |s.arg| ≤ Real.pi - δ → R ≤ ‖s‖ →
      ‖Gamma (s + α) / (Gamma (s + β) * s ^ (α - β)) - 1‖ ≤ C / ‖s‖ := by
  obtain ⟨R₁, _, C₁, hC₁, hα⟩ :=
    exists_norm_Gamma_add_div_Gamma_mul_cpow_sub_one_le hδ hδπ α
  obtain ⟨R₂, _, C₂, hC₂, hβ⟩ :=
    exists_norm_Gamma_add_div_Gamma_mul_cpow_sub_one_le hδ hδπ β
  let R : ℝ := max R₁ (max R₂ (max 1 (2 * C₂)))
  have hRpos : 0 < R := lt_of_lt_of_le one_pos
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  let C : ℝ := 2 * (C₁ + C₂)
  refine ⟨R, hRpos, C, by positivity, fun s hs hRs ↦ ?_⟩
  have hR₁s : R₁ ≤ ‖s‖ := (le_max_left _ _).trans hRs
  have hR₂s : R₂ ≤ ‖s‖ := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hRs
  have h1s : 1 ≤ ‖s‖ :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hRs
  have h2C₂ : 2 * C₂ ≤ ‖s‖ :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans hRs
  have hs_pos : 0 < ‖s‖ := by linarith
  have hs0 : s ≠ 0 := norm_pos_iff.mp hs_pos
  have hslit : s ∈ slitPlane := mem_slitPlane_of_abs_arg_le hδ hs hs0
  have hΓs_ne : Gamma s ≠ 0 := Gamma_ne_zero fun n hn ↦ by
    rcases mem_slitPlane_iff.mp hslit with hre | him
    · rw [hn, neg_re, natCast_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
    · exact him (by simp [hn])
  let A : ℂ := Gamma (s + α) / (Gamma s * s ^ α)
  let B : ℂ := Gamma (s + β) / (Gamma s * s ^ β)
  have hA : ‖A - 1‖ ≤ C₁ / ‖s‖ := hα s hs hR₁s
  have hB : ‖B - 1‖ ≤ C₂ / ‖s‖ := hβ s hs hR₂s
  have hB_half : 1 / 2 ≤ ‖B‖ := by
    have hC₂_half : C₂ / ‖s‖ ≤ 1 / 2 := (div_le_div_iff₀ hs_pos two_pos).mpr (by linarith)
    have htri := norm_sub_norm_le (1 : ℂ) B
    rw [norm_one, norm_sub_rev] at htri; linarith
  have hB0 : B ≠ 0 := norm_pos_iff.mp (by linarith)
  have hpow_ne : ∀ γ : ℂ, s ^ γ ≠ 0 := fun γ ↦ by rw [cpow_def_of_ne_zero hs0]; exact exp_ne_zero _
  have hΓβ_ne : Gamma (s + β) ≠ 0 := fun h0 ↦ hB0 (by dsimp only [B]; rw [h0, zero_div])
  have hratio : Gamma (s + α) / (Gamma (s + β) * s ^ (α - β)) = A / B := by
    rw [cpow_sub α β hs0]; dsimp only [A, B]
    field_simp [hΓs_ne, hΓβ_ne, hpow_ne α, hpow_ne β]
  have hsub : A / B - 1 = ((A - 1) - (B - 1)) / B := by field_simp [hB0]; ring
  rw [hratio, hsub, norm_div]
  calc ‖(A - 1) - (B - 1)‖ / ‖B‖
      ≤ (‖A - 1‖ + ‖B - 1‖) / (1 / 2) := by gcongr; exact norm_sub_le _ _
    _ ≤ (C₁ / ‖s‖ + C₂ / ‖s‖) / (1 / 2) := by gcongr
    _ = C / ‖s‖ := by dsimp only [C]; ring

/-- **Shifted sectorial modulus bound for `Γ(s + α) / Γ(s + β)`.**
For every sector margin `0 < δ < π` and shifts `α β : ℂ`, there exist `R > 0` and `C > 0` such that
for all `s` with `|arg s| ≤ π - δ` and `R ≤ ‖s‖`,
`‖Γ(s + α) / Γ(s + β)‖ ≤ C * ‖s‖ ^ (α.re - β.re)`. -/
theorem exists_norm_Gamma_add_div_Gamma_add_le
    {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) (α β : ℂ) :
    ∃ R > 0, ∃ C > 0, ∀ s : ℂ, |s.arg| ≤ Real.pi - δ → R ≤ ‖s‖ →
      ‖Gamma (s + α) / Gamma (s + β)‖ ≤ C * ‖s‖ ^ (α.re - β.re) := by
  simpa only [sub_re] using exists_norm_div_le_of_ratio_sub_one (α - β)
    (exists_norm_Gamma_add_div_Gamma_add_mul_cpow_sub_one_le hδ hδπ α β)

end SectorialGammaRatio

/-! ### Unit-interval Mellin–logarithmic Gamma and Euler Beta integrals -/

section UnitIntervalIntegrals

private lemma exp_neg_image_Ioi : (fun u : ℝ ↦ Real.exp (-u)) '' Ioi 0 = Ioo 0 1 := by
  ext t
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
  · rintro ⟨ht0, ht1⟩
    exact ⟨-Real.log t, neg_pos.mpr (Real.log_neg ht0 ht1), by rw [neg_neg, Real.exp_log ht0]⟩

private lemma hasDerivWithinAt_exp_neg_Ioi :
    ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-u)) (Ioi 0) u :=
  fun u _ ↦ by simpa using ((hasDerivAt_neg u).exp).hasDerivWithinAt

private lemma injOn_exp_neg_Ioi : InjOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) :=
  fun _ _ _ _ h ↦ neg_inj.mp (Real.exp_injective h)

private lemma exp_neg_subst_eq (z α : ℂ) (u : ℝ) :
    |(-Real.exp (-u))| •
        (((Real.exp (-u) : ℝ) : ℂ) ^ (z - 1) * ((-Real.log (Real.exp (-u)) : ℝ) : ℂ) ^ (α - 1)) =
      exp (-z * u) * (u : ℂ) ^ (α - 1) := by
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  rw [abs_neg, abs_of_pos hexp_pos, Complex.real_smul, Real.log_exp, neg_neg]
  have hcpow : ((Real.exp (-u) : ℝ) : ℂ) ^ (z - 1) = exp (-(u : ℂ) * (z - 1)) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hexp_pos.ne'), ← ofReal_log hexp_pos.le,
      Real.log_exp, ofReal_neg]
  rw [hcpow, ← mul_assoc, ofReal_exp, ofReal_neg, ← Complex.exp_add]
  congr 1; congr 1; ring

private lemma integrableOn_real_exp_neg_mul_rpow_Ioi {c a : ℝ} (hc : 0 < c) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u) * u ^ (a - 1)) (Ioi 0) := by
  have hbase := Real.GammaIntegral_convergent ha
  have himage : (fun u : ℝ ↦ c * u) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext x
    simp only [mem_image, mem_Ioi]
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact mul_pos hc hu,
      fun hx ↦ ⟨x / c, div_pos hx hc, mul_div_cancel₀ x hc.ne'⟩⟩
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ ↦ c * u) c (Ioi 0) u :=
    fun u _ ↦ by simpa using ((hasDerivAt_id u).const_mul c).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ ↦ c * u) (Ioi 0) := fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h
  rw [← himage] at hbase
  have hpull : IntegrableOn
      (fun u : ℝ ↦ |c| • (Real.exp (-(c * u)) * (c * u) ^ (a - 1))) (Ioi 0) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hderiv hinj (g := fun x : ℝ ↦ Real.exp (-x) * x ^ (a - 1))).mp hbase
  have hscaled : IntegrableOn
      (fun u : ℝ ↦ (c⁻¹ * c ^ (1 - a)) * (|c| • (Real.exp (-(c * u)) * (c * u) ^ (a - 1))))
      (Ioi 0) := hpull.const_mul (c⁻¹ * c ^ (1 - a))
  refine hscaled.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [abs_of_pos hc, smul_eq_mul, Real.mul_rpow hc.le hu.le, ← neg_mul]
  have hcancel : c ^ (1 - a) * c ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hc, show (1 - a) + (a - 1) = 0 by ring, Real.rpow_zero]
  calc c⁻¹ * c ^ (1 - a) * (c * (Real.exp (-c * u) * (c ^ (a - 1) * u ^ (a - 1))))
      = (c⁻¹ * c) * (c ^ (1 - a) * c ^ (a - 1)) * (Real.exp (-c * u) * u ^ (a - 1)) := by ring
    _ = Real.exp (-c * u) * u ^ (a - 1) := by rw [inv_mul_cancel₀ hc.ne', hcancel, one_mul, one_mul]

private lemma integrableOn_exp_neg_mul_cpow_Ioi {z α : ℂ} (hz : 0 < z.re) (hα : 0 < α.re) :
    IntegrableOn (fun u : ℝ ↦ exp (-z * u) * (u : ℂ) ^ (α - 1)) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ exp (-z * u) * (u : ℂ) ^ (α - 1))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (by fun_prop : Continuous fun u : ℝ ↦ exp (-z * u)).continuousOn.mul ?_
    refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
    exact (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hu)).comp
      continuous_ofReal.continuousAt
  refine (integrableOn_real_exp_neg_mul_rpow_Ioi hz hα).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul, Complex.norm_exp, re_mul_ofReal, neg_re, norm_cpow_eq_rpow_re_of_pos hu,
    sub_re, one_re]

private lemma integral_Ioi_exp_neg_mul_cpow {z α : ℂ} (hz : 0 < z.re) (hα : 0 < α.re) :
    ∫ u in Ioi (0 : ℝ), exp (-z * u) * (u : ℂ) ^ (α - 1) = Gamma α * z ^ (-α) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let F : ℂ → ℂ := fun w ↦ ∫ u in Ioi (0 : ℝ), exp (-w * u) * (u : ℂ) ^ (α - 1)
  let G : ℂ → ℂ := fun w ↦ Gamma α * w ^ (-α)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := by
    have hconv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
      have hx' : 0 < x.re := hx
      have hy' : 0 < y.re := hy
      change 0 < (a • x + b • y).re
      simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      rcases ha.eq_or_lt with rfl | ha'
      · have hb' : b = 1 := by linarith
        subst hb'; linarith
      · nlinarith
    exact hconv.isPreconnected
  have hF_diff : DifferentiableOn ℂ F U := fun w₀ hw₀ ↦ by
    have hw₀' : 0 < w₀.re := hw₀
    set ε : ℝ := w₀.re / 2
    have hε : 0 < ε := half_pos hw₀'
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun w u ↦ exp (-w * (u : ℂ)) * (u : ℂ) ^ (α - 1))
      (F' := fun w u ↦ -((u : ℂ) * exp (-w * (u : ℂ)) * (u : ℂ) ^ (α - 1)))
      (bound := fun u ↦ Real.exp (-ε * u) * u ^ ((α.re + 1) - 1))
      (Metric.ball_mem_nhds w₀ hε)
      (Eventually.of_forall fun w ↦ by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine (by fun_prop : Continuous fun u : ℝ ↦ exp (-w * (u : ℂ))).continuousOn.mul ?_
        refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
        exact (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hu)).comp
          continuous_ofReal.continuousAt)
      (integrableOn_exp_neg_mul_cpow_Ioi hw₀' hα)
      (by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine ((by fun_prop : Continuous fun u : ℝ ↦
          (u : ℂ) * exp (-w₀ * (u : ℂ))).continuousOn.mul ?_).neg
        refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
        exact (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hu)).comp
          continuous_ofReal.continuousAt)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
        have hre_ge : ε ≤ w.re := by
          have hdist : ‖w - w₀‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
          have hre_sub := Complex.re_le_norm (w₀ - w)
          rw [norm_sub_rev, sub_re] at hre_sub
          dsimp only [ε] at hdist ⊢; linarith
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le,
          Complex.norm_exp, re_mul_ofReal, neg_re, norm_cpow_eq_rpow_re_of_pos hu,
          sub_re, one_re]
        have hpow : u * u ^ (α.re - 1) = u ^ ((α.re + 1) - 1) := by
          have h1 := (Real.rpow_add hu 1 (α.re - 1)).symm
          rw [Real.rpow_one] at h1; rw [h1]; congr 1; ring
        have hpow_nonneg : 0 ≤ u ^ ((α.re + 1) - 1) := Real.rpow_nonneg hu.le _
        calc u * Real.exp (-w.re * u) * u ^ (α.re - 1)
            = Real.exp (-w.re * u) * u ^ ((α.re + 1) - 1) := by rw [← hpow]; ring
          _ ≤ Real.exp (-ε * u) * u ^ ((α.re + 1) - 1) := by gcongr; nlinarith [hu.le])
      (integrableOn_real_exp_neg_mul_rpow_Ioi hε (by linarith))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ w _
        have hd : HasDerivAt (fun y : ℂ ↦ exp (-y * (u : ℂ)) * (u : ℂ) ^ (α - 1))
            (exp (-w * (u : ℂ)) * (-(1 : ℂ) * (u : ℂ)) * (u : ℂ) ^ (α - 1)) w :=
          (((hasDerivAt_id w).neg.mul_const (u : ℂ)).cexp).mul_const ((u : ℂ) ^ (α - 1))
        exact hd.congr_deriv (by ring))
    exact hderiv.2.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U := fun w hw ↦ by
    have hslit : w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hw)
    exact (((hasDerivAt_id w).cpow_const hslit).const_mul
      (Gamma α)).differentiableAt.differentiableWithinAt
  have hreal : ∀ r : ℝ, 0 < r → F (r : ℂ) = G (r : ℂ) := fun r hr ↦ by
    dsimp only [F, G]
    have hcongr : ∫ u in Ioi (0 : ℝ), exp (-(r : ℂ) * u) * (u : ℂ) ^ (α - 1) =
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (α - 1) * exp (-((r : ℂ) * u)) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [mul_comm, neg_mul]
    rw [hcongr, integral_cpow_mul_exp_neg_mul_Ioi hα hr, mul_comm]
    congr 1
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    have hlog : Complex.log ((r : ℂ)⁻¹) = -Complex.log (r : ℂ) := by
      rw [← ofReal_inv, ← ofReal_log (inv_pos.mpr hr).le, Real.log_inv, ofReal_neg,
        ofReal_log hr.le]
    rw [one_div, cpow_def_of_ne_zero (inv_ne_zero hr0), cpow_def_of_ne_zero hr0, hlog]
    congr 1; ring
  have h1U : (1 : ℂ) ∈ U := by change 0 < (1 : ℂ).re; norm_num
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    have htend : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_nhdsWithin_of_tendsto_nhds continuous_ofReal.continuousAt,
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hr ↦ ofReal_ne_one.mpr hr)⟩
    have hev : ∀ᶠ r : ℝ in 𝓝[≠] 1, 0 < r :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds zero_lt_one)
    exact htend.frequently (hev.mono fun r hr ↦ hreal r hr).frequently
  exact (hF_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hG_diff.analyticOnNhd hU_open) hU_conn h1U hfreq hz

/-- **Integrability of the unit-interval complex Mellin–logarithmic Gamma integrand.**
For `0 < z.re` and `0 < α.re`, the function
`t ↦ (t : ℂ) ^ (z - 1) * ((-Real.log t : ℝ) : ℂ) ^ (α - 1)` is integrable on `Set.Ioc (0 : ℝ) 1`. -/
theorem integrableOn_cpow_mul_neg_log_cpow_Ioc {z α : ℂ} (hz : 0 < z.re) (hα : 0 < α.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) * ((-Real.log t : ℝ) : ℂ) ^ (α - 1))
      (Ioc 0 1) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo, ← exp_neg_image_Ioi,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi injOn_exp_neg_Ioi]
  exact (integrableOn_exp_neg_mul_cpow_Ioi hz hα).congr_fun
    (fun u _ ↦ (exp_neg_subst_eq z α u).symm) measurableSet_Ioi

/-- **Unit-interval complex Mellin–logarithmic Gamma integral.**
For `0 < z.re` and `0 < α.re`,
`∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (z - 1) * ((-Real.log t : ℝ) : ℂ) ^ (α - 1)` equals
`Γ(α) * z ^ (-α)`. -/
theorem integral_Ioc_cpow_mul_neg_log_cpow {z α : ℂ} (hz : 0 < z.re) (hα : 0 < α.re) :
    ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (z - 1) * ((-Real.log t : ℝ) : ℂ) ^ (α - 1) =
      Gamma α * z ^ (-α) := by
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, ← exp_neg_image_Ioi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hasDerivWithinAt_exp_neg_Ioi injOn_exp_neg_Ioi,
    ← integral_Ioi_exp_neg_mul_cpow hz hα]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ exp_neg_subst_eq z α u

/-- **Integrability of the unit-interval complex Euler Beta integrand.**
For `0 < u.re` and `0 < v.re`, the function `t ↦ (t : ℂ) ^ (u - 1) * ((1 - t : ℝ) : ℂ) ^ (v - 1)`
is integrable on `Set.Ioc (0 : ℝ) 1`. -/
theorem integrableOn_cpow_mul_one_sub_cpow_Ioc {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (u - 1) * ((1 - t : ℝ) : ℂ) ^ (v - 1)) (Ioc 0 1) := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (betaIntegral_convergent hu hv)
  refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
  simp [ofReal_sub, ofReal_one]

/-- **Unit-interval complex Euler Beta integral.**
For `0 < u.re` and `0 < v.re`,
`∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (u - 1) * ((1 - t : ℝ) : ℂ) ^ (v - 1)` equals
`Γ(u) * Γ(v) / Γ(u + v)`. -/
theorem integral_Ioc_cpow_mul_one_sub_cpow {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ (u - 1) * ((1 - t : ℝ) : ℂ) ^ (v - 1) =
      Gamma u * Gamma v / Gamma (u + v) := by
  rw [← betaIntegral_eq_Gamma_mul_div u v hu hv, betaIntegral,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  simp [ofReal_sub, ofReal_one]

end UnitIntervalIntegrals

/-! ### Concrete witnesses and 1-term sharpness -/

section Witnesses

/-- Concrete witness at `α = 1`: for every `s` avoiding nonpositive integers,
`Γ(s + 1) / (Γ(s) * s ^ (1 : ℂ)) = 1`. -/
theorem Gamma_add_one_div_Gamma_mul_cpow_one {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    Gamma (s + 1) / (Gamma s * s ^ (1 : ℂ)) = 1 := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hΓ : Gamma s ≠ 0 := Gamma_ne_zero hs
  rw [Gamma_add_one s hs0, cpow_one, mul_comm s (Gamma s)]
  exact div_self (mul_ne_zero hΓ hs0)

/-- Concrete witness at `α = 2`: for every `s` avoiding nonpositive integers,
`Γ(s + 2) / (Γ(s) * s ^ (2 : ℂ)) = 1 + 1 / s`, displaying the exact second-order Tricomi–Erdélyi
term `α * (α - 1) / (2 * s) = 1 / s`. -/
theorem Gamma_add_two_div_Gamma_mul_cpow_two {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    Gamma (s + 2) / (Gamma s * s ^ (2 : ℂ)) = 1 + 1 / s := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hs1 : s + 1 ≠ 0 := fun h ↦ hs 1 (by linear_combination h)
  have hΓ : Gamma s ≠ 0 := Gamma_ne_zero hs
  rw [show s + 2 = (s + 1) + 1 by ring, Gamma_add_one (s + 1) hs1, Gamma_add_one s hs0,
    show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
  field_simp [hΓ, hs0]

/-- Sharpness witness for the 1-term Tricomi–Erdélyi error: at `α = 2`, the 1-term remainder
equals `1 / ‖s‖` exactly for all `s` avoiding nonpositive integers, so `O(‖s‖⁻¹)` cannot be improved
to `o(‖s‖⁻¹)` in general. -/
theorem norm_Gamma_add_two_div_Gamma_mul_cpow_two_sub_one {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    ‖Gamma (s + 2) / (Gamma s * s ^ (2 : ℂ)) - 1‖ = 1 / ‖s‖ := by
  rw [Gamma_add_two_div_Gamma_mul_cpow_two hs, add_sub_cancel_left, norm_div, norm_one]

/-- Concrete evaluation witness for the Mellin–logarithmic Gamma integral at `z = 1, α = 1`. -/
theorem integral_Ioc_cpow_mul_neg_log_cpow_one_one :
    ∫ t in Ioc (0 : ℝ) 1,
      (t : ℂ) ^ ((1 : ℂ) - 1) * ((-Real.log t : ℝ) : ℂ) ^ ((1 : ℂ) - 1) = 1 := by
  rw [integral_Ioc_cpow_mul_neg_log_cpow (by norm_num) (by norm_num), Gamma_one, one_cpow, mul_one]

/-- Concrete evaluation witness for the complex Euler Beta integral at `u = 1, v = 1`. -/
theorem integral_Ioc_cpow_mul_one_sub_cpow_one_one :
    ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ ((1 : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ ((1 : ℂ) - 1) = 1 := by
  rw [integral_Ioc_cpow_mul_one_sub_cpow (by norm_num) (by norm_num), Gamma_one, one_mul,
    show (1 : ℂ) + 1 = 2 by norm_num, Gamma_ofNat_eq_factorial 1]
  norm_num

end Witnesses

end Complex
