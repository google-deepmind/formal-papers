module

public import PaperLib.Analysis.Complex.DiskGrowth.Defs
public import PaperLib.Analysis.Complex.ThreeCircles
public import PaperLib.Analysis.Nevanlinna.PoissonJensen
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Conformal Maps, Joukowsky Interpolation, and Harmonic Majorants on Disks

Real-parameter unit-disk Möbius maps (`Complex.realMobiusDisk`), Joukowsky three-circles
interpolation (`Complex.norm_le_rpow_of_bdd_ball_complex`), the right half-disk slit conformal map
(`Complex.slitHalfDiskMap`), zero-free radial circles (`Complex.exists_zero_free_radius`),
Poisson--Jensen majorization (`Complex.poisson_jensen_le_planarPoissonIntegral`), shifted-disk
Poisson majorants (`Complex.exists_shifted_disk_poisson_majorant`), and tent-function Poisson
integral bounds (`Complex.tent_poisson_lower_bound`).

## Main declarations

* `Complex.realMobiusDisk`, `Complex.realMobiusDisk_def`, `Complex.realMobiusDisk_apply`,
  `Complex.realMobiusDisk_zero`, `Complex.realMobiusDisk_mapsTo_ball`,
  `Complex.one_sub_norm_realMobiusDisk_ge`, `Complex.analyticOnNhd_realMobiusDisk`,
  `Complex.realMobiusDisk_real`, `Complex.realMobiusDisk_involutive`
* `Complex.add_inv_quad_root`, `Complex.joukowsky_unit_sphere`,
  `Complex.joukowsky_norm_le_of_mem_closedAnnulusAt`, `Complex.analytic_comp_joukowsky`,
  `Complex.norm_le_rpow_of_bdd_ball_complex`
* `Complex.slitHalfDiskMap`, `Complex.slitHalfDiskMap_def`, `Complex.slitHalfDiskMap_apply`,
  `Complex.analyticOnNhd_slitHalfDiskMap`, `Complex.slitHalfDiskMap_props`,
  `Complex.norm_slitHalfDiskMap_le_of_near_neg_one`, `Complex.exists_slitHalfDiskMap_eq_sqrt`
* `Complex.exists_zero_free_radius`, `Complex.poisson_jensen_le_planarPoissonIntegral`,
  `Complex.exists_shifted_disk_poisson_majorant`, `Complex.tent_poisson_lower_bound`

## References

* Tamás Erdélyi, *The number of real zeros of polynomials with constrained coefficients*,
  arXiv:2409.09553 (2024) (source licensed under CC BY 4.0).
-/

public section

open Metric Set InnerProductSpace

namespace Complex
private lemma norm_ofReal_pos {x : ℝ} (hx : 0 < x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]

private lemma norm_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]

/-! ### Unit-disk Möbius automorphisms -/

/-- Unit-disk Möbius automorphism `w ↦ (a - w) / (1 - a * w)` for a real parameter `a`. -/
@[expose] noncomputable def realMobiusDisk (a : ℝ) (w : ℂ) : ℂ := ((a : ℂ) - w) / (1 - (a : ℂ) * w)

/-- Unfolding equation for `Complex.realMobiusDisk`. -/
theorem realMobiusDisk_def (a : ℝ) :
    realMobiusDisk a = fun w ↦ ((a : ℂ) - w) / (1 - (a : ℂ) * w) := rfl

/-- Pointwise evaluation formula for `Complex.realMobiusDisk`. -/
@[simp, grind =] theorem realMobiusDisk_apply (a : ℝ) (w : ℂ) :
    realMobiusDisk a w = ((a : ℂ) - w) / (1 - (a : ℂ) * w) := rfl

/-- Evaluation of `Complex.realMobiusDisk` at `0`. -/
theorem realMobiusDisk_zero (a : ℝ) : realMobiusDisk a 0 = (a : ℂ) := by simp

private lemma normSq_mobius_diff (a : ℝ) (w : ℂ) :
    normSq ((1 : ℂ) - (a : ℂ) * w) - normSq ((a : ℂ) - w) = (1 - a ^ 2) * (1 - ‖w‖ ^ 2) := by
  rw [← normSq_eq_norm_sq w]; simp only [normSq_apply, sub_re, sub_im, one_re, one_im, mul_re,
    mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, zero_sub, neg_mul]; ring

private lemma one_sub_mul_ne_zero_of_abs_lt_one {a : ℝ} (ha : |a| < 1) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : (1 : ℂ) - (a : ℂ) * w ≠ 0 := by
  rw [mem_ball_zero_iff] at hw
  have hprod : ‖(a : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg a, norm_nonneg w]
  intro h0; have hnorm := congrArg norm (sub_eq_zero.mp h0); rw [norm_one] at hnorm; linarith

/-- For `|a| < 1`, `Complex.realMobiusDisk a` maps `Metric.ball 0 1` into `Metric.ball 0 1`. -/
theorem realMobiusDisk_mapsTo_ball {a : ℝ} (ha : |a| < 1) :
    MapsTo (realMobiusDisk a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
  have hden_ne := one_sub_mul_ne_zero_of_abs_lt_one ha hw
  rw [mem_ball_zero_iff] at hw ⊢; have hdiff := normSq_mobius_diff a w
  have hprod_pos : 0 < (1 - a ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_pos (by nlinarith [abs_lt.mp ha]) (by nlinarith [norm_nonneg w])
  have hsq : ‖realMobiusDisk a w‖ ^ 2 < 1 := by
    rw [realMobiusDisk, norm_div, div_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    exact (div_lt_one (normSq_pos.mpr hden_ne)).mpr (by linarith)
  nlinarith [norm_nonneg (realMobiusDisk a w)]

/-- Boundary-distance distortion bound for `Complex.realMobiusDisk a` on `Metric.ball 0 1`. -/
theorem one_sub_norm_realMobiusDisk_ge {a : ℝ} (ha : |a| < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ((1 - a ^ 2) / 8) * (1 - ‖w‖) ≤ 1 - ‖realMobiusDisk a w‖ := by
  have hφ_mem := realMobiusDisk_mapsTo_ball ha hw
  have hden_ne := one_sub_mul_ne_zero_of_abs_lt_one ha hw
  rw [mem_ball_zero_iff] at hw hφ_mem; have hdiff := normSq_mobius_diff a w
  have hden_le : ‖(1 : ℂ) - (a : ℂ) * w‖ ≤ 2 := (norm_sub_le _ _).trans (by
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [abs_lt.mp ha, norm_nonneg w])
  have hden_sq_pos : 0 < ‖(1 : ℂ) - (a : ℂ) * w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
  have hden_sq_le : ‖(1 : ℂ) - (a : ℂ) * w‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg ((1 : ℂ) - a * w)]
  have h1_sub_sq : 1 - ‖realMobiusDisk a w‖ ^ 2 =
      ((1 - a ^ 2) * (1 - ‖w‖ ^ 2)) / ‖(1 : ℂ) - (a : ℂ) * w‖ ^ 2 := by
    rw [realMobiusDisk, norm_div, div_pow, one_sub_div hden_sq_pos.ne',
      ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, hdiff]
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith [abs_lt.mp ha]
  have hquot : ((1 - a ^ 2) * (1 - ‖w‖)) / 4 ≤
      ((1 - a ^ 2) * (1 - ‖w‖ ^ 2)) / ‖(1 : ℂ) - (a : ℂ) * w‖ ^ 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg w]) ha2)
      (by norm_num)).trans (div_le_div_of_nonneg_left
      (mul_nonneg ha2 (by nlinarith [norm_nonneg w])) hden_sq_pos hden_sq_le)
  nlinarith [norm_nonneg (realMobiusDisk a w)]

/-- Analyticity of `Complex.realMobiusDisk a` on `Metric.ball 0 1` for `|a| < 1`. -/
theorem analyticOnNhd_realMobiusDisk {a : ℝ} (ha : |a| < 1) :
    AnalyticOnNhd ℂ (realMobiusDisk a) (ball (0 : ℂ) 1) := fun _ hw ↦
  AnalyticAt.div (AnalyticAt.sub analyticAt_const analyticAt_id)
    (AnalyticAt.sub analyticAt_const (AnalyticAt.mul analyticAt_const analyticAt_id))
    (one_sub_mul_ne_zero_of_abs_lt_one ha hw)

/-- Restriction of `Complex.realMobiusDisk a` to real inputs. -/
theorem realMobiusDisk_real (a x : ℝ) :
    realMobiusDisk a (x : ℂ) = (((a - x) / (1 - a * x) : ℝ) : ℂ) := by simp [realMobiusDisk]

/-- Real involutivity identity for the Möbius transformation `x ↦ (a - x) / (1 - a * x)`. -/
theorem realMobiusDisk_involutive {a x : ℝ} (ha2 : 1 - a ^ 2 ≠ 0) (hden : 1 - a * x ≠ 0) :
    (a - (a - x) / (1 - a * x)) / (1 - a * ((a - x) / (1 - a * x))) = x := by
  have hnum : a - (a - x) / (1 - a * x) = x * (1 - a ^ 2) / (1 - a * x) := by
    field_simp [hden]; ring
  have hden' : 1 - a * ((a - x) / (1 - a * x)) = (1 - a ^ 2) / (1 - a * x) := by
    field_simp [hden]; ring
  rw [hnum, hden', div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ x ha2]

/-! ### Joukowsky annulus identities and three-circles interpolation -/

/-- Larger root `r = u + √(u ^ 2 - 1)` of `r + r⁻¹ = 2 * u` for `1 < u`. -/
theorem add_inv_quad_root {u : ℝ} (hu : 1 < u) :
    let r := u + Real.sqrt (u ^ 2 - 1); 1 < r ∧ r < 2 * u ∧ r + r⁻¹ = 2 * u := by
  intro r; have hs_pos : 0 < Real.sqrt (u ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : Real.sqrt (u ^ 2 - 1) ^ 2 = u ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs_lt : Real.sqrt (u ^ 2 - 1) < u := by nlinarith [sq_nonneg (u - Real.sqrt (u ^ 2 - 1))]
  have hinv : r⁻¹ = u - Real.sqrt (u ^ 2 - 1) :=
    inv_eq_of_mul_eq_one_right (by dsimp [r]; nlinarith)
  refine ⟨by dsimp [r]; linarith, by dsimp [r]; linarith, by dsimp [r] at hinv ⊢; linarith⟩

/-- On the unit sphere `‖ζ‖ = 1`, the Joukowsky sum `ζ + ζ⁻¹` equals `2 * ζ.re`. -/
theorem joukowsky_unit_sphere {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ζ + ζ⁻¹ = ((2 * ζ.re : ℝ) : ℂ) := by
  rw [mem_sphere_zero_iff_norm] at hζ
  have hmul : ζ * starRingEnd ℂ ζ = 1 := by
    rw [mul_conj, ← ofReal_one, ofReal_inj, normSq_eq_norm_sq, hζ, one_pow]
  rw [inv_eq_of_mul_eq_one_right hmul, add_conj]

/-- Modulus upper bound `‖ζ + ζ⁻¹‖ ≤ R + R⁻¹` on the closed annulus `1 ≤ ‖ζ‖ ≤ R`. -/
theorem joukowsky_norm_le_of_mem_closedAnnulusAt {R : ℝ} (hR : 1 ≤ R) {ζ : ℂ}
    (hζ : ζ ∈ closedAnnulusAt 0 1 R) : ‖ζ + ζ⁻¹‖ ≤ R + R⁻¹ := by
  rw [mem_closedAnnulusAt, sub_zero] at hζ
  have hζ_pos : 0 < ‖ζ‖ := zero_lt_one.trans_le hζ.1; have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have htri : ‖ζ + ζ⁻¹‖ ≤ ‖ζ‖ + ‖ζ‖⁻¹ := by simpa [norm_inv] using norm_add_le ζ ζ⁻¹
  have hdiff : (R + R⁻¹) - (‖ζ‖ + ‖ζ‖⁻¹) = (R - ‖ζ‖) * (1 - 1 / (R * ‖ζ‖)) := by
    field_simp [hR_pos.ne', hζ_pos.ne']; ring
  have hprod_ge : 1 ≤ R * ‖ζ‖ := one_le_mul_of_one_le_of_one_le hR hζ.1
  linarith [mul_nonneg (sub_nonneg.mpr hζ.2)
    (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hprod_ge)).mpr hprod_ge))]

/-- Continuity on `closedAnnulusAt 0 1 R` and complex differentiability on `openAnnulusAt 0 1 R`
for `ζ ↦ g (c * (ζ + ζ⁻¹))`. -/
theorem analytic_comp_joukowsky {g : ℂ → ℂ} {c R : ℝ} (hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo (fun ζ : ℂ ↦ (c : ℂ) * (ζ + ζ⁻¹)) (closedAnnulusAt 0 1 R) (ball (0 : ℂ) 1)) :
    ContinuousOn (fun ζ : ℂ ↦ g ((c : ℂ) * (ζ + ζ⁻¹))) (closedAnnulusAt 0 1 R) ∧
      DifferentiableOn ℂ (fun ζ : ℂ ↦ g ((c : ℂ) * (ζ + ζ⁻¹))) (openAnnulusAt 0 1 R) := by
  have hne : ∀ ζ ∈ closedAnnulusAt 0 1 R, ζ ≠ 0 := fun ζ hζ ↦ by
    rw [mem_closedAnnulusAt, sub_zero] at hζ; exact norm_pos_iff.mp (zero_lt_one.trans_le hζ.1)
  refine ⟨hg_an.continuousOn.comp
    (continuousOn_const.mul (continuousOn_id.add (continuousOn_id.inv₀ hne))) hmaps,
    hg_an.differentiableOn.comp ((DifferentiableOn.add differentiableOn_id (differentiableOn_id.inv
      fun ζ hζ ↦ hne ζ (openAnnulusAt_subset_closedAnnulusAt 0 1 R hζ))).const_mul _)
      (hmaps.mono_left (openAnnulusAt_subset_closedAnnulusAt 0 1 R))⟩

/-- Complex Joukowsky three-circles interpolation on `Metric.ball 0 (1 / 30)` for functions
analytic on `Metric.ball 0 1`, bounded by `B` on `Metric.ball 0 1` and by `m` on
`[-1 / 2, 1 / 2]`. -/
theorem norm_le_rpow_of_bdd_ball_complex {H : ℂ → ℂ} {B m : ℝ} {y : ℂ}
    (hH_an : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (hB_pos : 0 < B)
    (hH_bdd : ∀ z ∈ ball (0 : ℂ) 1, ‖H z‖ ≤ B) (hm_pos : 0 < m) (hm_le : m ≤ B)
    (hHm : ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖H (x : ℂ)‖ ≤ m) (hy : y ∈ ball (0 : ℂ) (1 / 30)) :
    ‖H y‖ ≤ m ^ (Real.log (3 / 2) / Real.log 2) * B ^ (1 - Real.log (3 / 2) / Real.log 2) := by
  rw [mem_ball_zero_iff] at hy; let w : ℂ := ((5 / 2 : ℝ) : ℂ) * y
  have hw_norm : ‖w‖ < 1 / 12 := by
    dsimp [w]; rw [norm_mul, norm_ofReal_pos (by norm_num)]; linarith
  have h1w_slit : (1 : ℂ) - w ^ 2 ∈ slitPlane := by
    have hneg : ‖-w ^ 2‖ < 1 := by rw [norm_neg, norm_pow]; nlinarith [norm_nonneg w]
    simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one hneg
  let s : ℂ := ((1 : ℂ) - w ^ 2) ^ (1 / 2 : ℂ)
  have hs_sq : s ^ 2 = 1 - w ^ 2 := by dsimp [s]; rw [← Complex.cpow_nat_mul]; norm_num
  let d : ℂ := I * s; let ζ₁ : ℂ := w + d; let ζ₂ : ℂ := w - d
  have hd_sq : d ^ 2 = w ^ 2 - 1 := by dsimp [d]; rw [mul_pow, I_sq, hs_sq]; ring
  have hζ_prod : ζ₁ * ζ₂ = 1 := by dsimp [ζ₁, ζ₂]; linear_combination -hd_sq
  have hζ_sum : ζ₁ + ζ₂ = 2 * w := by dsimp [ζ₁, ζ₂]; ring
  have h1_le_mul : 1 ≤ ‖ζ₁‖ * ‖ζ₂‖ := by rw [← norm_mul, hζ_prod, norm_one]
  obtain ⟨ζ, hζ_ge, hζ_inv_sum⟩ : ∃ ζ : ℂ, 1 ≤ ‖ζ‖ ∧ ζ + ζ⁻¹ = 2 * w := by
    by_cases h1 : 1 ≤ ‖ζ₁‖
    · exact ⟨ζ₁, h1, by rw [inv_eq_of_mul_eq_one_right hζ_prod, hζ_sum]⟩
    · push Not at h1; exact ⟨ζ₂, by nlinarith [norm_nonneg ζ₁, norm_nonneg ζ₂],
        by rw [inv_eq_of_mul_eq_one_right (by rw [mul_comm, hζ_prod]), add_comm, hζ_sum]⟩
  have hζ_pos : 0 < ‖ζ‖ := zero_lt_one.trans_le hζ_ge
  have hζ_le : ‖ζ‖ ≤ 4 / 3 := by
    have hsub : ‖ζ‖ - ‖ζ‖⁻¹ ≤ ‖ζ + ζ⁻¹‖ := by simpa [norm_inv] using norm_sub_norm_le ζ (-ζ⁻¹)
    have h2w : ‖ζ + ζ⁻¹‖ ≤ 1 / 6 := by rw [hζ_inv_sum, norm_mul, norm_ofNat]; linarith
    have h1 := mul_le_mul_of_nonneg_right (hsub.trans h2w) hζ_pos.le
    have hid : (‖ζ‖ - ‖ζ‖⁻¹) * ‖ζ‖ = ‖ζ‖ ^ 2 - 1 := by field_simp [hζ_pos.ne']
    nlinarith
  let ψ : ℂ → ℂ := fun z ↦ ((1 / 5 : ℝ) : ℂ) * (z + z⁻¹)
  have hψ_maps : MapsTo ψ (closedAnnulusAt 0 1 2) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]; dsimp [ψ]; rw [norm_mul, norm_ofReal_pos (by norm_num)]
    linarith [joukowsky_norm_le_of_mem_closedAnnulusAt (by norm_num) hz]
  obtain ⟨hh_cont, hh_diff⟩ := analytic_comp_joukowsky hH_an hψ_maps
  let h : ℂ → ℂ := fun z ↦ H (ψ z)
  have hh_inner : ∀ z ∈ sphere (0 : ℂ) 1, ‖h z‖ ≤ m := fun z hz ↦ by
    dsimp [h, ψ]; rw [joukowsky_unit_sphere hz,
      show ((1 / 5 : ℝ) : ℂ) * ((2 * z.re : ℝ) : ℂ) = (((2 / 5) * z.re : ℝ) : ℂ) from by
        push_cast; ring]
    apply hHm; rw [mem_sphere_zero_iff_norm] at hz
    have hre := abs_le.mp (hz ▸ Complex.abs_re_le_norm z); constructor <;> nlinarith
  have hh_outer : ∀ z ∈ sphere (0 : ℂ) 2, ‖h z‖ ≤ B := fun z hz ↦
    hH_bdd _ (hψ_maps (sphere_subset_closedAnnulusAt ⟨by norm_num, le_rfl⟩ hz))
  have hh_ζ : h ζ = H y := by dsimp [h, ψ]; rw [hζ_inv_sum]; dsimp [w]; congr 1; push_cast; ring
  have h3c := norm_le_rpow_annulusExponent zero_lt_one (by norm_num : (1 : ℝ) < 2) hh_cont hh_diff
    hh_inner hh_outer (by rw [mem_closedAnnulusAt, sub_zero]; exact ⟨hζ_ge, by linarith⟩)
  change ‖h ζ‖ ≤ _ at h3c; rw [hh_ζ, sub_zero] at h3c
  let η : ℝ := Real.log (3 / 2) / Real.log 2; let θ : ℝ := annulusExponent 1 2 ‖ζ‖
  have h1θ_ge : η ≤ 1 - θ := by
    rw [show 1 - θ = Real.log (2 / ‖ζ‖) / Real.log 2 by
      dsimp [θ]; rw [annulusExponent_def, div_one, div_one,
        one_sub_div (Real.log_pos (by norm_num)).ne', Real.log_div (by norm_num) hζ_pos.ne']]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by norm_num) ((le_div_iff₀ hζ_pos).mpr (by linarith)))
      (Real.log_nonneg (by norm_num))
  have hratio_le : (m / B) ^ (1 - θ) ≤ (m / B) ^ η :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hm_pos hB_pos) ((div_le_one hB_pos).mpr hm_le) h1θ_ge
  have hrew : ∀ x : ℝ, m ^ x * B ^ (1 - x) = (m / B) ^ x * B := fun x ↦ by
    rw [Real.div_rpow hm_pos.le hB_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hB_pos.le, mul_assoc, ← Real.rpow_add_one hB_pos.ne', neg_add_eq_sub]
  calc ‖H y‖ ≤ m ^ (1 - θ) * B ^ θ := h3c
    _ = m ^ (1 - θ) * B ^ (1 - (1 - θ)) := by rw [sub_sub_cancel]
    _ = (m / B) ^ (1 - θ) * B := hrew (1 - θ)
    _ ≤ (m / B) ^ η * B := mul_le_mul_of_nonneg_right hratio_le hB_pos.le
    _ = m ^ η * B ^ (1 - η) := (hrew η).symm

/-! ### Conformal map onto the open right half-disk -/

/-- Conformal map from `Metric.ball 0 1` onto the open right half-disk
`{w : ℂ | 0 < w.re ∧ ‖w‖ < 1}` sending `1 ↦ 1`, `-1 ↦ 0`, and `0 ↦ √2 - 1`. -/
@[expose] noncomputable def slitHalfDiskMap (ζ : ℂ) : ℂ :=
  let q := ((1 : ℂ) - ζ) / (1 + ζ); (1 + q ^ 2) ^ (1 / 2 : ℂ) - q

/-- Unfolding equation for `Complex.slitHalfDiskMap`. -/
theorem slitHalfDiskMap_def : slitHalfDiskMap =
    fun ζ ↦ let q := ((1 : ℂ) - ζ) / (1 + ζ); (1 + q ^ 2) ^ (1 / 2 : ℂ) - q := rfl

/-- Pointwise evaluation formula for `Complex.slitHalfDiskMap`. -/
theorem slitHalfDiskMap_apply (ζ : ℂ) : slitHalfDiskMap ζ =
    let q := ((1 : ℂ) - ζ) / (1 + ζ); (1 + q ^ 2) ^ (1 / 2 : ℂ) - q := rfl

private lemma one_add_sq_mem_slitPlane_of_re_pos {q : ℂ} (hq : 0 < q.re) :
    (1 : ℂ) + q ^ 2 ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]; by_cases him : q.im = 0
  · left; simp [sq, him]; nlinarith
  · right; simp only [sq, add_im, one_im, mul_im, zero_add]
    intro h0; rcases mul_eq_zero.mp (by linarith : q.re * q.im = 0) with h1 | h2
    · exact hq.ne' h1
    · exact him h2

private lemma sqrt_one_add_sq_props {q : ℂ} (hq : 0 < q.re) :
    let s := ((1 : ℂ) + q ^ 2) ^ (1 / 2 : ℂ)
    s ^ 2 = 1 + q ^ 2 ∧ q.re < s.re ∧ 0 ≤ s.im * q.im := by
  intro s
  have hne : (1 : ℂ) + q ^ 2 ≠ 0 := slitPlane_ne_zero (one_add_sq_mem_slitPlane_of_re_pos hq)
  have hsq : s ^ 2 = 1 + q ^ 2 := by dsimp [s]; rw [← Complex.cpow_nat_mul]; norm_num
  have harg_le : |(Complex.log ((1 : ℂ) + q ^ 2)).im| ≤ Real.pi :=
    abs_le.mpr ⟨(Complex.neg_pi_lt_log_im _).le, Complex.log_im_le_pi _⟩
  have hs_re_nonneg : 0 ≤ s.re := by
    dsimp [s]; rw [Complex.cpow_def_of_ne_zero hne, Complex.exp_re, Complex.mul_re]; norm_num
    exact mul_nonneg (Real.exp_nonneg _) (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [(abs_le.mp harg_le).1], by linarith [(abs_le.mp harg_le).2]⟩)
  have hre_eq : s.re ^ 2 - s.im ^ 2 = 1 + q.re ^ 2 - q.im ^ 2 := by
    have h := congrArg Complex.re hsq; simp only [sq, mul_re, add_re, one_re] at h; linarith
  have him_eq : s.re * s.im = q.re * q.im := by
    have h := congrArg Complex.im hsq; simp only [sq, mul_im, add_im, one_im] at h; linarith
  have hs_re_ne : s.re ≠ 0 := fun hs0 ↦ by
    have hqim : q.im = 0 := (mul_eq_zero.mp (by rw [← him_eq, hs0, zero_mul])).resolve_left hq.ne'
    rw [hs0, hqim] at hre_eq; nlinarith
  have hs_re_pos : 0 < s.re := lt_of_le_of_ne hs_re_nonneg hs_re_ne.symm
  have hid : (s.re ^ 2 - q.re ^ 2) * (s.re ^ 2 + q.im ^ 2) = s.re ^ 2 := by
    linear_combination s.re ^ 2 * hre_eq + (s.re * s.im + q.re * q.im) * him_eq
  have hsq_gt : q.re ^ 2 < s.re ^ 2 := by nlinarith [sq_pos_of_pos hs_re_pos, sq_nonneg q.im]
  have him_nonneg : 0 ≤ s.im * q.im := by
    have hprod : (s.re * q.re) * (s.im * q.im) = (q.re * q.im) ^ 2 := by
      linear_combination (q.re * q.im) * him_eq
    nlinarith [mul_pos hs_re_pos hq, sq_nonneg (q.re * q.im)]
  exact ⟨hsq, by nlinarith, him_nonneg⟩

private lemma one_add_ne_zero_of_mem_ball {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    (1 : ℂ) + ζ ≠ 0 := by
  rw [mem_ball_zero_iff] at hζ; intro h0
  have hnorm : ‖ζ‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
  linarith

private lemma cayley_re_eq {ζ : ℂ} :
    (((1 : ℂ) - ζ) / (1 + ζ)).re = (1 - ‖ζ‖ ^ 2) / normSq ((1 : ℂ) + ζ) := by
  rw [div_re, add_re, one_re, add_im, one_im, sub_re, one_re, sub_im, one_im,
    ← normSq_eq_norm_sq, normSq_apply]; simp only [normSq_apply]; ring

/-- Analyticity of `Complex.slitHalfDiskMap` on `Metric.ball 0 1`. -/
theorem analyticOnNhd_slitHalfDiskMap : AnalyticOnNhd ℂ slitHalfDiskMap (ball (0 : ℂ) 1) := by
  intro ζ hζ; have hden_ne := one_add_ne_zero_of_mem_ball hζ
  have hq_an : AnalyticAt ℂ (fun z : ℂ ↦ ((1 : ℂ) - z) / (1 + z)) ζ :=
    AnalyticAt.div (AnalyticAt.sub analyticAt_const analyticAt_id)
      (AnalyticAt.add analyticAt_const analyticAt_id) hden_ne
  have hq_re : 0 < (((1 : ℂ) - ζ) / (1 + ζ)).re := by
    rw [cayley_re_eq]; rw [mem_ball_zero_iff] at hζ
    exact div_pos (by nlinarith [norm_nonneg ζ]) (normSq_pos.mpr hden_ne)
  exact ((analyticAt_const.add (hq_an.pow 2)).cpow analyticAt_const
    (one_add_sq_mem_slitPlane_of_re_pos hq_re)).sub hq_an

/-- Mapping and boundary-distortion properties of `Complex.slitHalfDiskMap` on
`Metric.ball 0 1`. -/
theorem slitHalfDiskMap_props {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    let w := slitHalfDiskMap ζ; 0 < w.re ∧ ‖w‖ < 1 ∧ (1 - ‖ζ‖) / 8 ≤ 1 - ‖w‖ ^ 2 := by
  intro w; have hden_ne := one_add_ne_zero_of_mem_ball hζ; rw [mem_ball_zero_iff] at hζ
  let q := ((1 : ℂ) - ζ) / (1 + ζ); have hden_pos := normSq_pos.mpr hden_ne
  have hq_re : 0 < q.re := by
    dsimp [q]; rw [cayley_re_eq]; exact div_pos (by nlinarith [norm_nonneg ζ]) hden_pos
  obtain ⟨hs_sq, hs_gt, _⟩ := sqrt_one_add_sq_props hq_re
  let s := ((1 : ℂ) + q ^ 2) ^ (1 / 2 : ℂ)
  have hw_re_pos : 0 < w.re := by change (s - q).re > 0; rw [sub_re]; linarith
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hw_re_pos; exact lt_irrefl 0 hw_re_pos
  have hprod_one : w * (s + q) = 1 := by change (s - q) * (s + q) = 1; linear_combination hs_sq
  have hdiff_eq : w⁻¹ - w = 2 * q := by
    rw [inv_eq_of_mul_eq_one_right hprod_one]; change s + q - (s - q) = 2 * q; ring
  have hre_diff : w.re / normSq w - w.re = 2 * q.re := by
    have h := congrArg Complex.re hdiff_eq
    simp only [sub_re, inv_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at h; exact h
  have hns_pos : 0 < normSq w := normSq_pos.mpr hw_ne
  have hmul : w.re * (1 - normSq w) = 2 * q.re * normSq w := by
    have h := congrArg (fun x : ℝ ↦ x * normSq w) hre_diff
    rw [sub_mul, div_mul_cancel₀ _ hns_pos.ne'] at h; linarith
  have hns_lt : normSq w < 1 := by nlinarith [mul_pos hq_re hns_pos]
  have hw_norm_lt : ‖w‖ < 1 := by
    have hsq : ‖w‖ ^ 2 < 1 := by rwa [← normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hq_re_ge : (1 - ‖ζ‖) / 4 ≤ q.re := by
    dsimp [q]; rw [cayley_re_eq]
    have hden_le : normSq ((1 : ℂ) + ζ) ≤ 4 := by
      rw [normSq_eq_norm_sq]
      have h1 : ‖(1 : ℂ) + ζ‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      nlinarith [norm_nonneg ((1 : ℂ) + ζ)]
    calc (1 - ‖ζ‖) / 4 ≤ (1 - ‖ζ‖ ^ 2) / 4 := by gcongr; nlinarith [norm_nonneg ζ]
      _ ≤ (1 - ‖ζ‖ ^ 2) / normSq ((1 : ℂ) + ζ) :=
        div_le_div_of_nonneg_left (by nlinarith [norm_nonneg ζ]) hden_pos hden_le
  have h1w_ge : (1 - ‖ζ‖) / 8 ≤ 1 - ‖w‖ ^ 2 := by
    rw [← normSq_eq_norm_sq]; by_cases hns_half : normSq w ≤ 1 / 4
    · linarith [norm_nonneg ζ]
    · push Not at hns_half; have hwre_le : w.re ≤ 1 := (Complex.re_le_norm w).trans hw_norm_lt.le
      nlinarith
  exact ⟨hw_re_pos, hw_norm_lt, h1w_ge⟩

/-- Contraction bound `‖slitHalfDiskMap ζ‖ ≤ 1 / 35` near the corner `ζ = -1`. -/
theorem norm_slitHalfDiskMap_le_of_near_neg_one {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1)
    (hnear : ‖(1 : ℂ) + ζ‖ ≤ 1 / 18) : ‖slitHalfDiskMap ζ‖ ≤ 1 / 35 := by
  have hden_ne := one_add_ne_zero_of_mem_ball hζ
  have hden_pos : 0 < ‖(1 : ℂ) + ζ‖ := norm_pos_iff.mpr hden_ne
  have hnum_ge : 35 / 18 ≤ ‖(1 : ℂ) - ζ‖ := by
    have hsub := norm_sub_norm_le (2 : ℂ) ((1 : ℂ) + ζ)
    rw [show (2 : ℂ) - ((1 : ℂ) + ζ) = (1 : ℂ) - ζ by ring, norm_ofNat] at hsub; linarith
  let q := ((1 : ℂ) - ζ) / (1 + ζ)
  have hq_ge : 35 ≤ ‖q‖ := by dsimp [q]; rw [norm_div, le_div_iff₀ hden_pos]; linarith
  have hden_re : 0 < q.re := by
    dsimp [q]; rw [cayley_re_eq]; rw [mem_ball_zero_iff] at hζ
    exact div_pos (by nlinarith [norm_nonneg ζ]) (normSq_pos.mpr hden_ne)
  obtain ⟨hs_sq, hs_gt, him_nonneg⟩ := sqrt_one_add_sq_props hden_re
  let s := ((1 : ℂ) + q ^ 2) ^ (1 / 2 : ℂ)
  have hprod_one : slitHalfDiskMap ζ * (s + q) = 1 := by
    change (s - q) * (s + q) = 1; linear_combination hs_sq
  have hsq_ge : ‖q‖ ^ 2 ≤ ‖s + q‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, add_re, add_im]
    nlinarith [sq_nonneg s.re, sq_nonneg s.im, mul_pos (by linarith : 0 < s.re) hden_re]
  have hnorm_ge : 35 ≤ ‖s + q‖ := by
    have : ‖q‖ ≤ ‖s + q‖ := by nlinarith [norm_nonneg q, norm_nonneg (s + q)]
    linarith
  have hmul_norm : ‖slitHalfDiskMap ζ‖ * ‖s + q‖ = 1 := by rw [← norm_mul, hprod_one, norm_one]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 35)]; nlinarith [norm_nonneg (slitHalfDiskMap ζ)]

/-- Existence and location of the real preimage `ζ₀` satisfying
`slitHalfDiskMap ζ₀ = √a` for `1 / 2 < a < 1`. -/
theorem exists_slitHalfDiskMap_eq_sqrt {a : ℝ} (ha_gt : 1 / 2 < a) (ha_lt : a < 1) :
    ∃ ζ₀ : ℝ, 1 - (3 / 2) * (1 - a) ≤ ζ₀ ∧ ζ₀ ≤ 1 - (2 / 3) * (1 - a) ∧
      slitHalfDiskMap (ζ₀ : ℂ) = (Real.sqrt a : ℂ) := by
  let w₀ : ℝ := Real.sqrt a; have hw₀_pos : 0 < w₀ := Real.sqrt_pos.mpr (by linarith)
  have hw₀_sq : w₀ ^ 2 = a := Real.sq_sqrt (by linarith)
  have ⟨hw₀_gt, hw₀_lt⟩ : (2 / 3 < w₀) ∧ (w₀ < 1) := ⟨by nlinarith, by nlinarith⟩
  let q₀ : ℝ := (1 - a) / (2 * w₀); have hq₀_pos : 0 < q₀ := div_pos (by linarith) (by positivity)
  have hq₀_lt : q₀ < 3 / 8 := by dsimp [q₀]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have h2q₀_eq : 2 * q₀ = (1 - a) / w₀ := by dsimp [q₀]; field_simp [hw₀_pos.ne']
  let ζ₀ : ℝ := (1 - q₀) / (1 + q₀)
  have hζ₀_id : ζ₀ = 1 - 2 * q₀ / (1 + q₀) := by
    dsimp [ζ₀]; field_simp [(by linarith : 1 + q₀ ≠ 0)]; ring
  refine ⟨ζ₀, ?_, ?_, ?_⟩
  · have h2q : 2 * q₀ ≤ (3 / 2) * (1 - a) := by rw [h2q₀_eq, div_le_iff₀ hw₀_pos]; nlinarith
    have hstep : 2 * q₀ / (1 + q₀) ≤ (3 / 2) * (1 - a) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  · have h2q : 1 - a ≤ 2 * q₀ := by rw [h2q₀_eq, le_div_iff₀ hw₀_pos]; nlinarith
    have hstep : (2 / 3) * (1 - a) ≤ 2 * q₀ / (1 + q₀) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  · dsimp [slitHalfDiskMap]; have hq_eq : ((1 : ℂ) - (ζ₀ : ℂ)) / (1 + (ζ₀ : ℂ)) = (q₀ : ℂ) := by
      have hden : (1 : ℝ) + ζ₀ ≠ 0 := by
        have : 1 + ζ₀ = 2 / (1 + q₀) := by
          dsimp [ζ₀]; field_simp [(by linarith : 1 + q₀ ≠ 0)]; ring
        linarith [show (0 : ℝ) < 2 / (1 + q₀) by positivity]
      rw [← ofReal_one, ← ofReal_sub, ← ofReal_add, ← ofReal_div, ofReal_inj]
      dsimp [ζ₀]; field_simp [(by linarith : 1 + q₀ ≠ 0)]; ring
    rw [hq_eq]; let r : ℝ := (1 + a) / (2 * w₀)
    have hr_pos : 0 < r := div_pos (by linarith) (by positivity)
    have hsq_id : (1 : ℝ) + q₀ ^ 2 = r ^ 2 := by
      dsimp [q₀, r]; field_simp [hw₀_pos.ne']; nlinarith [hw₀_sq]
    have hbase : (1 : ℂ) + (q₀ : ℂ) ^ 2 = (((r ^ 2 : ℝ)) : ℂ) := by
      rw [← ofReal_one, ← ofReal_pow, ← ofReal_add, hsq_id]
    have hsqrt_r : (((r ^ 2 : ℝ)) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (r : ℂ) := by
      rw [← Complex.ofReal_cpow (sq_nonneg r), ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
      norm_num
    rw [hbase, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, hsqrt_r, ← ofReal_sub,
      ofReal_inj]
    dsimp [r, q₀]; field_simp [hw₀_pos.ne']; nlinarith [hw₀_sq]

/-! ### Zero-free circles and Poisson--Jensen harmonic majorization -/

private lemma closedBall_subset_ball_of_lt {r R₀ : ℝ} (hr : r < R₀) :
    closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) R₀ := fun z hz ↦ by
  rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; linarith

private lemma continuousOn_log_norm_sphere {F : ℂ → ℂ} {R₀ r : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) R₀)) (hr : r < R₀)
    (hne : ∀ ζ ∈ sphere (0 : ℂ) r, F ζ ≠ 0) :
    ContinuousOn (fun ζ ↦ Real.log ‖F ζ‖) (sphere (0 : ℂ) r) :=
  ContinuousOn.log (continuous_norm.comp_continuousOn (hF.continuousOn.mono
    (fun _ hζ ↦ closedBall_subset_ball_of_lt hr (sphere_subset_closedBall hζ))))
    (fun ζ hζ ↦ norm_ne_zero_iff.mpr (hne ζ hζ))

private lemma norm_exp_I_mul_sub_one_le (t : ℝ) : ‖exp ((t : ℂ) * I) - 1‖ ≤ 2 * |t| := by
  by_cases ht : |t| ≤ 1
  · have hcos := Real.one_sub_sq_div_two_le_cos (x := t); have hcos_le := Real.cos_le_one t
    have hsq : ‖exp ((t : ℂ) * I) - 1‖ ^ 2 ≤ (2 * |t|) ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp only [sub_re, sub_im, one_re, one_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      have h2 : Real.sin t ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs t, ← sq_abs (Real.sin t)]
        exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
      have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      nlinarith [sq_abs t, sq_nonneg t, sq_nonneg (Real.cos t - 1)]
    nlinarith [norm_nonneg (exp ((t : ℂ) * I) - 1), abs_nonneg t]
  · push Not at ht
    calc ‖exp ((t : ℂ) * I) - 1‖ ≤ ‖exp ((t : ℂ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
      _ ≤ 2 * |t| := by linarith

/-- Every open radial interval `(r₁, r₂)` inside `[0, R₀)` contains a radius `r` whose circle
`Metric.sphere 0 r` avoids the zeros of a non-identically-zero function analytic on
`Metric.ball 0 R₀`. -/
theorem exists_zero_free_radius {F : ℂ → ℂ} {R₀ r₁ r₂ z₀ : ℝ}
    (hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) R₀)) (hr₁₂ : r₁ < r₂) (hr₂_lt : r₂ < R₀)
    (hz₀_lt : |z₀| < R₀) (hFz₀ : F (z₀ : ℂ) ≠ 0) :
    ∃ r ∈ Ioo r₁ r₂, ∀ ζ ∈ sphere (0 : ℂ) r, F ζ ≠ 0 := by
  let Z : Set ℂ := {u ∈ closedBall (0 : ℂ) r₂ | F u = 0}
  have hZ_fin : Z.Finite := by
    by_contra hZ_inf
    obtain ⟨w₀, hw₀_cb, hw₀_acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hZ_inf
      (isCompact_closedBall (0 : ℂ) r₂) (fun _ h ↦ h.1)
    rw [accPt_iff_frequently_nhdsNE] at hw₀_acc
    have hzero := hF_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) R₀).isPreconnected (closedBall_subset_ball_of_lt hr₂_lt hw₀_cb)
      (hw₀_acc.mono fun _ h ↦ h.2)
    exact hFz₀ (hzero (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact hz₀_lt))
  obtain ⟨r, hr_ioo, hr_nmem⟩ := ((Set.Ioo_infinite hr₁₂).sdiff (hZ_fin.image norm)).nonempty
  refine ⟨r, hr_ioo, fun ζ hζ hF0 ↦ ?_⟩
  rw [mem_sphere_zero_iff_norm] at hζ
  exact hr_nmem ⟨ζ, ⟨by rw [mem_closedBall_zero_iff, hζ]; exact hr_ioo.2.le, hF0⟩, hζ⟩

/-- Poisson--Jensen harmonic majorization for a function analytic on `Metric.ball 0 R₀` with no
zeros on `Metric.sphere 0 r`. -/
theorem poisson_jensen_le_planarPoissonIntegral {F : ℂ → ℂ} {R₀ r : ℝ} {w : ℂ}
    (hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) R₀)) (hr_pos : 0 < r) (hr_lt : r < R₀)
    (hF_sph_ne : ∀ ζ ∈ sphere (0 : ℂ) r, F ζ ≠ 0) (hw : w ∈ ball (0 : ℂ) r) (hFw : F w ≠ 0) :
    Real.log ‖F w‖ ≤ TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖F ζ‖) 0 r w := by
  have hcb_sub := closedBall_subset_ball_of_lt hr_lt
  have hntop : ∀ u ∈ closedBall (0 : ℂ) r, meromorphicOrderAt F u ≠ ⊤ := fun u hu htop ↦ by
    have han := hF_an u (hcb_sub hu); rw [han.meromorphicOrderAt_eq, ENat.map_eq_top_iff] at htop
    exact hFw (hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) R₀).isPreconnected (hcb_sub hu) (analyticOrderAt_eq_top.mp htop)
      (hcb_sub (ball_subset_closedBall hw)))
  set D := MeromorphicOn.divisor F (closedBall (0 : ℂ) r)
  have hsph : ∀ ζ ∈ sphere (0 : ℂ) r, D ζ = 0 := fun ζ hζ ↦ by
    have han := hF_an ζ (hcb_sub (sphere_subset_closedBall hζ))
    have hord : meromorphicOrderAt F ζ = 0 := by
      rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr (hF_sph_ne ζ hζ)]; rfl
    rw [MeromorphicOn.divisor_apply (hF_an.mono hcb_sub).meromorphicOn
      (sphere_subset_closedBall hζ), hord]; rfl
  have hpj := ValueDistribution.poisson_jensen_formula hr_pos (hF_an.mono hcb_sub).meromorphicOn
    hntop hsph hw (hF_an w (hcb_sub (ball_subset_closedBall hw))) hFw
  have hD_fin : D.support.Finite := D.finiteSupport (isCompact_closedBall 0 r)
  set S : Finset ℂ := hD_fin.toFinset
  have hS_ball : ∀ u ∈ S, u ∈ ball (0 : ℂ) r := fun u hu ↦ mem_ball_zero_iff.mpr <| lt_of_le_of_ne
    (mem_closedBall_zero_iff.mp (D.supportWithinDomain (hD_fin.mem_toFinset.mp hu)))
    fun heq ↦ hD_fin.mem_toFinset.mp hu (hsph u (mem_sphere_zero_iff_norm.mpr heq))
  have hsum_eq : ∑ᶠ u ∈ ball (0 : ℂ) r,
      (D u : ℝ) * Real.log ‖ValueDistribution.blaschkeFactor r u w‖ =
      ∑ u ∈ S, (D u : ℝ) * Real.log ‖ValueDistribution.blaschkeFactor r u w‖ := by
    refine finsum_mem_eq_sum_of_subset _ (fun u hu ↦ ?_) (fun u hu ↦ hS_ball u hu)
    simp only [Set.mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at hu
    exact hD_fin.mem_toFinset.mpr hu.2.1
  have hsum_nonpos : ∑ᶠ u ∈ ball (0 : ℂ) r,
      (D u : ℝ) * Real.log ‖ValueDistribution.blaschkeFactor r u w‖ ≤ 0 := by
    rw [hsum_eq]; refine Finset.sum_nonpos fun u hu ↦ ?_
    have hu_cb : u ∈ closedBall (0 : ℂ) r := ball_subset_closedBall (hS_ball u hu)
    have hdiv_nonneg : 0 ≤ (D u : ℝ) := Int.cast_nonneg <| by
      rw [MeromorphicOn.divisor_apply (hF_an.mono hcb_sub).meromorphicOn hu_cb]
      exact WithTop.untop₀_nonneg.mpr (hF_an u (hcb_sub hu_cb)).meromorphicOrderAt_nonneg
    have hbf_le := ValueDistribution.norm_blaschkeFactor_le_one_of_mem_closedBall hr_pos
      (mem_ball_zero_iff.mp (hS_ball u hu)) (mem_closedBall_zero_iff.mp (ball_subset_closedBall
          hw))
    exact mul_nonpos_of_nonneg_of_nonpos hdiv_nonneg (Real.log_nonpos (norm_nonneg _) hbf_le)
  linarith

private lemma uIcc_subset_two_pi {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2 * Real.pi) :
    Set.uIcc x y ⊆ Set.uIcc 0 (2 * Real.pi) := by
  rw [Set.uIcc_of_le hxy, Set.uIcc_of_le Real.two_pi_pos.le]; exact Set.Icc_subset_Icc hx hy

private lemma integral_split_two_pi {f : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi))
    {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ 2 * Real.pi) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ =
      (∫ θ in (0 : ℝ)..a₁, f θ) + (∫ θ in a₁..a₂, f θ) + (∫ θ in a₂..(2 * Real.pi), f θ) := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (uIcc_subset_two_pi le_rfl ha₁ (ha₁₂.trans ha₂)))
    (hf.mono_set (uIcc_subset_two_pi ha₁ ha₁₂ ha₂))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (uIcc_subset_two_pi le_rfl (ha₁.trans ha₁₂) ha₂))
    (hf.mono_set (uIcc_subset_two_pi (ha₁.trans ha₁₂) ha₂ le_rfl))
  linarith

private lemma log_div_sq_le {c b : ℝ} (hc : 0 < c) (hb_pos : 0 < b) (hb_le1 : b ≤ 1) :
    Real.log (c / b ^ 2) ≤ Real.log c + 2 / b ∧ Real.log (2 / b ^ 2) ≤ 3 / b := by
  have hinv : Real.log b⁻¹ ≤ 1 / b := by
    rw [inv_eq_one_div]; have := Real.log_le_sub_one_of_pos (one_div_pos.mpr hb_pos); linarith
  have hneg : -Real.log b ≤ 1 / b := by rwa [← Real.log_inv]
  have h2div : 2 * (1 / b) = 2 / b := by ring
  have h3div : 3 * (1 / b) = 3 / b := by ring
  have h1 : Real.log (c / b ^ 2) ≤ Real.log c + 2 / b := by
    rw [Real.log_div hc.ne' (by positivity), Real.log_pow]; push_cast; linarith [hneg, h2div]
  have h2 : Real.log 2 ≤ 1 / b := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hb1 : 1 ≤ 1 / b := (one_le_div hb_pos).mpr hb_le1; linarith
  have h3 : Real.log (2 / b ^ 2) ≤ 3 / b := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]; push_cast
    linarith [h2, hneg, h3div]
  exact ⟨h1, h3⟩

private lemma intervalIntegrable_log_quad {b : ℝ} (hb_pos : 0 < b) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.log (128 / ((θ - Real.pi) ^ 2 + b ^ 2)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
  (Continuous.log (continuous_const.div ((continuous_id.sub continuous_const).pow 2 |>.add
    continuous_const) (fun _ ↦ (by positivity : 0 < (_ - Real.pi) ^ 2 + b ^ 2).ne'))
    (fun _ ↦ (div_pos (by norm_num)
      (by positivity : 0 < (_ - Real.pi) ^ 2 + b ^ 2)).ne')).intervalIntegrable 0 (2 * Real.pi)

private lemma poissonKernel_zero_real_nonneg {r x : ℝ} (hx : 0 < x) (hxr : x < r) (θ : ℝ) :
    0 ≤ poissonKernel 0 (x : ℂ) (circleMap 0 r θ) := by
  apply TauCeti.poissonKernel_nonneg
  rw [sub_zero, sub_zero, norm_circleMap_zero, abs_of_pos (hx.trans hxr), norm_ofReal_pos hx]
  linarith

private lemma poissonKernel_zero_real_le_four {r x : ℝ} (hx : 0 < x) (hdist : 1 / 4 ≤ r - x)
    (hsum : r + x ≤ 1) (θ : ℝ) : poissonKernel 0 (x : ℂ) (circleMap 0 r θ) ≤ 4 := by
  have hr_pos : 0 < r := by linarith
  rw [poissonKernel_def, sub_zero, sub_zero, norm_circleMap_zero, abs_of_pos hr_pos,
    norm_ofReal_pos hx]
  have hdist_ge : r - x ≤ ‖circleMap 0 r θ - (x : ℂ)‖ := by
    have hsub := norm_sub_norm_le (circleMap 0 r θ) (x : ℂ)
    rwa [norm_circleMap_zero, abs_of_pos hr_pos, norm_ofReal_pos hx] at hsub
  rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]; nlinarith

private lemma circleAverage_ge_of_arc {g : ℂ → ℝ} {r a₁ a₂ m : ℝ} (hr_pos : 0 < r)
    (hg_cont : ContinuousOn g (sphere (0 : ℂ) r)) (hg_nn : ∀ ζ ∈ sphere (0 : ℂ) r, 0 ≤ g ζ)
    (ha₁_ge : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂_le : a₂ ≤ 2 * Real.pi)
    (hm_le : ∀ θ ∈ Icc a₁ a₂, m ≤ g (circleMap 0 r θ)) :
    (2 * Real.pi)⁻¹ * ((a₂ - a₁) * m) ≤ Real.circleAverage g 0 r := by
  rw [Real.circleAverage_def, smul_eq_mul]; let gθ : ℝ → ℝ := fun θ ↦ g (circleMap 0 r θ)
  have hgθ_int : IntervalIntegrable gθ MeasureTheory.volume 0 (2 * Real.pi) :=
    (hg_cont.comp_continuous (continuous_circleMap 0 r)
      (fun θ ↦ circleMap_mem_sphere 0 hr_pos.le θ)).intervalIntegrable 0 (2 * Real.pi)
  have hsp := integral_split_two_pi hgθ_int ha₁_ge ha₁₂ ha₂_le
  have h1_nn : 0 ≤ ∫ θ in (0 : ℝ)..a₁, gθ θ :=
    intervalIntegral.integral_nonneg ha₁_ge fun θ _ ↦ hg_nn _ (circleMap_mem_sphere 0 hr_pos.le θ)
  have h3_nn : 0 ≤ ∫ θ in a₂..(2 * Real.pi), gθ θ :=
    intervalIntegral.integral_nonneg ha₂_le fun θ _ ↦ hg_nn _ (circleMap_mem_sphere 0 hr_pos.le θ)
  have h2_ge : (a₂ - a₁) * m ≤ ∫ θ in a₁..a₂, gθ θ := by
    have hmono := intervalIntegral.integral_mono_on ha₁₂ intervalIntegrable_const
      (hgθ_int.mono_set (uIcc_subset_two_pi ha₁_ge ha₁₂ ha₂_le)) hm_le
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr Real.two_pi_pos.le)

private lemma bounded_log_lens_integral {b : ℝ} (hb_pos : 0 < b) (hb_lt : b < 1 / 16) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (128 / ((θ - Real.pi) ^ 2 + b ^ 2)) ≤ 2100 := by
  let φ : ℝ → ℝ := fun θ ↦ Real.log (128 / ((θ - Real.pi) ^ 2 + b ^ 2))
  have hφ_int := intervalIntegrable_log_quad hb_pos
  let p₁ : ℝ := Real.pi - b; let p₂ : ℝ := Real.pi + b
  have hp₁_ge : 0 ≤ p₁ := by dsimp [p₁]; linarith [Real.pi_gt_three]
  have hp₁_le_p₂ : p₁ ≤ p₂ := by dsimp [p₁, p₂]; linarith
  have hp₂_le : p₂ ≤ 2 * Real.pi := by dsimp [p₂]; linarith [Real.pi_gt_three]
  have hsp := integral_split_two_pi hφ_int hp₁_ge hp₁_le_p₂ hp₂_le
  have hmid_le : ∫ θ in p₁..p₂, φ θ ≤ 20 := by
    have hpt : ∀ θ ∈ Icc p₁ p₂, φ θ ≤ Real.log 128 + 2 / b := fun θ _ ↦
      (Real.log_le_log (div_pos (by norm_num) (by positivity))
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith))).trans
        (log_div_sq_le (by norm_num) hb_pos (by linarith)).1
    have hmono := intervalIntegral.integral_mono_on hp₁_le_p₂
      (hφ_int.mono_set (uIcc_subset_two_pi hp₁_ge hp₁_le_p₂ hp₂_le)) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show p₂ - p₁ = 2 * b by dsimp [p₁, p₂]; ring] at hmono
    have hprod : (2 * b) * (Real.log 128 + 2 / b) = 2 * b * Real.log 128 + 4 := by
      field_simp [hb_pos.ne']; ring
    have hlog128 : Real.log 128 ≤ 128 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 128); linarith
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 128)]
  have htail : ∫ u in b..Real.pi, Real.log (128 / u ^ 2) ≤ 1040 := by
    have hpi_ge : b ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hcont : ContinuousOn (fun u : ℝ ↦ Real.log (128 / u ^ 2)) (Icc b Real.pi) :=
      ContinuousOn.log (continuousOn_const.div (continuousOn_id.pow 2)
        (fun u hu ↦ (sq_pos_of_pos (lt_of_lt_of_le hb_pos hu.1)).ne'))
        (fun u hu ↦ (div_pos (by norm_num) (sq_pos_of_pos (lt_of_lt_of_le hb_pos hu.1))).ne')
    have hderiv : ∀ t ∈ Set.uIcc b Real.pi,
        HasDerivAt (fun x : ℝ ↦ x * (Real.log (128 / x ^ 2) + 2)) (Real.log (128 / t ^ 2)) t := by
      intro t ht; rw [Set.uIcc_of_le hpi_ge] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hb_pos ht.1
      have hlog_deriv : HasDerivAt (fun x : ℝ ↦ Real.log (128 / x ^ 2)) (-(2 * t⁻¹)) t := by
        have hev : (fun x : ℝ ↦ Real.log (128 / x ^ 2)) =ᶠ[nhds t]
            (fun x : ℝ ↦ Real.log 128 - 2 * Real.log x) :=
          Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht_pos) fun x (hx : 0 < x) ↦ by
            rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        rw [hev.hasDerivAt_iff]; simpa using (hasDerivAt_const t (Real.log 128)).fun_sub
          ((Real.hasDerivAt_log ht_pos.ne').const_mul 2)
      have hprod := (hasDerivAt_id t).fun_mul (hlog_deriv.fun_add (hasDerivAt_const t 2))
      have hval : 1 * (Real.log (128 / t ^ 2) + 2) + id t * (-(2 * t⁻¹) + 0) =
          Real.log (128 / t ^ 2) := by dsimp [id]; field_simp [ht_pos.ne']; ring
      rwa [hval] at hprod
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hpi_ge)]
    have hpi_log : Real.log (128 / Real.pi ^ 2) ≤ Real.log 128 := Real.log_le_log (by positivity)
      (div_le_self (by norm_num) (one_le_pow₀ (by linarith [Real.pi_gt_three])))
    have hb_log : 0 ≤ Real.log (128 / b ^ 2) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith))
    have hlog128 : Real.log 128 ≤ 128 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 128); linarith
    nlinarith [Real.pi_lt_four]
  have hright_le : ∫ θ in p₂..(2 * Real.pi), φ θ ≤ 1040 := by
    have hpos_r : ∀ θ ∈ Icc p₂ (2 * Real.pi), 0 < θ - Real.pi := fun θ hθ ↦ by
      have := hθ.1; dsimp [p₂] at this; linarith
    have hcont_r : ContinuousOn (fun θ : ℝ ↦ Real.log (128 / (θ - Real.pi) ^ 2))
        (Icc p₂ (2 * Real.pi)) :=
      ContinuousOn.log (continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
        (fun θ hθ ↦ (sq_pos_of_pos (hpos_r θ hθ)).ne'))
        (fun θ hθ ↦ (div_pos (by norm_num) (sq_pos_of_pos (hpos_r θ hθ))).ne')
    have hmono := intervalIntegral.integral_mono_on hp₂_le
      (hφ_int.mono_set (uIcc_subset_two_pi (hp₁_ge.trans hp₁_le_p₂) hp₂_le le_rfl))
      (hcont_r.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hp₂_le) (fun θ hθ ↦
        Real.log_le_log (div_pos (by norm_num) (by positivity))
          (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (hpos_r θ hθ))
            (le_add_of_nonneg_right (sq_nonneg b))))
    rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ Real.log (128 / u ^ 2)) Real.pi,
      show p₂ - Real.pi = b by dsimp [p₂]; ring,
      show 2 * Real.pi - Real.pi = Real.pi by ring] at hmono; linarith
  have hleft_eq : ∫ θ in (0 : ℝ)..p₁, φ θ = ∫ θ in p₂..(2 * Real.pi), φ θ := by
    have hcomp := intervalIntegral.integral_comp_sub_left φ (2 * Real.pi)
      (a := p₂) (b := 2 * Real.pi)
    simp only [sub_self, show 2 * Real.pi - p₂ = p₁ by dsimp [p₁, p₂]; ring] at hcomp
    have hcongr : ∫ θ in p₂..(2 * Real.pi), φ (2 * Real.pi - θ) = ∫ θ in p₂..(2 * Real.pi), φ θ :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        dsimp [φ]
        rw [show (2 * Real.pi - θ - Real.pi) ^ 2 = (θ - Real.pi) ^ 2 by ring]
    linarith
  change ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ ≤ 2100; linarith

/-- Shifted-disk harmonic majorant `U` for `F₀ w = f (1 / 4 - w)` on `Metric.ball 0 R_b` with
`U (1 / 4) ≤ 1400`. -/
theorem exists_shifted_disk_poisson_majorant {f : ℂ → ℂ} (hf : IsDiskGrowth 1 f)
    (hf0 : f 0 ≠ 0) {b : ℝ} (hb_pos : 0 < b) (hb_lt : b < 1 / 16) :
    let F₀ : ℂ → ℂ := fun w ↦ f ((1 / 4 : ℂ) - w)
    ∃ R_b ∈ Ioo (3 / 4 - b ^ 2) (3 / 4 - b ^ 2 / 2),
      ∃ U : ℂ → ℝ, HarmonicOnNhd U (ball (0 : ℂ) R_b) ∧ (∀ w ∈ ball (0 : ℂ) R_b, 0 ≤ U w) ∧
        (∀ w ∈ ball (0 : ℂ) R_b, Real.log ‖F₀ w‖ ≤ U w) ∧ U ((1 / 4 : ℝ) : ℂ) ≤ 1400 := by
  intro F₀
  have hF₀_maps : MapsTo (fun w : ℂ ↦ (1 / 4 : ℂ) - w) (ball (0 : ℂ) (3 / 4)) (ball (0 : ℂ) 1) :=
    fun w hw ↦ by
      rw [mem_ball_zero_iff] at hw ⊢
      exact (norm_sub_le _ _).trans_lt (by rw [show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]; linarith)
  have hF₀_an : AnalyticOnNhd ℂ F₀ (ball (0 : ℂ) (3 / 4)) := fun w hw ↦
    (hf.analyticOnNhd _ (hF₀_maps hw)).comp (analyticAt_const.sub analyticAt_id)
  have hid_lens : ∀ w : ℂ, ‖(1 / 4 : ℂ) - w‖ ^ 2 + (1 / 3) * ‖(3 / 4 : ℂ) + w‖ ^ 2 =
      1 / 4 + (4 / 3) * ‖w‖ ^ 2 := fun w ↦ by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, sub_re, sub_im, add_re, add_im]; norm_num; ring
  obtain ⟨R_b, hRb_ioo, hF₀_sph_ne⟩ := exists_zero_free_radius (z₀ := 1 / 4) hF₀_an
    (by nlinarith : 3 / 4 - b ^ 2 < 3 / 4 - b ^ 2 / 2) (by nlinarith : 3 / 4 - b ^ 2 / 2 < 3 / 4)
    (by norm_num) (by
      change f ((1 / 4 : ℂ) - ((1 / 4 : ℝ) : ℂ)) ≠ 0
      rwa [show (1 / 4 : ℂ) - ((1 / 4 : ℝ) : ℂ) = 0 by push_cast; ring])
  have hRb_gt : 3 / 4 - 1 / 256 < R_b := by nlinarith [hRb_ioo.1]
  have hRb_lt : R_b < 3 / 4 := by linarith [hRb_ioo.2, sq_pos_of_pos hb_pos]
  have hRb_pos : 0 < R_b := by linarith
  have hcb_Rb_sub := closedBall_subset_ball_of_lt hRb_lt
  have hF₀_sph_bdd : ∀ w ∈ sphere (0 : ℂ) R_b, ‖F₀ w‖ ≤ 12 / (‖(3 / 4 : ℂ) + w‖ ^ 2 + b ^ 2) :=
    fun w hw ↦ by
      rw [mem_sphere_zero_iff_norm] at hw
      have h1_sub_sq : (1 / 3) * ‖(3 / 4 : ℂ) + w‖ ^ 2 + b ^ 2 / 2 ≤
          1 - ‖(1 / 4 : ℂ) - w‖ ^ 2 := by
        have := hid_lens w; rw [hw] at this; nlinarith [hRb_ioo.2]
      have hw_ball := hcb_Rb_sub (sphere_subset_closedBall (mem_sphere_zero_iff_norm.mpr hw))
      have hnorm_lt1 : ‖(1 / 4 : ℂ) - w‖ < 1 := mem_ball_zero_iff.mp (hF₀_maps hw_ball)
      have h1_sub : (‖(3 / 4 : ℂ) + w‖ ^ 2 + b ^ 2) / 12 ≤ 1 - ‖(1 / 4 : ℂ) - w‖ := by
        nlinarith [norm_nonneg ((1 / 4 : ℂ) - w)]
      calc ‖F₀ w‖ ≤ 1 / (1 - ‖(1 / 4 : ℂ) - w‖) := hf.norm_le (hF₀_maps hw_ball)
        _ ≤ 1 / ((‖(3 / 4 : ℂ) + w‖ ^ 2 + b ^ 2) / 12) :=
          one_div_le_one_div_of_le (by positivity) h1_sub
        _ = 12 / (‖(3 / 4 : ℂ) + w‖ ^ 2 + b ^ 2) := one_div_div _ _
  have hcircle_dist : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (3 / 32) * (θ - Real.pi) ^ 2 ≤ ‖(3 / 4 : ℂ) + circleMap 0 R_b θ‖ ^ 2 := fun θ hθ ↦ by
    have hnorm_sq : ‖(3 / 4 : ℂ) + circleMap 0 R_b θ‖ ^ 2 =
        (3 / 4 - R_b) ^ 2 + (3 / 2) * R_b * (1 + Real.cos θ) := by
      rw [show circleMap 0 R_b θ = (R_b : ℂ) * exp ((θ : ℂ) * I) by simp [circleMap],
        ← normSq_eq_norm_sq, normSq_apply]
      norm_num [add_re, add_im, mul_re, mul_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      linear_combination R_b ^ 2 * Real.cos_sq_add_sin_sq θ
    let t : ℝ := θ - Real.pi
    have hcos_eq : 1 + Real.cos θ = 2 * Real.sin (t / 2) ^ 2 := by
      rw [show θ = 2 * (t / 2) + Real.pi by dsimp [t]; ring, Real.cos_add_pi, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    have hsin_ge : |t| / 4 ≤ |Real.sin (t / 2)| := by
      have hmul := Real.mul_le_sin (abs_nonneg (t / 2))
        (abs_le.mpr ⟨by dsimp [t]; linarith [hθ.1], by dsimp [t]; linarith [hθ.2]⟩)
      have habs_sin : Real.sin |t / 2| ≤ |Real.sin (t / 2)| := by
        rcases le_total 0 (t / 2) with h | h
        · rw [abs_of_nonneg h]; exact le_abs_self _
        · rw [abs_of_nonpos h, Real.sin_neg]; exact neg_le_abs _
      have h1 : (2 / 4) * (|t| / 2) ≤ (2 / Real.pi) * |t / 2| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; gcongr; linarith [Real.pi_lt_four]
      linarith
    have hsin_sq : t ^ 2 / 16 ≤ Real.sin (t / 2) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ |t| / 4) hsin_ge 2
      rw [sq_abs, div_pow, sq_abs] at h1; linarith
    rw [hnorm_sq, hcos_eq]; dsimp [t] at hsin_sq
    nlinarith [sq_nonneg (3 / 4 - R_b), sq_nonneg (Real.sin ((θ - Real.pi) / 2))]
  let g_pos : ℂ → ℝ := fun w ↦ Real.log (max 1 ‖F₀ w‖)
  have hg_pos_cont : ContinuousOn g_pos (sphere (0 : ℂ) R_b) := ContinuousOn.log
    ((continuous_const.max continuous_id).comp_continuousOn (continuous_norm.comp_continuousOn
      (hF₀_an.continuousOn.mono fun w hw ↦ hcb_Rb_sub (sphere_subset_closedBall hw))))
    (fun w _ ↦ (zero_lt_one.trans_le (le_max_left 1 _)).ne')
  let U : ℂ → ℝ := TauCeti.planarPoissonIntegral g_pos 0 R_b
  have hU_harm : HarmonicOnNhd U (ball (0 : ℂ) R_b) :=
    (TauCeti.harmonicOnNhd_planarPoissonIntegral (hg_pos_cont.circleIntegrable hRb_pos.le)).mono
      fun z hz ↦ by
        rw [mem_compl_iff, mem_sphere_zero_iff_norm, abs_of_pos hRb_pos]
        exact (mem_ball_zero_iff.mp hz).ne
  have hU_nonneg : ∀ w ∈ ball (0 : ℂ) R_b, 0 ≤ U w := fun w _ ↦
    TauCeti.planarPoissonIntegral_nonneg (by rwa [abs_of_pos hRb_pos])
      (fun _ _ ↦ Real.log_nonneg (le_max_left 1 _))
  refine ⟨R_b, hRb_ioo, U, hU_harm, hU_nonneg, ?_, ?_⟩
  · intro w hw; by_cases hFw0 : F₀ w = 0
    · rw [hFw0, norm_zero, Real.log_zero]; exact hU_nonneg w hw
    · refine (poisson_jensen_le_planarPoissonIntegral
          hF₀_an hRb_pos hRb_lt hF₀_sph_ne hw hFw0).trans
        (TauCeti.planarPoissonIntegral_mono
          ((continuousOn_log_norm_sphere hF₀_an hRb_lt hF₀_sph_ne).circleIntegrable hRb_pos.le)
          (hg_pos_cont.circleIntegrable hRb_pos.le) (by rwa [abs_of_pos hRb_pos]) fun ζ _ ↦ ?_)
      dsimp [g_pos]; by_cases hw1 : ‖F₀ ζ‖ ≤ 1
      · exact (Real.log_nonpos (norm_nonneg _) hw1).trans (Real.log_nonneg (le_max_left 1 _))
      · push Not at hw1; rw [max_eq_right hw1.le]
  · dsimp [U]; rw [TauCeti.planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul]
    have hpk_le4 : ∀ θ : ℝ, poissonKernel 0 ((1 / 4 : ℝ) : ℂ) (circleMap 0 R_b θ) ≤ 4 :=
      poissonKernel_zero_real_le_four (by norm_num) (by linarith) (by linarith)
    have hpk_nn : ∀ θ : ℝ, 0 ≤ poissonKernel 0 ((1 / 4 : ℝ) : ℂ) (circleMap 0 R_b θ) :=
      poissonKernel_zero_real_nonneg (by norm_num) (by linarith)
    have hpt_le : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        poissonKernel 0 ((1 / 4 : ℝ) : ℂ) (circleMap 0 R_b θ) * g_pos (circleMap 0 R_b θ) ≤
          4 * Real.log (128 / ((θ - Real.pi) ^ 2 + b ^ 2)) := fun θ hθ ↦ by
      have hg_le : g_pos (circleMap 0 R_b θ) ≤ Real.log (128 / ((θ - Real.pi) ^ 2 + b ^ 2)) := by
        dsimp [g_pos]; apply Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 _)) (max_le ?_ ?_)
        · rw [le_div_iff₀ (by positivity)]
          have habs : |θ - Real.pi| ≤ 4 := abs_le.mpr ⟨by linarith [hθ.1, Real.pi_lt_four],
            by linarith [hθ.2, Real.pi_gt_three, Real.pi_lt_four]⟩
          nlinarith [sq_abs (θ - Real.pi), abs_nonneg (θ - Real.pi)]
        · calc ‖F₀ (circleMap 0 R_b θ)‖ ≤ 12 / (‖(3 / 4 : ℂ) + circleMap 0 R_b θ‖ ^ 2 + b ^ 2) :=
              hF₀_sph_bdd _ (circleMap_mem_sphere 0 hRb_pos.le θ)
            _ ≤ 12 / ((3 / 32) * (θ - Real.pi) ^ 2 + b ^ 2) := div_le_div_of_nonneg_left
              (by norm_num) (by positivity) (by linarith [hcircle_dist θ hθ])
            _ ≤ 128 / ((θ - Real.pi) ^ 2 + b ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [sq_nonneg (θ - Real.pi)]
      nlinarith [hpk_le4 θ, hpk_nn θ, Real.log_nonneg (le_max_left 1 ‖F₀ (circleMap 0 R_b θ)‖)]
    have hint_le := intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((((TauCeti.continuousOn_poissonKernel (by
        rw [mem_sphere_zero_iff_norm, norm_ofReal_pos (by norm_num)]; linarith)).comp_continuous
        (continuous_circleMap 0 R_b) (fun θ ↦ circleMap_mem_sphere 0 hRb_pos.le θ)).mul
        (hg_pos_cont.comp_continuous (continuous_circleMap 0 R_b)
          (fun θ ↦ circleMap_mem_sphere 0 hRb_pos.le θ))).intervalIntegrable 0 (2 * Real.pi))
      ((intervalIntegrable_log_quad hb_pos).const_mul 4) hpt_le
    rw [intervalIntegral.integral_const_mul] at hint_le
    have hinv_le : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
      rw [inv_eq_one_div, div_le_div_iff₀ Real.two_pi_pos (by norm_num : (0 : ℝ) < 6)]
      linarith [Real.pi_gt_three]
    have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 ((1 / 4 : ℝ) : ℂ) (circleMap 0 R_b θ) * g_pos (circleMap 0 R_b θ) :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦
        mul_nonneg (hpk_nn θ) (Real.log_nonneg (le_max_left 1 _))
    calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          poissonKernel 0 ((1 / 4 : ℝ) : ℂ) (circleMap 0 R_b θ) * g_pos (circleMap 0 R_b θ)
        ≤ (1 / 6) * (4 * 2100) := mul_le_mul hinv_le
          (hint_le.trans (mul_le_mul_of_nonneg_left (bounded_log_lens_integral hb_pos hb_lt)
            (by norm_num))) hint_nn (by norm_num)
      _ = 1400 := by norm_num

private lemma continuous_tent_cutoff (c : ℝ) :
    Continuous (fun ζ : ℂ ↦ max 0 (min 1 (2 - c * ‖(1 : ℂ) + ζ‖))) :=
  continuous_const.max (continuous_const.min (continuous_const.sub
    (continuous_const.mul (continuous_norm.comp (continuous_const.add continuous_id)))))

private lemma tent_cutoff_eq_one {c x : ℝ} (hx : c * x ≤ 1) : max 0 (min 1 (2 - c * x)) = 1 := by
  rw [max_eq_right (le_min zero_le_one (by linarith)), min_eq_left (by linarith)]

private lemma tent_cutoff_eq_zero {c x : ℝ} (hx : 2 ≤ c * x) : max 0 (min 1 (2 - c * x)) = 0 :=
  max_eq_left ((min_le_right 1 _).trans (by linarith))

/-- Tent-function Poisson integral assembly on `Metric.sphere 0 r` around `ζ = -1`: combines a
global harmonic majorant `U_holo` with a small-arc bound near `-1` to bound
`Real.log ‖G ζ₀‖`. -/
theorem tent_poisson_lower_bound {G : ℂ → ℂ} {U_holo : ℂ → ℝ} {b r ζ₀ M₀ : ℝ}
    (hb_pos : 0 < b) (hb_lt : b < 1 / 16) (hr_ioo : r ∈ Ioo (1 - b / 16) (1 - b / 32))
    (hζ₀_lo : 1 - b ≤ ζ₀) (hζ₀_hi : ζ₀ ≤ 1 - (2 / 15) * b)
    (hM₀_pos : 0 < M₀) (hM₀_lt : M₀ < 1) (hG_an : AnalyticOnNhd ℂ G (ball (0 : ℂ) 1))
    (hG_sph_ne : ∀ ζ ∈ sphere (0 : ℂ) r, G ζ ≠ 0) (hG_ζ₀_ne : G (ζ₀ : ℂ) ≠ 0)
    (hU_harm : HarmonicOnNhd U_holo (ball (0 : ℂ) 1))
    (hU_nonneg : ∀ ζ ∈ ball (0 : ℂ) 1, 0 ≤ U_holo ζ) (hU_ζ₀ : U_holo (ζ₀ : ℂ) ≤ 1400)
    (hlogG_le_U : ∀ ζ ∈ ball (0 : ℂ) 1, Real.log ‖G ζ‖ ≤ U_holo ζ)
    (hG_small : ∀ ζ ∈ sphere (0 : ℂ) r, ‖(1 : ℂ) + ζ‖ ≤ 1 / 36 →
      Real.log ‖G ζ‖ ≤ (Real.log (3 / 2) / Real.log 2) * Real.log M₀ +
        (1 - Real.log (3 / 2) / Real.log 2) * Real.log (2 / b ^ 2)) :
    Real.log ‖G (ζ₀ : ℂ)‖ ≤
      1404 + ((Real.log (3 / 2) / Real.log 2) / (12800 * Real.pi) * b) * Real.log M₀ := by
  have ⟨hr_pos, hr_lt_one⟩ : (0 < r) ∧ (r < 1) := ⟨by linarith [hr_ioo.1], by linarith [hr_ioo.2]⟩
  have ⟨hζ₀_pos, hζ₀_lt_r⟩ : (0 < ζ₀) ∧ (ζ₀ < r) := ⟨by linarith, by linarith [hr_ioo.1]⟩
  have hcb_sub := closedBall_subset_ball_of_lt hr_lt_one
  have hζ₀_ball_r : (ζ₀ : ℂ) ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_ofReal_pos hζ₀_pos]; exact hζ₀_lt_r
  have hlog_f0_le := poisson_jensen_le_planarPoissonIntegral hG_an hr_pos hr_lt_one hG_sph_ne
    hζ₀_ball_r hG_ζ₀_ne
  let η₀ : ℝ := Real.log (3 / 2) / Real.log 2
  have hη₀_pos : 0 < η₀ := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hη₀_lt_one : η₀ < 1 :=
    (div_lt_one (Real.log_pos (by norm_num))).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  let tentIn : ℂ → ℝ := fun ζ ↦ max 0 (min 1 (2 - 72 * ‖(1 : ℂ) + ζ‖))
  let tentOut : ℂ → ℝ := fun ζ ↦ max 0 (min 1 (2 - 36 * ‖(1 : ℂ) + ζ‖))
  have htentIn_cont : Continuous tentIn := continuous_tent_cutoff 72
  have htentOut_cont : Continuous tentOut := continuous_tent_cutoff 36
  have htentIn_nn : ∀ ζ : ℂ, 0 ≤ tentIn ζ := fun _ ↦ le_max_left 0 _
  have htentIn_le1 : ∀ ζ : ℂ, tentIn ζ ≤ 1 := fun _ ↦ max_le zero_le_one (min_le_left 1 _)
  have htentOut_nn : ∀ ζ : ℂ, 0 ≤ tentOut ζ := fun _ ↦ le_max_left 0 _
  have htentOut_le1 : ∀ ζ : ℂ, tentOut ζ ≤ 1 := fun _ ↦ max_le zero_le_one (min_le_left 1 _)
  let A_arc : ℝ := (1 - η₀) * Real.log (2 / b ^ 2); let B_arc : ℝ := -η₀ * Real.log M₀
  have hA_nn : 0 ≤ A_arc := mul_nonneg (by linarith)
    (Real.log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith only [hb_pos, hb_lt])))
  have hB_arc_pos : 0 < B_arc :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr hη₀_pos) (Real.log_neg hM₀_pos hM₀_lt)
  have hmaj : ∀ ζ ∈ sphere (0 : ℂ) r,
      Real.log ‖G ζ‖ ≤ U_holo ζ + A_arc * tentOut ζ - B_arc * tentIn ζ := fun ζ hζ ↦ by
    have hbase := hlogG_le_U ζ (hcb_sub (sphere_subset_closedBall hζ))
    have hU_nn := hU_nonneg ζ (hcb_sub (sphere_subset_closedBall hζ))
    by_cases hnear36 : ‖(1 : ℂ) + ζ‖ ≤ 1 / 36
    · have hsm := hG_small ζ hζ hnear36
      have hout1 : tentOut ζ = 1 := tent_cutoff_eq_one (by linarith)
      have hin1 := htentIn_le1 ζ; rw [hout1, mul_one]; dsimp [A_arc, B_arc, η₀] at hsm hin1 ⊢
      nlinarith only [hsm, hin1, hU_nn, hB_arc_pos]
    · push Not at hnear36; have hin0 : tentIn ζ = 0 := tent_cutoff_eq_zero (by linarith)
      rw [hin0, mul_zero, sub_zero]; linarith [hbase, mul_nonneg hA_nn (htentOut_nn ζ)]
  have hci_U := (hU_harm.continuousOn.mono
    (fun ζ hζ ↦ hcb_sub (sphere_subset_closedBall hζ))).circleIntegrable (c := 0) (R := r) hr_pos.le
  have hci_out := htentOut_cont.continuousOn.circleIntegrable (c := 0) (R := r) hr_pos.le
  have hci_in := htentIn_cont.continuousOn.circleIntegrable (c := 0) (R := r) hr_pos.le
  have hζ₀_nmem_sph : (ζ₀ : ℂ) ∉ sphere (0 : ℂ) |r| := by
    rw [abs_of_pos hr_pos, mem_sphere_zero_iff_norm, norm_ofReal_pos hζ₀_pos]; exact hζ₀_lt_r.ne
  have hfun : (fun ζ ↦ U_holo ζ + A_arc * tentOut ζ - B_arc * tentIn ζ) =
      (U_holo + (A_arc • tentOut)) + ((-B_arc) • tentIn) := by ext ζ; simp [sub_eq_add_neg]
  have hppi_mono := TauCeti.planarPoissonIntegral_mono
    ((continuousOn_log_norm_sphere hG_an hr_lt_one hG_sph_ne).circleIntegrable
      (c := 0) (R := r) hr_pos.le)
    (by rw [hfun]; exact (hci_U.add hci_out.const_smul).add hci_in.const_smul)
    (by rwa [abs_of_pos hr_pos]) (fun ζ hζ ↦ hmaj ζ (by rwa [abs_of_pos hr_pos] at hζ))
  have hppi_rhs : TauCeti.planarPoissonIntegral
      (fun ζ ↦ U_holo ζ + A_arc * tentOut ζ - B_arc * tentIn ζ) 0 r (ζ₀ : ℂ) =
      TauCeti.planarPoissonIntegral U_holo 0 r (ζ₀ : ℂ) +
        A_arc * TauCeti.planarPoissonIntegral tentOut 0 r (ζ₀ : ℂ) -
        B_arc * TauCeti.planarPoissonIntegral tentIn 0 r (ζ₀ : ℂ) := by
    rw [hfun, TauCeti.planarPoissonIntegral_add (hci_U.add hci_out.const_smul)
        hci_in.const_smul hζ₀_nmem_sph,
      TauCeti.planarPoissonIntegral_add hci_U hci_out.const_smul hζ₀_nmem_sph,
      TauCeti.planarPoissonIntegral_smul A_arc tentOut,
      TauCeti.planarPoissonIntegral_smul (-B_arc) tentIn, smul_eq_mul, smul_eq_mul]; ring
  have hppi_U : TauCeti.planarPoissonIntegral U_holo 0 r (ζ₀ : ℂ) = U_holo (ζ₀ : ℂ) := by
    rw [TauCeti.planarPoissonIntegral_def]
    exact (hU_harm.mono hcb_sub).circleAverage_poissonKernel_smul hζ₀_ball_r
  have hpk_cont : ContinuousOn (poissonKernel 0 (ζ₀ : ℂ)) (sphere (0 : ℂ) r) :=
    TauCeti.continuousOn_poissonKernel
      (by rw [mem_sphere_zero_iff_norm, norm_ofReal_pos hζ₀_pos]; exact hζ₀_lt_r.ne)
  have hpk_nn : ∀ θ : ℝ, 0 ≤ poissonKernel 0 (ζ₀ : ℂ) (circleMap 0 r θ) :=
    poissonKernel_zero_real_nonneg hζ₀_pos hζ₀_lt_r
  have hppi_out_le : A_arc * TauCeti.planarPoissonIntegral tentOut 0 r (ζ₀ : ℂ) ≤ 4 := by
    rw [TauCeti.planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul]
    have hpt_out : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        poissonKernel 0 (ζ₀ : ℂ) (circleMap 0 r θ) * tentOut (circleMap 0 r θ) ≤ 2 * b := by
      intro θ _; by_cases hnear18 : ‖(1 : ℂ) + circleMap 0 r θ‖ ≤ 1 / 18
      · have hdist1 : (1 : ℝ) ≤ dist (ζ₀ : ℂ) (circleMap 0 r θ) := by
          rw [dist_eq_norm]
          have htri := norm_sub_norm_le ((1 : ℂ) + (ζ₀ : ℂ)) ((1 : ℂ) + circleMap 0 r θ)
          have h1ζ₀ : 1 + ζ₀ ≤ ‖(1 : ℂ) + (ζ₀ : ℂ)‖ := by
            rw [← ofReal_one, ← ofReal_add, norm_ofReal_pos (by linarith)]
          rw [show ((1 : ℂ) + (ζ₀ : ℂ)) - ((1 : ℂ) + circleMap 0 r θ) =
            (ζ₀ : ℂ) - circleMap 0 r θ by ring] at htri; linarith
        have hpk := TauCeti.poissonKernel_le_of_le_dist zero_lt_one
          (by rw [abs_of_pos hr_pos]; exact ball_subset_closedBall hζ₀_ball_r)
          (by rw [abs_of_pos hr_pos]; exact circleMap_mem_sphere 0 hr_pos.le θ) hdist1
        rw [one_pow, div_one, sub_zero, norm_ofReal_pos hζ₀_pos] at hpk
        have hpk_le : poissonKernel 0 (ζ₀ : ℂ) (circleMap 0 r θ) ≤ 2 * b := by
          nlinarith only [hpk, hζ₀_lo, hb_pos, hr_lt_one, hζ₀_pos, hζ₀_lt_r]
        exact (mul_le_mul_of_nonneg_left (htentOut_le1 _) (hpk_nn θ)).trans (by linarith)
      · push Not at hnear18
        rw [show tentOut (circleMap 0 r θ) = 0 from tent_cutoff_eq_zero (by linarith), mul_zero]
        positivity
    have hint_out := intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (((hpk_cont.comp_continuous (continuous_circleMap 0 r)
        (fun θ ↦ circleMap_mem_sphere 0 hr_pos.le θ)).mul
        (htentOut_cont.comp (continuous_circleMap 0 r))).intervalIntegrable 0 (2 * Real.pi))
      (intervalIntegrable_const (μ := MeasureTheory.volume)) hpt_out
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_out
    dsimp only [Function.comp_apply, Pi.mul_apply] at hint_out
    have havg_le : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 (ζ₀ : ℂ) (circleMap 0 r θ) * tentOut (circleMap 0 r θ) ≤ 2 * b := by
      have h1 : (2 * Real.pi)⁻¹ * ((2 * Real.pi - 0) * (2 * b)) = 2 * b := by
        rw [sub_zero]; field_simp [Real.two_pi_pos.ne']
      nlinarith only [hint_out, h1, inv_nonneg.mpr Real.two_pi_pos.le]
    have hA_le : A_arc ≤ 2 / b := by
      have hlog_nn : 0 ≤ Real.log (2 / b ^ 2) :=
        Real.log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith only [hb_pos, hb_lt]))
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hη_ge : 1 / 3 ≤ η₀ := by
        dsimp [η₀]; rw [le_div_iff₀ (Real.log_pos (by norm_num))]
        have h2 : 1 / 3 ≤ Real.log (3 / 2) := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
          rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv] at this; linarith
        linarith
      have hmul_le := mul_le_mul (by linarith : 1 - η₀ ≤ 2 / 3)
        (log_div_sq_le (c := 2) (by norm_num) hb_pos (by linarith)).2 hlog_nn (by norm_num)
      have h23 : 2 / 3 * (3 / b) = 2 / b := by ring
      dsimp [A_arc]; linarith [hmul_le, h23]
    have hint_nn : 0 ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 (ζ₀ : ℂ) (circleMap 0 r θ) * tentOut (circleMap 0 r θ) :=
      mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
        (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦
          mul_nonneg (hpk_nn θ) (htentOut_nn _))
    calc A_arc * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          poissonKernel 0 (ζ₀ : ℂ) (circleMap 0 r θ) * tentOut (circleMap 0 r θ))
        ≤ (2 / b) * (2 * b) := by gcongr
      _ = 4 := by field_simp [hb_pos.ne']; norm_num
  have htentIn_arc_eq : ∀ θ ∈ Icc (Real.pi - 1 / 320) (Real.pi + 1 / 320),
      tentIn (circleMap 0 r θ) = 1 := fun θ hθ ↦ by
    have hdist : ‖(1 : ℂ) + circleMap 0 r θ‖ ≤ 1 / 72 := by
      have hdecomp : (1 : ℂ) + circleMap 0 r θ =
          ((1 - r : ℝ) : ℂ) + (r : ℂ) * (exp ((θ : ℂ) * I) - exp ((Real.pi : ℂ) * I)) := by
        simp only [circleMap, zero_add, Complex.exp_pi_mul_I]; push_cast; ring
      have hexp_diff : ‖exp ((θ : ℂ) * I) - exp ((Real.pi : ℂ) * I)‖ ≤ 2 * |θ - Real.pi| := by
        have hfac : exp ((θ : ℂ) * I) - exp ((Real.pi : ℂ) * I) =
            exp ((Real.pi : ℂ) * I) * (exp (((θ - Real.pi : ℝ) : ℂ) * I) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact norm_exp_I_mul_sub_one_le (θ - Real.pi)
      have hθ_abs : |θ - Real.pi| ≤ 1 / 320 := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hterm : r * ‖exp ((θ : ℂ) * I) - exp ((Real.pi : ℂ) * I)‖ ≤ 1 * (2 * (1 / 320)) :=
        mul_le_mul hr_lt_one.le (hexp_diff.trans (by linarith)) (norm_nonneg _) zero_le_one
      calc ‖(1 : ℂ) + circleMap 0 r θ‖
          ≤ ‖((1 - r : ℝ) : ℂ)‖ + ‖(r : ℂ) * (exp ((θ : ℂ) * I) - exp ((Real.pi : ℂ) * I))‖ := by
            rw [hdecomp]; exact norm_add_le _ _
        _ = (1 - r) + r * ‖exp ((θ : ℂ) * I) - exp ((Real.pi : ℂ) * I)‖ := by
            rw [norm_ofReal_nonneg (by linarith), norm_mul, norm_ofReal_pos hr_pos]
        _ ≤ b / 16 + 1 * (2 * (1 / 320)) := by linarith [hr_ioo.1]
        _ ≤ 1 / 72 := by linarith
    exact tent_cutoff_eq_one (by linarith)
  have hpk_ge : ∀ θ : ℝ, b / 40 ≤ poissonKernel 0 (ζ₀ : ℂ) (circleMap 0 r θ) := fun θ ↦ by
    rw [poissonKernel_def, sub_zero, sub_zero, norm_circleMap_zero,
      abs_of_pos hr_pos, norm_ofReal_pos hζ₀_pos]
    have hnum_ge : b / 10 ≤ r ^ 2 - ζ₀ ^ 2 := by
      have hmul := mul_le_mul (by linarith [hr_ioo.1] : (17 / 240) * b ≤ r - ζ₀)
        (by linarith [hr_ioo.1] : 3 / 2 ≤ r + ζ₀) (by positivity) (by linarith [hr_ioo.1])
      nlinarith only [hmul, hb_pos]
    have hden_le : ‖circleMap 0 r θ - (ζ₀ : ℂ)‖ ^ 2 ≤ 4 := by
      have hnorm : ‖circleMap 0 r θ - (ζ₀ : ℂ)‖ ≤ 2 := by
        calc ‖circleMap 0 r θ - (ζ₀ : ℂ)‖ ≤ ‖circleMap 0 r θ‖ + ‖(ζ₀ : ℂ)‖ := norm_sub_le _ _
          _ = r + ζ₀ := by rw [norm_circleMap_zero, abs_of_pos hr_pos, norm_ofReal_pos hζ₀_pos]
          _ ≤ 2 := by linarith
      nlinarith only [hnorm, norm_nonneg (circleMap 0 r θ - (ζ₀ : ℂ))]
    have hden_pos : 0 < ‖circleMap 0 r θ - (ζ₀ : ℂ)‖ ^ 2 := by
      apply sq_pos_of_pos; rw [norm_pos_iff, sub_ne_zero]; intro heq
      have hnorm := congrArg norm heq
      rw [norm_circleMap_zero, abs_of_pos hr_pos, norm_ofReal_pos hζ₀_pos] at hnorm; linarith
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 40) hden_pos]
    nlinarith only [hnum_ge, hden_le, hb_pos]
  have hppi_in_ge : b / (12800 * Real.pi) ≤
      TauCeti.planarPoissonIntegral tentIn 0 r (ζ₀ : ℂ) := by
    rw [TauCeti.planarPoissonIntegral_def]
    have hca := circleAverage_ge_of_arc (g := fun ζ ↦ poissonKernel 0 (ζ₀ : ℂ) ζ * tentIn ζ)
      hr_pos (hpk_cont.mul htentIn_cont.continuousOn)
      (fun ζ hζ ↦ mul_nonneg (TauCeti.poissonKernel_nonneg (by
        rw [sub_zero, sub_zero, mem_sphere_zero_iff_norm.mp hζ, norm_ofReal_pos hζ₀_pos]; linarith))
        (htentIn_nn ζ))
      (by linarith [Real.pi_gt_three] : 0 ≤ Real.pi - 1 / 320)
      (by linarith : Real.pi - 1 / 320 ≤ Real.pi + 1 / 320)
      (by linarith [Real.pi_gt_three] : Real.pi + 1 / 320 ≤ 2 * Real.pi)
      (fun θ hθ ↦ by rw [htentIn_arc_eq θ hθ, mul_one]; exact hpk_ge θ)
    rwa [show (2 * Real.pi)⁻¹ * ((Real.pi + 1 / 320 - (Real.pi - 1 / 320)) * (b / 40)) =
      b / (12800 * Real.pi) by ring] at hca
  have hB_prod := mul_le_mul_of_nonneg_left hppi_in_ge hB_arc_pos.le
  have hB_eq : B_arc * (b / (12800 * Real.pi)) =
      -((Real.log (3 / 2) / Real.log 2) / (12800 * Real.pi) * b) * Real.log M₀ := by
    dsimp [B_arc, η₀]; ring
  rw [hppi_rhs] at hppi_mono; linarith

end Complex
