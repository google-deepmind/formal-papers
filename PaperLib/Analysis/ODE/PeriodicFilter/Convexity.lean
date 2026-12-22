module

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Analysis.ODE.PeriodicBernoulli
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.Average

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Convexity Calculus, Extended Secant Slopes, and Local $C^3$ Taylor Bounds

This module develops periodic time-average convexity/Bregman identities, sign laws for extended
secant slopes (`dslope`), trigonometric periodic averages, and local two-sided $C^3$ quadratic
Taylor remainder bounds:

1. **Extended secant slopes (`dslope`) and local $C^3$ quadratic Taylor remainder**:
   - Nonnegativity and strict positivity of `dslope f a b` on intervals
     (`PaperLib.Calculus.dslope_nonneg_of_monotone`,
     `PaperLib.Calculus.dslope_nonneg_of_monotoneOn`,
     `PaperLib.Calculus.dslope_pos_of_strictMonoOn`).
   - Two-sided local $C^3$ quadratic Taylor remainder bound
     (`PaperLib.Calculus.exists_abs_sub_quadratic_le_cube`).
2. **Periodic time averages, interval Jensen inequalities, and Bregman identity**:
   - Identification of `ODE.periodicAverage T f` with `⨍ t in Icc 0 T, f t`
     (`PaperLib.ODE.periodicAverage_eq_average_Icc`), vanishing average of derivatives of
     `T`-periodic maps (`PaperLib.ODE.periodicAverage_deriv_eq_zero`), and interval containment
     (`PaperLib.ODE.periodicAverage_mem_convex`).
   - One-dimensional interval Jensen and strict nonconstant Jensen inequalities for
     `ODE.periodicAverage` (`PaperLib.ODE.map_periodicAverage_le_of_convexOn`,
     `PaperLib.ODE.le_map_periodicAverage_of_concaveOn`,
     `PaperLib.ODE.map_periodicAverage_lt_of_strictConvexOn`,
     `PaperLib.ODE.lt_map_periodicAverage_of_strictConcaveOn`,
     `PaperLib.ODE.map_periodicAverage_lt_of_strictConvexOn_periodic`,
     `PaperLib.ODE.lt_map_periodicAverage_of_strictConcaveOn_periodic`).
   - Periodic Bregman–Jensen identity (`PaperLib.ODE.periodicAverage_bregmanDivergence_eq`) and
     exact fundamental-period trigonometric averages
     (`PaperLib.ODE.periodicAverage_sin_two_pi_div`,
     `PaperLib.ODE.periodicAverage_cos_two_pi_div`,
     `PaperLib.ODE.periodicAverage_sin_sq_two_pi_div`,
     `PaperLib.ODE.periodicAverage_cos_sq_two_pi_div`,
     `PaperLib.ODE.periodicAverage_sin_mul_cos_two_pi_div`).

## Main results

- `PaperLib.Calculus.dslope_nonneg_of_monotone`,
  `PaperLib.Calculus.dslope_nonneg_of_monotoneOn`,
  `PaperLib.Calculus.dslope_pos_of_strictMonoOn`,
  `PaperLib.Calculus.exists_abs_sub_quadratic_le_cube`
- `PaperLib.ODE.periodicAverage_eq_average_Icc`, `PaperLib.ODE.periodicAverage_deriv_eq_zero`,
  `PaperLib.ODE.periodicAverage_deriv_of_contDiff_eq_zero`,
  `PaperLib.ODE.periodicAverage_mem_convex`
- `PaperLib.ODE.map_periodicAverage_le_of_convexOn`,
  `PaperLib.ODE.le_map_periodicAverage_of_concaveOn`,
  `PaperLib.ODE.map_periodicAverage_lt_of_strictConvexOn`,
  `PaperLib.ODE.lt_map_periodicAverage_of_strictConcaveOn`,
  `PaperLib.ODE.map_periodicAverage_lt_of_strictConvexOn_periodic`,
  `PaperLib.ODE.lt_map_periodicAverage_of_strictConcaveOn_periodic`
- `PaperLib.ODE.periodicAverage_bregmanDivergence_eq`,
  `PaperLib.ODE.periodicAverage_sin_two_pi_div`,
  `PaperLib.ODE.periodicAverage_cos_two_pi_div`,
  `PaperLib.ODE.periodicAverage_sin_sq_two_pi_div`,
  `PaperLib.ODE.periodicAverage_cos_sq_two_pi_div`,
  `PaperLib.ODE.periodicAverage_sin_mul_cos_two_pi_div`

## References

- C. P. Niculescu and L.-E. Persson, *Convex Functions and Their Applications*, Springer, 2018,
  `doi:10.1007/978-3-319-78337-6`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.
* Ram Massas, Michael Margaliot, *Gain of Entrainment in Nonlinear Cascades*, arXiv:2608.15214
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology Interval intervalIntegral

namespace PaperLib.Calculus

/-! ### 1. Extended secant slopes (`dslope`) and local $C^3$ quadratic Taylor bounds -/

/-- If `f : ℝ → ℝ` is monotone on `ℝ`, then its extended secant slope `dslope f a b` is everywhere
nonnegative (including on the diagonal `b = a`, whether or not `f` is differentiable at `a`). -/
theorem dslope_nonneg_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (a b : ℝ) :
    0 ≤ dslope f a b := by
  rcases eq_or_ne b a with hab | hne
  · subst hab
    rw [dslope_same]
    exact hf.deriv_nonneg
  · rw [dslope_of_ne f hne, slope_def_field]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hf hlt.le)) (sub_nonpos.mpr hlt.le)
    · exact div_nonneg (sub_nonneg.mpr (hf hgt.le)) (sub_nonneg.mpr hgt.le)

/-- If `f : ℝ → ℝ` is monotone on a convex subset `I ⊆ ℝ` containing a point distinct from `a`,
then `0 ≤ dslope f a b` for all `a, b ∈ I`. -/
theorem dslope_nonneg_of_monotoneOn {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : MonotoneOn f I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hneI : ∃ c ∈ I, c ≠ a) :
    0 ≤ dslope f a b := by
  rcases eq_or_ne b a with hab | hne
  · rw [hab, dslope_same]
    by_cases hdiff : DifferentiableAt ℝ f a
    · obtain ⟨c, hcI, hca⟩ := hneI
      have hlim := hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
      rcases lt_or_gt_of_ne hca with hlt | hgt
      · have hsub : Ioo c a ⊆ I := Ioo_subset_Icc_self.trans (hI.ordConnected.out hcI ha)
        have hnb : (𝓝[Ioo c a] a).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]
          exact right_mem_Icc.mpr hlt.le
        have hmono_lim : Tendsto (slope f a) (𝓝[Ioo c a] a) (𝓝 (deriv f a)) :=
          hlim.mono_left (nhdsWithin_mono a fun x hx ↦ hx.2.ne)
        refine ge_of_tendsto hmono_lim ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [slope_def_field]
        exact div_nonneg_of_nonpos (sub_nonpos.mpr (hf (hsub hx) ha hx.2.le))
          (sub_nonpos.mpr hx.2.le)
      · have hsub : Ioo a c ⊆ I := Ioo_subset_Icc_self.trans (hI.ordConnected.out ha hcI)
        have hnb : (𝓝[Ioo a c] a).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hgt.ne]
          exact left_mem_Icc.mpr hgt.le
        have hmono_lim : Tendsto (slope f a) (𝓝[Ioo a c] a) (𝓝 (deriv f a)) :=
          hlim.mono_left (nhdsWithin_mono a fun x hx ↦ hx.1.ne')
        refine ge_of_tendsto hmono_lim ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.mpr (hf ha (hsub hx) hx.1.le)) (sub_nonneg.mpr hx.1.le)
    · rw [deriv_zero_of_not_differentiableAt hdiff]
  · rw [dslope_of_ne f hne, slope_def_field]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hf hb ha hlt.le)) (sub_nonpos.mpr hlt.le)
    · exact div_nonneg (sub_nonneg.mpr (hf ha hb hgt.le)) (sub_nonneg.mpr hgt.le)

/-- If `f : ℝ → ℝ` is strictly monotone on `I ⊆ ℝ` and differentiable at `a ∈ I` with positive
derivative whenever `b = a`, then `0 < dslope f a b` for all `b ∈ I`. -/
theorem dslope_pos_of_strictMonoOn {f : ℝ → ℝ} {I : Set ℝ} (hf : StrictMonoOn f I)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hdiag : b = a → 0 < deriv f a) :
    0 < dslope f a b := by
  rcases eq_or_ne b a with hab | hne
  · subst hab
    rw [dslope_same]
    exact hdiag rfl
  · rw [dslope_of_ne f hne, slope_def_field]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (hf hb ha hlt)) (sub_neg.mpr hlt)
    · exact div_pos (sub_pos.mpr (hf ha hb hgt)) (sub_pos.mpr hgt)

/-- Local two-sided $C^3$ quadratic Taylor remainder bound: if `φ : ℝ → ℝ` is $C^3$ at `x₀`, there
exist `η > 0` and `M ≥ 0` such that `φ` is $C^3$ on `Ioo (x₀ - η) (x₀ + η)` and
`|φ x - (φ x₀ + deriv φ x₀ * (x - x₀) + (deriv (deriv φ) x₀ / 2) * (x - x₀) ^ 2)| ≤`
`M * |x - x₀| ^ 3` for all `x ∈ Ioo (x₀ - η) (x₀ + η)`. -/
theorem exists_abs_sub_quadratic_le_cube {φ : ℝ → ℝ} {x₀ : ℝ}
    (hφ : ContDiffAt ℝ 3 φ x₀) :
    ∃ η > 0, ∃ M ≥ 0, ContDiffOn ℝ 3 φ (Ioo (x₀ - η) (x₀ + η)) ∧
      ∀ x ∈ Ioo (x₀ - η) (x₀ + η),
        |φ x - (φ x₀ + deriv φ x₀ * (x - x₀) + (deriv (deriv φ) x₀ / 2) * (x - x₀) ^ 2)| ≤
          M * |x - x₀| ^ 3 := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hφ.contDiffOn (m := 3) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_mem
  let η : ℝ := r / 2
  have hη : 0 < η := half_pos hr_pos
  have hIcc_sub : Icc (x₀ - η) (x₀ + η) ⊆ U := by
    intro x hx
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [η] at hx; linarith [hx.1], by dsimp [η] at hx; linarith [hx.2]⟩
  have hcd_Icc : ContDiffOn ℝ 3 φ (Icc (x₀ - η) (x₀ + η)) := hU_cd.mono hIcc_sub
  have hopen_sub : Ioo (x₀ - 3 * η / 2) (x₀ + 3 * η / 2) ⊆ U := by
    intro x hx
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [η] at hx; linarith [hx.1], by dsimp [η] at hx; linarith [hx.2]⟩
  have hcd_open : ContDiffOn ℝ 3 φ (Ioo (x₀ - 3 * η / 2) (x₀ + 3 * η / 2)) :=
    hU_cd.mono hopen_sub
  have hright_cd : ContDiffOn ℝ ((2 : ℕ) + 1) φ (Icc x₀ (x₀ + η)) :=
    hcd_Icc.mono (Icc_subset_Icc (by linarith) le_rfl)
  obtain ⟨C₁, hC₁⟩ := exists_taylor_mean_remainder_bound hright_cd
  let ψ : ℝ → ℝ := fun h ↦ φ (x₀ - h)
  have hψ_cd : ContDiffOn ℝ ((2 : ℕ) + 1) ψ (Icc 0 η) := by
    refine hcd_Icc.comp (contDiff_const.sub contDiff_id).contDiffOn ?_
    intro h hh
    exact ⟨by linarith [hh.2], by linarith [hh.1]⟩
  obtain ⟨C₂, hC₂⟩ := exists_taylor_mean_remainder_bound hψ_cd
  have hnhds : Ioo (x₀ - 3 * η / 2) (x₀ + 3 * η / 2) ∈ 𝓝 x₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hd1 : HasDerivAt φ (deriv φ x₀) x₀ :=
    (hcd_open.contDiffAt hnhds).differentiableAt (by norm_num) |>.hasDerivAt
  have hd2 : HasDerivAt (deriv φ) (deriv (deriv φ) x₀) x₀ := by
    have hcd1 : ContDiffOn ℝ 2 (deriv φ) (Ioo (x₀ - 3 * η / 2) (x₀ + 3 * η / 2)) :=
      hcd_open.deriv_of_isOpen isOpen_Ioo (by norm_num)
    exact ((hcd1.contDiffAt hnhds).differentiableAt (by norm_num)).hasDerivAt
  have htaylor_right : ∀ x, taylorWithinEval φ 2 (Icc x₀ (x₀ + η)) x₀ x =
      φ x₀ + deriv φ x₀ * (x - x₀) + (deriv (deriv φ) x₀ / 2) * (x - x₀) ^ 2 := by
    intro x
    have hu : UniqueDiffOn ℝ (Icc x₀ (x₀ + η)) := uniqueDiffOn_Icc (by linarith)
    have hx₀_mem : x₀ ∈ Icc x₀ (x₀ + η) := ⟨le_rfl, by linarith⟩
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    have hi1 : iteratedDerivWithin 1 φ (Icc x₀ (x₀ + η)) x₀ = deriv φ x₀ := by
      rw [iteratedDerivWithin_one]
      exact hd1.hasDerivWithinAt.derivWithin (hu x₀ hx₀_mem)
    have hi2 : iteratedDerivWithin 2 φ (Icc x₀ (x₀ + η)) x₀ = deriv (deriv φ) x₀ := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      have heq_d : EqOn (derivWithin φ (Icc x₀ (x₀ + η))) (deriv φ) (Icc x₀ (x₀ + η)) := by
        intro y hy
        have hy_nhds : Ioo (x₀ - 3 * η / 2) (x₀ + 3 * η / 2) ∈ 𝓝 y :=
          Ioo_mem_nhds (by linarith [hy.1]) (by linarith [hy.2])
        exact ((hcd_open.contDiffAt hy_nhds).differentiableAt
          (by norm_num)).hasDerivAt.hasDerivWithinAt.derivWithin (hu y hy)
      exact (hd2.hasDerivWithinAt.congr heq_d (heq_d hx₀_mem)).derivWithin (hu x₀ hx₀_mem)
    rw [hi1, hi2]
    simp only [Nat.factorial, smul_eq_mul, Nat.cast_one]
    norm_num
    ring
  have htaylor_left : ∀ h, taylorWithinEval ψ 2 (Icc 0 η) 0 h =
      φ x₀ - deriv φ x₀ * h + (deriv (deriv φ) x₀ / 2) * h ^ 2 := by
    intro h
    have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) η) := uniqueDiffOn_Icc hη
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) η := ⟨le_rfl, hη.le⟩
    have hψ_d1 : ∀ y ∈ Icc (0 : ℝ) η, HasDerivAt ψ (-deriv φ (x₀ - y)) y := by
      intro y hy
      have hy_nhds : Ioo (x₀ - 3 * η / 2) (x₀ + 3 * η / 2) ∈ 𝓝 (x₀ - y) :=
        Ioo_mem_nhds (by linarith [hy.2]) (by linarith [hy.1])
      have hd := ((hcd_open.contDiffAt hy_nhds).differentiableAt (by norm_num)).hasDerivAt
      have hsub_d : HasDerivAt (fun z ↦ x₀ - z) (-1) y :=
        ((hasDerivAt_const y x₀).fun_sub (hasDerivAt_id y)).congr_deriv (by ring)
      exact (hd.comp y hsub_d).congr_deriv (by ring)
    have hψ_d2 : HasDerivAt (fun y ↦ -deriv φ (x₀ - y)) (deriv (deriv φ) x₀) 0 := by
      have hsub0 : HasDerivAt (fun z : ℝ ↦ x₀ - z) (-1) 0 :=
        ((hasDerivAt_const (0 : ℝ) x₀).fun_sub (hasDerivAt_id 0)).congr_deriv (by ring)
      have hd2' : HasDerivAt (deriv φ) (deriv (deriv φ) x₀) (x₀ - 0) := by
        simpa only [sub_zero] using hd2
      exact (hd2'.comp (0 : ℝ) hsub0).fun_neg.congr_deriv (by ring)
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    have hi1 : iteratedDerivWithin 1 ψ (Icc 0 η) 0 = -deriv φ x₀ := by
      rw [iteratedDerivWithin_one]
      simpa using (hψ_d1 0 h0_mem).hasDerivWithinAt.derivWithin (hu 0 h0_mem)
    have hi2 : iteratedDerivWithin 2 ψ (Icc 0 η) 0 = deriv (deriv φ) x₀ := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      have heq_d : EqOn (derivWithin ψ (Icc 0 η)) (fun y ↦ -deriv φ (x₀ - y)) (Icc 0 η) :=
        fun y hy ↦ (hψ_d1 y hy).hasDerivWithinAt.derivWithin (hu y hy)
      exact (hψ_d2.hasDerivWithinAt.congr heq_d (heq_d h0_mem)).derivWithin (hu 0 h0_mem)
    rw [hi1, hi2]
    simp only [ψ, sub_zero, Nat.factorial, smul_eq_mul, Nat.cast_one]
    norm_num
    ring
  set M : ℝ := max (max C₁ C₂) 0
  refine ⟨η, hη, M, le_max_right _ _, hcd_Icc.mono Ioo_subset_Icc_self, fun x hx ↦ ?_⟩
  rcases le_or_gt x₀ x with hge | hlt
  · have hx_mem : x ∈ Icc x₀ (x₀ + η) := ⟨hge, hx.2.le⟩
    have hb := hC₁ x hx_mem
    rw [Real.norm_eq_abs, htaylor_right x] at hb
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    exact hb.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₁ C₂).trans (le_max_left _ 0)) (pow_nonneg (sub_nonneg.mpr hge) 3))
  · set h : ℝ := x₀ - x
    have hh_pos : 0 < h := sub_pos.mpr hlt
    have hh_mem : h ∈ Icc 0 η := ⟨hh_pos.le, by dsimp [h]; linarith [hx.1]⟩
    have hb := hC₂ h hh_mem
    rw [Real.norm_eq_abs, htaylor_left h, sub_zero] at hb
    have hψx : ψ h = φ x := by simp [ψ, h]
    have hpoly : φ x₀ - deriv φ x₀ * h + deriv (deriv φ) x₀ / 2 * h ^ 2 =
        φ x₀ + deriv φ x₀ * (x - x₀) + deriv (deriv φ) x₀ / 2 * (x - x₀) ^ 2 := by
      dsimp [h]; ring
    have habs : |x - x₀| = h := by
      rw [abs_sub_comm, abs_of_pos hh_pos]
    rw [hψx, hpoly] at hb
    rw [habs]
    exact hb.trans (mul_le_mul_of_nonneg_right
      ((le_max_right C₁ C₂).trans (le_max_left _ 0)) (pow_nonneg hh_pos.le 3))

end PaperLib.Calculus

namespace PaperLib.ODE

open _root_.ODE

/-! ### 2. Periodic time averages, interval Jensen inequalities, and Bregman identity -/

/-- For `0 < T`, `ODE.periodicAverage T f` agrees with the restricted Lebesgue measure average
`⨍ t in Icc 0 T, f t`. -/
theorem periodicAverage_eq_average_Icc {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ) :
    periodicAverage T f = ⨍ t in Icc (0 : ℝ) T, f t := by
  rw [periodicAverage_def, setAverage_eq, Real.volume_real_Icc_of_le hT.le, sub_zero, smul_eq_mul,
    intervalIntegral.integral_of_le hT.le, integral_Icc_eq_integral_Ioc]

/-- If `q` is `T`-periodic (`0 < T`) and has integrable derivative `q'` on `[0, T]`, then
`ODE.periodicAverage T q' = 0`. -/
theorem periodicAverage_deriv_eq_zero {T : ℝ} {q q' : ℝ → ℝ}
    (hq_per : Function.Periodic q T)
    (hq_deriv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt q (q' t) t)
    (hq_int : IntervalIntegrable q' volume 0 T) :
    periodicAverage T q' = 0 := by
  rw [periodicAverage_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hq_deriv hq_int,
    show q T = q 0 by simpa only [zero_add] using hq_per 0, sub_self, mul_zero]

/-- For a $C^1$ `T`-periodic function `q : ℝ → ℝ`, `ODE.periodicAverage T (deriv q) = 0`. -/
theorem periodicAverage_deriv_of_contDiff_eq_zero {T : ℝ} {q : ℝ → ℝ}
    (hq_cd : ContDiff ℝ 1 q) (hq_per : Function.Periodic q T) :
    periodicAverage T (deriv q) = 0 :=
  periodicAverage_deriv_eq_zero hq_per
    (fun t _ ↦ (hq_cd.differentiable one_ne_zero t).hasDerivAt)
    ((hq_cd.continuous_deriv le_rfl).intervalIntegrable 0 T)

private lemma neZero_restrict_Icc {T : ℝ} (hT : 0 < T) :
    NeZero (volume.restrict (Icc (0 : ℝ) T)) := by
  refine ⟨fun h ↦ ?_⟩
  have hpos : (0 : ENNReal) < (volume.restrict (Icc (0 : ℝ) T)) univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_pos.mpr hT
  simp [h] at hpos

/-- If `u : ℝ → ℝ` is continuous on `[0, T]` (`0 < T`) and maps `[0, T]` into a convex set
`I ⊆ ℝ`, then `ODE.periodicAverage T u ∈ I`. -/
theorem periodicAverage_mem_convex {T : ℝ} (hT : 0 < T) {I : Set ℝ} (hI : Convex ℝ I)
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc 0 T)) (hu_mem : ∀ t ∈ Icc 0 T, u t ∈ I) :
    periodicAverage T u ∈ I := by
  have : NeZero (volume.restrict (Icc (0 : ℝ) T)) := neZero_restrict_Icc hT
  rw [periodicAverage_eq_average_Icc hT]
  exact PaperLib.Convex.average_mem_real hI
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hu_mem))
    hu_cont.integrableOn_Icc

/-- **Periodic interval Jensen inequality (convex case)**: for `0 < T`, `ConvexOn ℝ I g`, and
`u` continuous on `[0, T]` taking values in `I` with `g ∘ u` interval-integrable on `[0, T]`,
`g (ODE.periodicAverage T u) ≤ ODE.periodicAverage T (fun t ↦ g (u t))`. -/
theorem map_periodicAverage_le_of_convexOn {T : ℝ} (hT : 0 < T) {I : Set ℝ} {g u : ℝ → ℝ}
    (hg : ConvexOn ℝ I g) (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_mem : ∀ t ∈ Icc 0 T, u t ∈ I)
    (hgu_int : IntervalIntegrable (fun t ↦ g (u t)) volume 0 T) :
    g (periodicAverage T u) ≤ periodicAverage T (fun t ↦ g (u t)) := by
  have : NeZero (volume.restrict (Icc (0 : ℝ) T)) := neZero_restrict_Icc hT
  rw [periodicAverage_eq_average_Icc hT, periodicAverage_eq_average_Icc hT]
  exact PaperLib.ConvexOn.map_average_le_real hg
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hu_mem))
    hu_cont.integrableOn_Icc
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hgu_int)

/-- **Periodic interval Jensen inequality (concave case)**: for `0 < T`, `ConcaveOn ℝ I g`, and
`u` continuous on `[0, T]` taking values in `I` with `g ∘ u` interval-integrable on `[0, T]`,
`ODE.periodicAverage T (fun t ↦ g (u t)) ≤ g (ODE.periodicAverage T u)`. -/
theorem le_map_periodicAverage_of_concaveOn {T : ℝ} (hT : 0 < T) {I : Set ℝ} {g u : ℝ → ℝ}
    (hg : ConcaveOn ℝ I g) (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_mem : ∀ t ∈ Icc 0 T, u t ∈ I)
    (hgu_int : IntervalIntegrable (fun t ↦ g (u t)) volume 0 T) :
    periodicAverage T (fun t ↦ g (u t)) ≤ g (periodicAverage T u) := by
  have : NeZero (volume.restrict (Icc (0 : ℝ) T)) := neZero_restrict_Icc hT
  rw [periodicAverage_eq_average_Icc hT, periodicAverage_eq_average_Icc hT]
  exact PaperLib.ConcaveOn.le_map_average_real hg
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hu_mem))
    hu_cont.integrableOn_Icc
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hgu_int)

private lemma eq_const_on_Icc_of_ae_eq_const {T c : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hae : u =ᵐ[volume.restrict (Icc 0 T)] Function.const ℝ c) :
    ∀ t ∈ Icc 0 T, u t = c := by
  intro t₀ ht₀
  by_contra hne
  have hcont_at : ContinuousWithinAt u (Icc 0 T) t₀ := hu_cont t₀ ht₀
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcont_at (|u t₀ - c| / 2)
    (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne)))
  set a : ℝ := max 0 (t₀ - δ / 2)
  set b : ℝ := min T (t₀ + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨hT, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
  have hsub_Icc : Icc a b ⊆ Icc 0 T := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hne_on : ∀ t ∈ Icc a b, u t ≠ c := by
    intro t ht heq
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right 0 (t₀ - δ / 2), ht.1],
        by linarith [min_le_right T (t₀ + δ / 2), ht.2]⟩
    have hu_close := hball (hsub_Icc ht) hdist
    rw [Real.dist_eq, heq, abs_sub_comm] at hu_close
    linarith [abs_nonneg (u t₀ - c)]
  have hnull : volume {t : ℝ | t ∈ Icc 0 T ∧ u t ≠ c} = 0 := by
    have hae' : ∀ᵐ t ∂volume, t ∈ Icc 0 T → u t = c :=
      (ae_restrict_iff' measurableSet_Icc).mp hae
    simpa only [ae_iff, not_imp] using hae'
  have hpos : (0 : ENNReal) < volume (Icc a b) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hle : volume (Icc a b) ≤ volume {t : ℝ | t ∈ Icc 0 T ∧ u t ≠ c} :=
    measure_mono fun t ht ↦ ⟨hsub_Icc ht, hne_on t ht⟩
  exact hpos.ne' (le_antisymm (hle.trans hnull.le) bot_le)

/-- **Strict periodic interval Jensen inequality (strictly convex case)**: if `g` is strictly
convex on `I ⊆ ℝ` and `u` is continuous and nonconstant on `[0, T]` (`0 < T`) taking values in `I`,
then `g (ODE.periodicAverage T u) < ODE.periodicAverage T (fun t ↦ g (u t))`. -/
theorem map_periodicAverage_lt_of_strictConvexOn {T : ℝ} (hT : 0 < T) {I : Set ℝ} {g u : ℝ → ℝ}
    (hg : StrictConvexOn ℝ I g) (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_mem : ∀ t ∈ Icc 0 T, u t ∈ I)
    (hgu_int : IntervalIntegrable (fun t ↦ g (u t)) volume 0 T)
    (hnc : ∃ t₁ ∈ Icc 0 T, ∃ t₂ ∈ Icc 0 T, u t₁ ≠ u t₂) :
    g (periodicAverage T u) < periodicAverage T (fun t ↦ g (u t)) := by
  have : NeZero (volume.restrict (Icc (0 : ℝ) T)) := neZero_restrict_Icc hT
  rw [periodicAverage_eq_average_Icc hT, periodicAverage_eq_average_Icc hT]
  rcases PaperLib.StrictConvexOn.ae_eq_const_or_map_average_lt_real hg
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hu_mem))
      hu_cont.integrableOn_Icc
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hgu_int) with hae | hlt
  · exfalso
    have hconst := eq_const_on_Icc_of_ae_eq_const hT hu_cont hae
    obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hnc
    exact hne ((hconst t₁ ht₁).trans (hconst t₂ ht₂).symm)
  · exact hlt

/-- **Strict periodic interval Jensen inequality (strictly concave case)**: if `g` is strictly
concave on `I ⊆ ℝ` and `u` is continuous and nonconstant on `[0, T]` (`0 < T`) taking values in `I`,
then `ODE.periodicAverage T (fun t ↦ g (u t)) < g (ODE.periodicAverage T u)`. -/
theorem lt_map_periodicAverage_of_strictConcaveOn {T : ℝ} (hT : 0 < T) {I : Set ℝ} {g u : ℝ → ℝ}
    (hg : StrictConcaveOn ℝ I g) (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_mem : ∀ t ∈ Icc 0 T, u t ∈ I)
    (hgu_int : IntervalIntegrable (fun t ↦ g (u t)) volume 0 T)
    (hnc : ∃ t₁ ∈ Icc 0 T, ∃ t₂ ∈ Icc 0 T, u t₁ ≠ u t₂) :
    periodicAverage T (fun t ↦ g (u t)) < g (periodicAverage T u) := by
  have h := map_periodicAverage_lt_of_strictConvexOn hT hg.neg hu_cont hu_mem hgu_int.neg hnc
  change -g (periodicAverage T u) < periodicAverage T (fun t ↦ -g (u t)) at h
  rw [periodicAverage_neg] at h
  linarith

private lemma exists_ne_mem_Icc_of_periodic {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu_per : Function.Periodic u T) (hnc : ∃ s₁ s₂ : ℝ, u s₁ ≠ u s₂) :
    ∃ t₁ ∈ Icc 0 T, ∃ t₂ ∈ Icc 0 T, u t₁ ≠ u t₂ := by
  obtain ⟨s₁, s₂, hne⟩ := hnc
  let r₁ : ℝ := Int.fract (s₁ / T) * T
  let r₂ : ℝ := Int.fract (s₂ / T) * T
  have hr₁ : r₁ ∈ Icc 0 T := mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T s₁ hT)
  have hr₂ : r₂ ∈ Icc 0 T := mem_Icc_of_Ico (Int.fract_div_mul_self_mem_Ico T s₂ hT)
  have heq₁ : u s₁ = u r₁ := by
    conv_lhs => rw [← Int.fract_div_mul_self_add_zsmul_eq T s₁ hT.ne']
    exact hu_per.zsmul ⌊s₁ / T⌋ r₁
  have heq₂ : u s₂ = u r₂ := by
    conv_lhs => rw [← Int.fract_div_mul_self_add_zsmul_eq T s₂ hT.ne']
    exact hu_per.zsmul ⌊s₂ / T⌋ r₂
  exact ⟨r₁, hr₁, r₂, hr₂, by rwa [← heq₁, ← heq₂]⟩

/-- Strict periodic Jensen inequality for a continuous `T`-periodic nonconstant signal `u` and
strictly convex `g` on `I`. -/
theorem map_periodicAverage_lt_of_strictConvexOn_periodic {T : ℝ} (hT : 0 < T) {I : Set ℝ}
    {g u : ℝ → ℝ} (hg : StrictConvexOn ℝ I g) (hu_cont : Continuous u)
    (hu_per : Function.Periodic u T) (hu_mem : ∀ t, u t ∈ I)
    (hgu_int : IntervalIntegrable (fun t ↦ g (u t)) volume 0 T)
    (hnc : ∃ s₁ s₂ : ℝ, u s₁ ≠ u s₂) :
    g (periodicAverage T u) < periodicAverage T (fun t ↦ g (u t)) :=
  map_periodicAverage_lt_of_strictConvexOn hT hg hu_cont.continuousOn (fun t _ ↦ hu_mem t) hgu_int
    (exists_ne_mem_Icc_of_periodic hT hu_per hnc)

/-- Strict periodic Jensen inequality for a continuous `T`-periodic nonconstant signal `u` and
strictly concave `g` on `I`. -/
theorem lt_map_periodicAverage_of_strictConcaveOn_periodic {T : ℝ} (hT : 0 < T) {I : Set ℝ}
    {g u : ℝ → ℝ} (hg : StrictConcaveOn ℝ I g) (hu_cont : Continuous u)
    (hu_per : Function.Periodic u T) (hu_mem : ∀ t, u t ∈ I)
    (hgu_int : IntervalIntegrable (fun t ↦ g (u t)) volume 0 T)
    (hnc : ∃ s₁ s₂ : ℝ, u s₁ ≠ u s₂) :
    periodicAverage T (fun t ↦ g (u t)) < g (periodicAverage T u) :=
  lt_map_periodicAverage_of_strictConcaveOn hT hg hu_cont.continuousOn (fun t _ ↦ hu_mem t) hgu_int
    (exists_ne_mem_Icc_of_periodic hT hu_per hnc)

/-- **Periodic Bregman–Jensen identity**: for `0 < T`, `u` continuous on `[0, T]`, and `φ : ℝ → ℝ`
with `φ ∘ u` interval-integrable on `[0, T]`, the periodic average of
`bregmanDivergence φ (u t) (ODE.periodicAverage T u)` equals the Jensen gap
`ODE.periodicAverage T (φ ∘ u) - φ (ODE.periodicAverage T u)`. -/
theorem periodicAverage_bregmanDivergence_eq {T : ℝ} (hT : 0 < T) {φ u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hφu_int : IntervalIntegrable (fun t ↦ φ (u t)) volume 0 T) :
    periodicAverage T (fun t ↦ bregmanDivergence φ (u t) (periodicAverage T u)) =
      periodicAverage T (fun t ↦ φ (u t)) - φ (periodicAverage T u) := by
  let m : ℝ := periodicAverage T u
  let c : ℝ := fderiv ℝ φ m 1
  have hu_int : IntervalIntegrable u volume 0 T :=
    hu_cont.intervalIntegrable_of_Icc hT.le
  have hlin_eq : ∀ t, bregmanDivergence φ (u t) m =
      (φ (u t) - φ m) - c * (u t - m) := by
    intro t
    rw [bregmanDivergence_def]
    have hsmul : (fderiv ℝ φ m) (u t - m) = c * (u t - m) := by
      simpa only [c, smul_eq_mul, mul_one, mul_comm] using
        (fderiv ℝ φ m).map_smul (u t - m) (1 : ℝ)
    rw [hsmul]
  have hfun : (fun t ↦ bregmanDivergence φ (u t) (periodicAverage T u)) =
      fun t ↦ (φ (u t) - φ m) - c * (u t - m) := funext hlin_eq
  rw [hfun, periodicAverage_sub (f := fun t ↦ φ (u t) - φ m) (g := fun t ↦ c * (u t - m))
      (hφu_int.sub intervalIntegrable_const)
      ((hu_int.sub intervalIntegrable_const).const_mul c),
    periodicAverage_sub (f := fun t ↦ φ (u t)) (g := fun _ ↦ φ m)
      hφu_int intervalIntegrable_const,
    periodicAverage_const hT.ne', periodicAverage_const_mul,
    periodicAverage_sub (f := u) (g := fun _ ↦ m) hu_int intervalIntegrable_const,
    periodicAverage_const hT.ne']
  change (periodicAverage T fun t ↦ φ (u t)) - φ m - c * (m - m) =
    (periodicAverage T fun t ↦ φ (u t)) - φ m
  ring

/-! ### 3. Trigonometric periodic averages and strict-Jensen sharpness witness -/

/-- For `ω ≠ 0` and `T = 2 * π / ω`, `ODE.periodicAverage T (fun t ↦ sin (ω * t)) = 0`. -/
theorem periodicAverage_sin_two_pi_div {ω : ℝ} (hω : ω ≠ 0) :
    periodicAverage (2 * Real.pi / ω) (fun t ↦ Real.sin (ω * t)) = 0 := by
  let q : ℝ → ℝ := fun t ↦ -Real.cos (ω * t) / ω
  have hq_per : Function.Periodic q (2 * Real.pi / ω) := fun t ↦ by
    dsimp [q]
    have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by field_simp [hω]
    rw [harg, Real.cos_add_two_pi]
  have hq_deriv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi / ω), HasDerivAt q (Real.sin (ω * t)) t := by
    intro t _
    have hdc : HasDerivAt (fun r ↦ Real.cos (ω * r)) (-ω * Real.sin (ω * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul ω).cos
    refine (hdc.neg.div_const ω).congr_deriv ?_
    field_simp [hω]
  exact periodicAverage_deriv_eq_zero hq_per hq_deriv
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)

/-- For `ω ≠ 0` and `T = 2 * π / ω`, `ODE.periodicAverage T (fun t ↦ cos (ω * t)) = 0`. -/
theorem periodicAverage_cos_two_pi_div {ω : ℝ} (hω : ω ≠ 0) :
    periodicAverage (2 * Real.pi / ω) (fun t ↦ Real.cos (ω * t)) = 0 := by
  let q : ℝ → ℝ := fun t ↦ Real.sin (ω * t) / ω
  have hq_per : Function.Periodic q (2 * Real.pi / ω) := fun t ↦ by
    dsimp [q]
    have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by field_simp [hω]
    rw [harg, Real.sin_add_two_pi]
  have hq_deriv : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi / ω), HasDerivAt q (Real.cos (ω * t)) t := by
    intro t _
    have hds : HasDerivAt (fun r ↦ Real.sin (ω * r)) (ω * Real.cos (ω * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul ω).sin
    refine (hds.div_const ω).congr_deriv ?_
    field_simp [hω]
  exact periodicAverage_deriv_eq_zero hq_per hq_deriv
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)

/-- For `ω ≠ 0` and `T = 2 * π / ω`, `ODE.periodicAverage T (fun t ↦ sin (ω * t) ^ 2) = 1 / 2`. -/
theorem periodicAverage_sin_sq_two_pi_div {ω : ℝ} (hω : ω ≠ 0) :
    periodicAverage (2 * Real.pi / ω) (fun t ↦ Real.sin (ω * t) ^ 2) = 1 / 2 := by
  have hT_ne : 2 * Real.pi / ω ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω
  have hid : (fun t ↦ Real.sin (ω * t) ^ 2) =
      fun t ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos ((2 * ω) * t) := by
    ext t
    have h := Real.cos_two_mul (ω * t)
    have hsq := Real.sin_sq_add_cos_sq (ω * t)
    rw [show (2 * ω) * t = 2 * (ω * t) by ring]
    linarith
  have hcos2 : periodicAverage (2 * Real.pi / ω) (fun t ↦ Real.cos ((2 * ω) * t)) = 0 := by
    let q : ℝ → ℝ := fun t ↦ Real.sin ((2 * ω) * t) / (2 * ω)
    have h2ω : 2 * ω ≠ 0 := mul_ne_zero two_ne_zero hω
    have hq_per : Function.Periodic q (2 * Real.pi / ω) := fun t ↦ by
      dsimp [q]
      have harg : (2 * ω) * (t + 2 * Real.pi / ω) = (2 * ω) * t + (2 : ℕ) * (2 * Real.pi) := by
        push_cast; field_simp [hω]
      rw [harg, Real.sin_add_nat_mul_two_pi]
    have hq_d : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi / ω), HasDerivAt q (Real.cos ((2 * ω) * t)) t := by
      intro t _
      have hds : HasDerivAt (fun r ↦ Real.sin ((2 * ω) * r))
          ((2 * ω) * Real.cos ((2 * ω) * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (2 * ω)).sin
      refine (hds.div_const (2 * ω)).congr_deriv ?_
      field_simp [h2ω]
    exact periodicAverage_deriv_eq_zero hq_per hq_d
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  have hc_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * Real.cos ((2 * ω) * t)) volume
      0 (2 * Real.pi / ω) := by
    exact (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [hid, periodicAverage_sub (f := fun _ ↦ (1 / 2 : ℝ))
      (g := fun t ↦ (1 / 2 : ℝ) * Real.cos ((2 * ω) * t)) intervalIntegrable_const hc_int,
    periodicAverage_const hT_ne, periodicAverage_const_mul, hcos2]
  ring

/-- For `ω ≠ 0` and `T = 2 * π / ω`, `ODE.periodicAverage T (fun t ↦ cos (ω * t) ^ 2) = 1 / 2`. -/
theorem periodicAverage_cos_sq_two_pi_div {ω : ℝ} (hω : ω ≠ 0) :
    periodicAverage (2 * Real.pi / ω) (fun t ↦ Real.cos (ω * t) ^ 2) = 1 / 2 := by
  have hT_ne : 2 * Real.pi / ω ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω
  have hid : (fun t ↦ Real.cos (ω * t) ^ 2) = fun t ↦ 1 - Real.sin (ω * t) ^ 2 := by
    ext t; linarith [Real.sin_sq_add_cos_sq (ω * t)]
  have hs_int : IntervalIntegrable (fun t ↦ Real.sin (ω * t) ^ 2) volume 0 (2 * Real.pi / ω) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  rw [hid, periodicAverage_sub (f := fun _ ↦ (1 : ℝ)) (g := fun t ↦ Real.sin (ω * t) ^ 2)
      intervalIntegrable_const hs_int,
    periodicAverage_const hT_ne, periodicAverage_sin_sq_two_pi_div hω]
  norm_num

/-- For `ω ≠ 0` and `T = 2 * π / ω`,
`ODE.periodicAverage T (fun t ↦ sin (ω * t) * cos (ω * t)) = 0`. -/
theorem periodicAverage_sin_mul_cos_two_pi_div {ω : ℝ} (hω : ω ≠ 0) :
    periodicAverage (2 * Real.pi / ω) (fun t ↦ Real.sin (ω * t) * Real.cos (ω * t)) = 0 := by
  let q : ℝ → ℝ := fun t ↦ Real.sin (ω * t) ^ 2 / (2 * ω)
  have h2ω : 2 * ω ≠ 0 := mul_ne_zero two_ne_zero hω
  have hq_per : Function.Periodic q (2 * Real.pi / ω) := fun t ↦ by
    dsimp [q]
    have harg : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by field_simp [hω]
    rw [harg, Real.sin_add_two_pi]
  have hq_d : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi / ω),
      HasDerivAt q (Real.sin (ω * t) * Real.cos (ω * t)) t := by
    intro t _
    have hds : HasDerivAt (fun r ↦ Real.sin (ω * r)) (ω * Real.cos (ω * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul ω).sin
    refine ((hds.pow 2).div_const (2 * ω)).congr_deriv ?_
    field_simp [h2ω]; ring
  exact periodicAverage_deriv_eq_zero hq_per hq_d
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)

/-- **Sharpness of nonconstancy in strict periodic Jensen**: for the constant function `u ≡ 1` and
strictly convex `g(x) = x ^ 2`, the periodic Jensen gap on `[0, 2 * π]` vanishes. -/
private theorem periodicAverage_sq_const_eq_witness :
    StrictConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2) ∧
      periodicAverage (2 * Real.pi) (fun _ : ℝ ↦ (1 : ℝ) ^ 2) =
        (periodicAverage (2 * Real.pi) (fun _ : ℝ ↦ (1 : ℝ))) ^ 2 := by
  refine ⟨Even.strictConvexOn_pow (by decide) two_ne_zero, ?_⟩
  rw [periodicAverage_const Real.two_pi_pos.ne', periodicAverage_const Real.two_pi_pos.ne']

end PaperLib.ODE
