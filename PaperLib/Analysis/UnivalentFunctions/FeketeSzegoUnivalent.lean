module

public import PaperLib.Analysis.UnivalentFunctions.Grunsky

import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import PaperLib.Analysis.UnivalentFunctions.GrunskyInequality
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# First Grunsky Coefficient and the Bieberbach–Fekete–Szegő Bound for $\mathcal{S}$

This module derives the exact formula $\omega_{1,1} = a_3 - a_2^2$ for the $(1, 1)$ Grunsky
coefficient of a normalized schlicht function $f \in \mathcal{S}$ (`Complex.IsSchlicht`) on
`Metric.ball (0 : ℂ) 1`, deduces the Bieberbach–Fekete–Szegő inequality $|a_3 - a_2^2| \le 1$
from the Grunsky column square-sum bound (`Complex.tsum_grunsky_col_sq_le_of_isSchlicht`), and
verifies sharpness at the Koebe function `Complex.koebeFun`.

## Main declarations

* `Complex.grunskyCoeff_one_one`: $\omega_{1,1} = a_3 - a_2^2$ for $f \in \mathcal{S}$.
* `Complex.norm_iteratedDeriv_three_div_six_sub_sq_le_one`: $|a_3 - a_2^2| \le 1$ for
  $f \in \mathcal{S}$.
* `Complex.norm_iteratedDeriv_three_div_six_sub_sq_koebeFun`: $|a_3 - a_2^2| = 1$ for
  `Complex.koebeFun`.

## References

* Milutin Obradović, Nikola Tuneski, *Improvements of certain results of the class $\mathcal{S}$
  of univalent functions*, arXiv:2411.13102 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal Real Topology

namespace Complex

private lemma dslope_comm_complex (f : ℂ → ℂ) (x y : ℂ) : dslope f x y = dslope f y x := by
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  · rw [dslope_of_ne _ hxy.symm, dslope_of_ne _ hxy, slope_comm]

private lemma analyticOnNhd_dslope_zero {f : ℂ → ℂ} (hf : IsSchlicht f) :
    AnalyticOnNhd ℂ (dslope f 0) (Metric.ball 0 1) := by
  intro z hz
  have han : AnalyticAt ℂ (fun w ↦ Complex.exp (grunskyLog f w 0)) z :=
    ((analyticOnNhd_grunskyLog hf (z, 0) ⟨hz, mem_ball_self one_pos⟩).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl).cexp
  refine han.congr ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact exp_grunskyLog_eq_dslope hf hw (mem_ball_self one_pos)

private lemma eq_ofScalars_coeff_of_ball_unit {g : ℂ → ℂ} {a : ℕ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hs : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ z ^ n * a n) (g z)) (n : ℕ) :
    a n = ((n.factorial : ℂ)⁻¹) * iteratedDeriv n g 0 := by
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρ1 : (ρ : ℝ) < 1 := ENNReal.coe_lt_coe.mp hρ
    have hz : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg (NNReal.coe_nonneg ρ)]; exact hρ1
    have hlim : Tendsto (fun m : ℕ ↦ ‖((ρ : ℝ) : ℂ) ^ m * a m‖) atTop (𝓝 0) := by
      simpa using (hs _ hz).summable.tendsto_atTop_zero.norm
    have hlim' : Tendsto (fun m : ℕ ↦ ‖FormalMultilinearSeries.ofScalars ℂ a m‖ * (ρ : ℝ) ^ m)
        atTop (𝓝 0) := by
      refine hlim.congr fun m ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        Complex.norm_of_nonneg (NNReal.coe_nonneg ρ), mul_comm]
    exact FormalMultilinearSeries.le_radius_of_tendsto _ hlim'
  have hfp : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ a) 0 1 :=
    { r_le := hrad
      r_pos := zero_lt_one
      hasSum := fun {y} hy ↦ by
        rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) by simp, Metric.eball_coe] at hy
        change y ∈ Metric.ball (0 : ℂ) 1 at hy
        simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm, zero_add] using
          hs y hy }
  have h_an : AnalyticAt ℂ g 0 := hg 0 (mem_ball_self one_pos)
  have heq := hfp.hasFPowerSeriesAt.eq_formalMultilinearSeries h_an.hasFPowerSeriesAt
  rw [FormalMultilinearSeries.ofScalars_series_eq_iff] at heq
  simpa [div_eq_inv_mul] using congrFun heq n

private lemma iteratedDeriv_dslope_zero_of_analyticOnNhd {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1)) (n : ℕ) :
    ((n.factorial : ℂ)⁻¹) * iteratedDeriv n (dslope g 0) 0 =
      (((n + 1).factorial : ℂ)⁻¹) * iteratedDeriv (n + 1) g 0 := by
  have hd_an : AnalyticOnNhd ℂ (dslope g 0) (Metric.ball 0 1) :=
    ((_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg.differentiableOn).analyticOnNhd
      isOpen_ball
  have hd_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ z ^ m * (((m + 1).factorial : ℂ)⁻¹ * iteratedDeriv (m + 1) g 0))
        (dslope g 0 z) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [dslope_same]
      refine (hasSum_ite_eq 0 (deriv g 0)).congr_fun fun m ↦ ?_
      rcases m with _ | m
      · simp
      · simp [zero_pow (Nat.succ_ne_zero _)]
    · have hs := Complex.hasSum_taylorSeries_on_ball hg.differentiableOn hz
      have hs' : HasSum (fun m : ℕ ↦ z ^ m * (((m.factorial : ℂ)⁻¹) * iteratedDeriv m g 0))
          (g z) := by
        refine hs.congr_fun fun m ↦ ?_
        simp only [sub_zero, smul_eq_mul]
        ring
      have hshift := (hasSum_nat_add_iff' 1).mpr hs'
      rw [Finset.sum_range_one, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, inv_one,
        one_mul, iteratedDeriv_zero] at hshift
      have hds : dslope g 0 z = z⁻¹ * (g z - g 0) := by
        rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, div_eq_inv_mul]
      rw [hds]
      refine (hshift.mul_left z⁻¹).congr_fun fun m ↦ ?_
      rw [pow_succ', ← mul_assoc, ← mul_assoc, inv_mul_cancel_left₀ hz0]
      ring
  exact (eq_ofScalars_coeff_of_ball_unit hd_an hd_sum n).symm

/-- Exact formula for the $(1, 1)$ Grunsky coefficient of $f \in \mathcal{S}$:
$\omega_{1,1} = a_3 - a_2^2$, where $a_n = f^{(n)}(0) / n!$. -/
theorem grunskyCoeff_one_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    grunskyCoeff f 1 1 =
      (6 : ℂ)⁻¹ * iteratedDeriv 3 f 0 - ((2 : ℂ)⁻¹ * iteratedDeriv 2 f 0) ^ 2 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_an : AnalyticAt ℂ f 0 := (hf.differentiableOn.analyticOnNhd isOpen_ball) 0 h0
  have hd_an : AnalyticOnNhd ℂ (dslope f 0) (Metric.ball 0 1) :=
    analyticOnNhd_dslope_zero hf
  have h_id : ∀ t ∈ Metric.ball (0 : ℂ) 1,
      Complex.exp (grunskyLog f t 0) * deriv (fun z ↦ grunskyLog f t z) 0 =
        deriv (fun z ↦ dslope f z t) 0 := by
    intro t ht
    have hL_an : AnalyticAt ℂ (fun z ↦ grunskyLog f t z) 0 :=
      (analyticOnNhd_grunskyLog hf (t, 0) ⟨ht, h0⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl
    have hexp_d : HasDerivAt (fun z ↦ Complex.exp (grunskyLog f t z))
        (Complex.exp (grunskyLog f t 0) * deriv (fun z ↦ grunskyLog f t z) 0) 0 := by
      change HasDerivAt (Complex.exp ∘ fun z ↦ grunskyLog f t z) _ 0
      simpa [smul_eq_mul, mul_comm] using
        (Complex.hasDerivAt_exp (grunskyLog f t 0)).scomp 0 hL_an.differentiableAt.hasDerivAt
    have hev : (fun z ↦ Complex.exp (grunskyLog f t z)) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ dslope f z t := by
      filter_upwards [isOpen_ball.mem_nhds h0] with z hz
      exact exp_grunskyLog_eq_dslope hf ht hz
    rw [← hexp_d.deriv]
    exact Filter.EventuallyEq.deriv_eq hev
  have h_d0 : ∀ t ∈ Metric.ball (0 : ℂ) 1,
      deriv (fun z ↦ dslope f z t) 0 = dslope (dslope f 0) 0 t := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · have hds_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f z 0 = dslope f 0 z := fun z _ ↦
        dslope_comm_complex f z 0
      rw [Filter.EventuallyEq.deriv_eq
          (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0) hds_eq), dslope_same]
    · have hds_ne : ∀ᶠ z in 𝓝 (0 : ℂ), dslope f z t = (f t - f z) / (t - z) := by
        filter_upwards [(isOpen_ne (x := t)).mem_nhds ht0.symm] with z hz
        rw [dslope_comm_complex f z t, dslope_of_ne _ hz, slope_def_field,
          ← neg_sub (f t), ← neg_sub t, neg_div_neg_eq]
      rw [Filter.EventuallyEq.deriv_eq hds_ne]
      have hd_num : HasDerivAt (fun z : ℂ ↦ f t - f z) (-deriv f 0) 0 := by
        simpa using (hf_an.differentiableAt.hasDerivAt).const_sub (f t)
      have hd_den : HasDerivAt (fun z : ℂ ↦ t - z) (-1 : ℂ) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_sub t
      have hdiv : HasDerivAt (fun z : ℂ ↦ (f t - f z) / (t - z))
          ((-deriv f 0 * (t - 0) - (f t - f 0) * (-1)) / (t - 0) ^ 2) 0 :=
        hd_num.div hd_den (by simpa using ht0)
      rw [hdiv.deriv, hf.deriv_zero, dslope_of_ne _ ht0, slope_def_field,
        dslope_of_ne _ ht0, slope_def_field, dslope_same, hf.map_zero, hf.deriv_zero]
      simp only [sub_zero]
      field_simp [ht0]
      ring
  have h_prod : ∀ᶠ t in 𝓝 (0 : ℂ),
      dslope f 0 t * deriv (fun z ↦ grunskyLog f t z) 0 = dslope (dslope f 0) 0 t := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    rw [← exp_grunskyLog_eq_dslope hf ht h0, h_id t ht, h_d0 t ht]
  have hd_prod := Filter.EventuallyEq.deriv_eq h_prod
  have h_g_an : AnalyticAt ℂ (fun t ↦ deriv (fun z ↦ grunskyLog f t z) 0) 0 := by
    have hL2 : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ grunskyLog f p.1 p.2) (0, 0) :=
      analyticOnNhd_grunskyLog hf (0, 0) ⟨h0, h0⟩
    have he2 : AnalyticAt ℂ (fun t ↦ fderiv ℂ (fun p : ℂ × ℂ ↦ grunskyLog f p.1 p.2)
        (t, 0) (0, 1)) 0 :=
      ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp_of_eq
        (hL2.fderiv.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl) rfl
    refine he2.congr ?_
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    have hcomp : HasDerivAt (fun z ↦ grunskyLog f t z)
        (fderiv ℂ (fun p : ℂ × ℂ ↦ grunskyLog f p.1 p.2) (t, 0) (0, 1)) 0 := by
      have harg : HasDerivAt (fun z : ℂ ↦ (t, z)) ((0 : ℂ), (1 : ℂ)) 0 :=
        (hasDerivAt_const (0 : ℂ) t).prodMk (hasDerivAt_id (0 : ℂ))
      have hda := (analyticOnNhd_grunskyLog hf (t, 0) ⟨ht, h0⟩).differentiableAt
      exact hda.hasFDerivAt.comp_hasDerivAt 0 harg
    exact hcomp.deriv.symm
  rw [deriv_fun_mul (hd_an 0 h0).differentiableAt h_g_an.differentiableAt] at hd_prod
  have hd0_val : dslope f 0 0 = 1 := by simp [dslope_same, hf.deriv_zero]
  have hd1_val : deriv (dslope f 0) 0 = (2 : ℂ)⁻¹ * iteratedDeriv 2 f 0 := by
    have h := iteratedDeriv_dslope_zero_of_analyticOnNhd
      (hf.differentiableOn.analyticOnNhd isOpen_ball) 1
    simpa [iteratedDeriv_one] using h
  have hd2_val : dslope (dslope f 0) 0 0 = (2 : ℂ)⁻¹ * iteratedDeriv 2 f 0 := by
    rw [dslope_same]; exact hd1_val
  have hd3_val : deriv (dslope (dslope f 0) 0) 0 = (6 : ℂ)⁻¹ * iteratedDeriv 3 f 0 := by
    have h1 := iteratedDeriv_dslope_zero_of_analyticOnNhd hd_an 1
    have h2 := iteratedDeriv_dslope_zero_of_analyticOnNhd
      (hf.differentiableOn.analyticOnNhd isOpen_ball) 2
    simp only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, inv_one, one_mul] at h1
    rw [h1]
    have hfac : ((2 + 1).factorial : ℂ) = 6 := by norm_num [Nat.factorial]
    rw [hfac] at h2
    exact h2
  have hg0_val : deriv (fun z ↦ grunskyLog f 0 z) 0 = (2 : ℂ)⁻¹ * iteratedDeriv 2 f 0 := by
    have h := Filter.Eventually.self_of_nhds h_prod
    rw [hd0_val, one_mul, hd2_val] at h
    exact h
  rw [hd1_val, hd0_val, one_mul, hg0_val, hd3_val] at hd_prod
  have h11 : grunskyCoeff f 1 1 = deriv (fun t ↦ deriv (fun z ↦ grunskyLog f t z) 0) 0 := by
    simp only [grunskyCoeff_def, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      iteratedDeriv_one]
  rw [h11]
  linear_combination hd_prod

/-- **Bieberbach–Fekete–Szegő inequality for $\mathcal{S}$:** for every normalized schlicht
function $f \in \mathcal{S}$, $|a_3 - a_2^2| \le 1$. -/
theorem norm_iteratedDeriv_three_div_six_sub_sq_le_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖(6 : ℂ)⁻¹ * iteratedDeriv 3 f 0 - ((2 : ℂ)⁻¹ * iteratedDeriv 2 f 0) ^ 2‖ ≤ 1 := by
  rw [← grunskyCoeff_one_one hf]
  have hcol := tsum_grunsky_col_sq_le_of_isSchlicht hf le_rfl
  have hs := summable_grunsky_col_sq_of_isSchlicht hf le_rfl
  have h0_le : ‖grunskyCoeff f 1 1‖ ^ 2 ≤ 1 := by
    simpa using (hs.le_tsum 0 (fun q _ ↦ by positivity)).trans hcol
  nlinarith [norm_nonneg (grunskyCoeff f 1 1)]

/-- **Sharpness at the Koebe function:** `Complex.koebeFun` satisfies $|a_3 - a_2^2| = 1$. -/
theorem norm_iteratedDeriv_three_div_six_sub_sq_koebeFun :
    ‖(6 : ℂ)⁻¹ * iteratedDeriv 3 koebeFun 0 -
      ((2 : ℂ)⁻¹ * iteratedDeriv 2 koebeFun 0) ^ 2‖ = 1 := by
  have h2 : iteratedDeriv 2 koebeFun 0 = 4 := by
    have h2_0 := Complex.iteratedDeriv_two_rotatedKoebeFun_zero 0
    have hrot : rotatedKoebeFun 0 = koebeFun := by
      ext z; exact Complex.rotatedKoebeFun_zero z
    rw [hrot] at h2_0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h2_0
    linear_combination 2 * h2_0
  have h3 : iteratedDeriv 3 koebeFun 0 = 18 := by
    have hne1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 : ℂ) - z ≠ 0 := by
      intro z hz h0
      rw [mem_ball_zero_iff] at hz
      have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
      rw [hz1, norm_one] at hz
      exact lt_irrefl 1 hz
    let g1 : ℂ → ℂ := fun z ↦ (1 - z)⁻¹ ^ 2
    let g2 : ℂ → ℂ := fun z ↦ (2 - z) * (1 - z)⁻¹ ^ 2
    have hg1_an : AnalyticOnNhd ℂ g1 (Metric.ball 0 1) := fun z hz ↦
      ((analyticAt_const.sub analyticAt_id).inv (hne1 z hz)).pow 2
    have hg2_an : AnalyticOnNhd ℂ g2 (Metric.ball 0 1) := fun z hz ↦
      (analyticAt_const.sub analyticAt_id).mul (hg1_an z hz)
    have hd1 : dslope koebeFun 0 =ᶠ[𝓝 (0 : ℂ)] g1 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
      rcases eq_or_ne z 0 with rfl | hz0
      · rw [dslope_same, Complex.isSchlicht_koebeFun.deriv_zero]
        simp [g1]
      · rw [dslope_of_ne _ hz0, slope_def_field, Complex.koebeFun_apply, Complex.koebeFun_zero,
          sub_zero, sub_zero]
        dsimp [g1]
        field_simp [hz0]
    have hd2 : dslope g1 0 =ᶠ[𝓝 (0 : ℂ)] g2 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
      rcases eq_or_ne z 0 with rfl | hz0
      · rw [dslope_same]
        have hder : HasDerivAt g1 2 0 := by
          have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1 : ℂ) 0 := by
            simpa using (hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)
          have h2' := (h1.inv (by norm_num)).pow 2
          refine h2'.congr_deriv ?_; norm_num
        rw [hder.deriv]; simp [g2]
      · rw [dslope_of_ne _ hz0, slope_def_field, sub_zero]
        dsimp [g1, g2]
        have h1z : (1 : ℂ) - z ≠ 0 := hne1 z hz
        field_simp [hz0, h1z]
        ring
    have hd3 : dslope g2 0 0 = 3 := by
      rw [dslope_same]
      have hder : HasDerivAt g2 3 0 := by
        have h1 : HasDerivAt (fun w : ℂ ↦ 2 - w) (-1 : ℂ) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).const_sub (2 : ℂ)
        have h2' : HasDerivAt g1 2 0 := by
          have ha : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1 : ℂ) 0 := by
            simpa using (hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)
          refine ((ha.inv (by norm_num)).pow 2).congr_deriv ?_; norm_num
        refine (h1.mul h2').congr_deriv ?_
        simp only [g1, sub_zero, inv_one, one_pow]
        norm_num
      exact hder.deriv
    have hs1 := iteratedDeriv_dslope_zero_of_analyticOnNhd
      (Complex.isSchlicht_koebeFun.differentiableOn.analyticOnNhd isOpen_ball) 2
    have hs2 := iteratedDeriv_dslope_zero_of_analyticOnNhd hg1_an 1
    have hs3 := iteratedDeriv_dslope_zero_of_analyticOnNhd hg2_an 0
    rw [hd1.iteratedDeriv_eq 2] at hs1
    rw [hd2.iteratedDeriv_eq 1] at hs2
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul, zero_add, hd3] at hs1 hs2 hs3
    have hfac3 : ((2 + 1).factorial : ℂ) = 6 := by norm_num [Nat.factorial]
    rw [show (1 + 1 : ℕ) = 2 from rfl, ← hs3] at hs2
    rw [hfac3, show (2 + 1 : ℕ) = 3 from rfl] at hs1
    linear_combination -6 * hs1 - 6 * hs2
  rw [h2, h3]
  norm_num

end Complex
