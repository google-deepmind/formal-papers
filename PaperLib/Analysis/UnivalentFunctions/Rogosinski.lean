module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff

/-!
# Jack's Boundary Lemma, Circle Mean-Square Bounds, and Rogosinski's Subordination Theorem

This module develops two classical pillars of geometric function theory on concentric discs in `ℂ`
under standard Lean axioms:

1. **Jack's boundary lemma** (I. S. Jack, *J. London Math. Soc.* (2) **3** (1971), 469–474): if
   `ω : ℂ → ℂ` is holomorphic on `Metric.ball 0 R` (`0 < r < R`) with `ω 0 = 0` and `‖ω ·‖`
   attains its maximum over `Metric.closedBall 0 r` at `z₀ ∈ Metric.sphere 0 r` with `ω z₀ ≠ 0`,
   then `z₀ * deriv ω z₀ = (k : ℂ) * ω z₀` for some real scalar `k ≥ 1`.
2. **Circle mean-square integrals and Rogosinski's subordination theorem** (J. E. Littlewood,
   *Proc. London Math. Soc.* (2) **23** (1925), 481–519; W. Rogosinski, *Proc. London Math. Soc.*
   (2) **48** (1943), 48–82; P. L. Duren, *Univalent Functions*, Grundlehren der mathematischen
   Wissenschaften **259**, Springer, 1983): `Complex.circleSquareMean`, its holomorphic `dslope`
   orthogonal splitting, polynomial Parseval identity, partial-sum Parseval inequality, Horner
   polynomial $L^2$ subordination bound, and Rogosinski's partial-sum inequality
   `∑ k ≤ n, ‖a_k‖ ^ 2 ≤ ∑ k ≤ n, ‖b_k‖ ^ 2` for subordinate holomorphic functions `f ≺ g`.

## Main declarations

- `Complex.exists_real_ge_one_mul_deriv_eq_of_isMaxOn_norm`: Jack's boundary lemma.
- `Complex.circleSquareMean`, `Complex.circleSquareMean_def`, `Complex.circleSquareMean_nonneg`,
  `Complex.circleSquareMean_const`, `Complex.circleSquareMean_zero_right`,
  `Complex.circleSquareMean_zero_left`, `Complex.circleSquareMean_congr`: circle $L^2$ mean API.
- `Complex.circleSquareMean_eq_add_mul_dslope`, `Complex.circleSquareMean_sum_mul_pow`,
  `Complex.sum_norm_taylorCoeffZero_sq_mul_pow_le_circleSquareMean`: Parseval identities & bounds.
- `Complex.circleSquareMean_sum_mul_pow_comp_le`,
  `Complex.IsSubordinate.sum_norm_taylorCoeffZero_sq_le`,
  `Complex.IsSubordinate.sum_Icc_norm_taylorCoeffZero_sq_le`: Horner polynomial $L^2$
  subordination and Rogosinski's coefficient inequalities.
- `Complex.exists_real_ge_one_mul_deriv_eq_sq_half`,
  `Complex.isSubordinate_sq_id_and_sum_norm_taylorCoeffZero_sq_eq`,
  `Complex.not_sum_norm_taylorCoeffZero_sq_le_const_one_id`: extremal & sharpness witnesses.

## References

* Prachi Prajna Dash, Jugal Kishore Prajapat, Naveen Kumari, *Radii for sections of functions
  convex in one direction*, arXiv:2406.13328 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Complex

/-! ### Jack's boundary lemma -/

private lemma hasDerivAt_normSq_comp_real {u : ℝ → ℂ} {u' : ℂ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s : ℝ ↦ normSq (u s)) (2 * (starRingEnd ℂ (u t) * u').re) t := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t hu
  refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by
      simp [normSq_apply, reCLM_apply, imCLM_apply])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
    sub_neg_eq_add]; ring

/-- **Jack's boundary lemma**: if `ω : ℂ → ℂ` is complex differentiable on `Metric.ball 0 R`
with `0 < r < R` and `ω 0 = 0`, and `‖ω ·‖` attains its maximum over `Metric.closedBall 0 r` at
`z₀ ∈ Metric.sphere 0 r` with `ω z₀ ≠ 0`, then `z₀ * deriv ω z₀ = (k : ℂ) * ω z₀` for some real
number `k ≥ 1`. -/
theorem exists_real_ge_one_mul_deriv_eq_of_isMaxOn_norm {ω : ℂ → ℂ} {r R : ℝ} {z₀ : ℂ}
    (hr : 0 < r) (hrR : r < R) (hω : DifferentiableOn ℂ ω (Metric.ball 0 R)) (hω0 : ω 0 = 0)
    (hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) r) (hωz₀ : ω z₀ ≠ 0)
    (hmax : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖ω z‖ ≤ ‖ω z₀‖) :
    ∃ k : ℝ, 1 ≤ k ∧ z₀ * deriv ω z₀ = (k : ℂ) * ω z₀ := by
  have hz₀_norm : ‖z₀‖ = r := by simpa [mem_sphere_zero_iff_norm] using hz₀
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (hz₀_norm ▸ hr)
  have hz₀_mem : z₀ ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff, hz₀_norm]; exact hrR
  have hω_at : DifferentiableAt ℂ ω z₀ := hω.differentiableAt (isOpen_ball.mem_nhds hz₀_mem)
  set u : ℂ := z₀ * deriv ω z₀ / ω z₀
  have hu_mul : z₀ * deriv ω z₀ = u * ω z₀ := (div_mul_cancel₀ _ hωz₀).symm
  have hu_im : u.im = 0 := by
    let γ : ℝ → ℂ := fun θ ↦ exp ((θ : ℂ) * I) * z₀
    have hγ0 : γ 0 = z₀ := by simp [γ]
    have hexp : HasDerivAt (fun θ : ℝ ↦ exp ((θ : ℂ) * I)) I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp
    have hcomp_d : HasDerivAt (fun θ : ℝ ↦ ω (γ θ)) ((I * z₀) * deriv ω z₀) 0 :=
      (hγ0.symm ▸ hω_at.hasDerivAt : HasDerivAt ω (deriv ω z₀) (γ 0)).scomp 0 (hexp.mul_const z₀)
    have hφ_max : IsLocalMax (fun θ : ℝ ↦ normSq (ω (γ θ))) 0 :=
      Filter.Eventually.of_forall fun θ ↦ by
        simp only [hγ0, normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hmax _ (by
          rw [mem_closedBall_zero_iff, norm_mul, norm_exp_ofReal_mul_I, one_mul, hz₀_norm])) 2
    have hzero := hφ_max.hasDerivAt_eq_zero (hasDerivAt_normSq_comp_real hcomp_d)
    rw [hγ0] at hzero
    have hcz : starRingEnd ℂ (ω z₀) * ω z₀ = (normSq (ω z₀) : ℂ) := by rw [mul_comm, mul_conj]
    have halg : starRingEnd ℂ (ω z₀) * ((I * z₀) * deriv ω z₀) =
        (normSq (ω z₀) : ℂ) * (I * u) := by
      rw [show (I * z₀) * deriv ω z₀ = I * (z₀ * deriv ω z₀) by ring, hu_mul]
      linear_combination (I * u) * hcz
    rw [halg, re_ofReal_mul, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub] at hzero
    nlinarith [normSq_pos.mpr hωz₀]
  have hu_re : 1 ≤ u.re := by
    have hmaps : MapsTo ω (Metric.ball 0 r) (Metric.closedBall (ω 0) ‖ω z₀‖) := fun z hz ↦ by
      rw [hω0, mem_closedBall_zero_iff]; exact hmax z (ball_subset_closedBall hz)
    have hschwarz : ∀ t ∈ Ioo (0 : ℝ) 1, ‖ω ((t : ℂ) * z₀)‖ ≤ t * ‖ω z₀‖ := fun t ht ↦ by
      have htz_ne : (t : ℂ) * z₀ ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ht.1.ne') hz₀_ne
      have htz_mem : (t : ℂ) * z₀ ∈ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1.le, hz₀_norm]
        exact mul_lt_of_lt_one_left hr ht.2
      have hdsl := norm_dslope_le_div_of_mapsTo_ball
        (hω.mono (ball_subset_ball hrR.le)) hmaps htz_mem
      rw [dslope_of_ne _ htz_ne, slope_def_field, hω0, sub_zero, sub_zero, norm_div, norm_mul,
        norm_real, Real.norm_of_nonneg ht.1.le, hz₀_norm, div_le_div_iff₀ (mul_pos ht.1 hr) hr]
        at hdsl
      exact le_of_mul_le_mul_right (by linarith) hr
    let ψ : ℝ → ℝ := fun t ↦ normSq (ω ((t : ℂ) * z₀)) - t ^ 2 * normSq (ω z₀)
    have hray_d : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z₀) z₀ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).ofReal_comp.mul_const z₀
    have hω_1 : HasDerivAt ω (deriv ω z₀) (((1 : ℝ) : ℂ) * z₀) := by simpa using hω_at.hasDerivAt
    have hsq_d : HasDerivAt (fun t : ℝ ↦ t ^ 2 * normSq (ω z₀)) (2 * normSq (ω z₀)) 1 := by
      simpa using ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (normSq (ω z₀)))
    have hψ_d : HasDerivAt ψ
        (2 * (starRingEnd ℂ (ω z₀) * (z₀ * deriv ω z₀)).re - 2 * normSq (ω z₀)) 1 := by
      simpa [ψ] using (hasDerivAt_normSq_comp_real (hω_1.scomp (1 : ℝ) hray_d)).fun_sub hsq_d
    have hslope_tendsto : Tendsto (slope ψ 1) (𝓝[<] (1 : ℝ))
        (𝓝 (2 * (starRingEnd ℂ (ω z₀) * (z₀ * deriv ω z₀)).re - 2 * normSq (ω z₀))) :=
      (hasDerivAt_iff_tendsto_slope.mp hψ_d).mono_left (nhdsWithin_mono 1 fun _ ht ↦ ne_of_lt ht)
    have hslope_nonneg : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), 0 ≤ slope ψ 1 t := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      rw [slope_def_field, show ψ 1 = 0 by simp [ψ], sub_zero]
      refine div_nonneg_of_nonpos ?_ (sub_nonpos.mpr ht.2.le)
      simpa [ψ, normSq_eq_norm_sq, sub_nonpos, mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (hschwarz t ht) 2
    have hd_nonneg := ge_of_tendsto hslope_tendsto hslope_nonneg
    have hconj : starRingEnd ℂ (ω z₀) * ω z₀ = (normSq (ω z₀) : ℂ) := by rw [mul_comm, mul_conj]
    have hcz : starRingEnd ℂ (ω z₀) * (z₀ * deriv ω z₀) = (normSq (ω z₀) : ℂ) * u := by
      rw [hu_mul]; linear_combination u * hconj
    rw [hcz, re_ofReal_mul] at hd_nonneg
    nlinarith [normSq_pos.mpr hωz₀]
  exact ⟨u.re, hu_re, by rw [hu_mul, show (u.re : ℂ) = u from Complex.ext rfl (by simp [hu_im])]⟩

/-! ### Circle mean-square integrals and Parseval partial-sum bounds -/

/-- The normalized circle mean-square integral
$(2\pi)^{-1} \int_0^{2\pi} \|f(r \mathrm{e}^{\mathrm{i}\theta})\|^2 \, \mathrm{d}\theta$ of
`f : ℂ → ℂ` on the circle of radius `r` centered at the origin. -/
noncomputable def circleSquareMean (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap 0 r θ)‖ ^ 2

/-- Definitional formula for `Complex.circleSquareMean`. -/
theorem circleSquareMean_def (f : ℂ → ℂ) (r : ℝ) :
    circleSquareMean f r =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (circleMap 0 r θ)‖ ^ 2 := by
  rw [circleSquareMean]

/-- The circle mean-square integral `Complex.circleSquareMean f r` is nonnegative. -/
theorem circleSquareMean_nonneg (f : ℂ → ℂ) (r : ℝ) : 0 ≤ circleSquareMean f r := by
  rw [circleSquareMean_def]
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _)

/-- Circle mean-square integral of a constant function. -/
@[simp]
theorem circleSquareMean_const (c : ℂ) (r : ℝ) : circleSquareMean (fun _ ↦ c) r = ‖c‖ ^ 2 := by
  rw [circleSquareMean_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-- Circle mean-square integral of the zero function. -/
theorem circleSquareMean_zero_left (r : ℝ) : circleSquareMean (fun _ ↦ 0) r = 0 := by simp

/-- Circle mean-square integral at radius `0`. -/
@[simp]
theorem circleSquareMean_zero_right (f : ℂ → ℂ) : circleSquareMean f 0 = ‖f 0‖ ^ 2 := by
  simpa [circleSquareMean_def] using circleSquareMean_const (f 0) 0

/-- Congruence of `Complex.circleSquareMean` along functions agreeing on `Metric.sphere 0 |r|`. -/
theorem circleSquareMean_congr {f g : ℂ → ℂ} {r : ℝ} (h : EqOn f g (Metric.sphere 0 |r|)) :
    circleSquareMean f r = circleSquareMean g r := by
  rw [circleSquareMean_def, circleSquareMean_def]
  exact congrArg _ (intervalIntegral.integral_congr fun θ _ ↦ by
    rw [h (circleMap_mem_sphere' 0 r θ)])

private lemma differentiableOn_dslope_ball {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 R) :=
  (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hR))).mpr hf

private lemma eq_add_mul_dslope_zero (f : ℂ → ℂ) (z : ℂ) : f z = f 0 + z * dslope f 0 z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [dslope_of_ne _ hz, slope_def_field, sub_zero, mul_div_cancel₀ _ hz, add_sub_cancel]

private lemma dslope_const_add_mul_zero (a : ℂ) {g : ℂ → ℂ} (hg : ContinuousAt g 0) :
    dslope (fun z ↦ a + z * g z) 0 = g := by
  ext z; by_cases hz : z = 0
  · subst hz; rw [dslope_same]
    refine HasDerivAt.deriv (hasDerivAt_iff_tendsto_slope.mpr
      ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_))
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [slope_def_field, sub_zero, zero_mul, add_zero, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hw]
  · rw [dslope_of_ne _ hz, slope_def_field, sub_zero, zero_mul, add_zero, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hz]

private lemma intervalIntegral_circleMap_eq_zero_of_map_zero {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DiffContOnCl ℂ h (Metric.ball 0 r)) (hh0 : h 0 = 0) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, h (circleMap 0 r θ)) = 0 := by
  have h1 := hh.circleIntegral_sub_inv_smul (mem_ball_self hr)
  have h2 := TauCeti.circleIntegral_sub_zpow_sub_one_smul h 0 hr.ne' 0
  simp only [zero_sub, zpow_neg_one, zpow_zero, smul_eq_mul, one_mul, hh0, mul_zero] at h1 h2
  exact (mul_eq_zero.mp (h2.symm.trans h1)).resolve_left I_ne_zero

private lemma norm_add_sq_complex (a w : ℂ) :
    ‖a + w‖ ^ 2 = ‖a‖ ^ 2 + 2 * (starRingEnd ℂ a * w).re + ‖w‖ ^ 2 := by
  simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, mul_re, conj_re, conj_im]; ring

private lemma circleSquareMean_const_add_of_map_zero (a : ℂ) {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DiffContOnCl ℂ h (Metric.ball 0 r)) (hh0 : h 0 = 0) :
    circleSquareMean (fun z ↦ a + h z) r = ‖a‖ ^ 2 + circleSquareMean h r := by
  have hcont : Continuous (fun θ : ℝ ↦ h (circleMap 0 r θ)) :=
    hh.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ ↦ by
      rw [closure_ball 0 hr.ne']; exact sphere_subset_closedBall (circleMap_mem_sphere 0 hr.le θ)
  have hint_h : IntervalIntegrable (fun θ : ℝ ↦ h (circleMap 0 r θ)) volume 0 (2 * Real.pi) :=
    hcont.intervalIntegrable 0 (2 * Real.pi)
  have hint_cross : IntervalIntegrable
      (fun θ : ℝ ↦ 2 * (starRingEnd ℂ a * h (circleMap 0 r θ)).re) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (continuous_re.comp (continuous_const.mul hcont))).intervalIntegrable
      0 (2 * Real.pi)
  have hint_sq : IntervalIntegrable (fun θ : ℝ ↦ ‖h (circleMap 0 r θ)‖ ^ 2) volume
      0 (2 * Real.pi) := (hcont.norm.pow 2).intervalIntegrable 0 (2 * Real.pi)
  have hcross_zero : (∫ θ in (0 : ℝ)..2 * Real.pi,
      2 * (starRingEnd ℂ a * h (circleMap 0 r θ)).re) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have hre := reCLM.intervalIntegral_comp_comm (hint_h.const_mul (starRingEnd ℂ a))
    simp only [reCLM_apply] at hre
    rw [hre, intervalIntegral.integral_const_mul,
      intervalIntegral_circleMap_eq_zero_of_map_zero hr hh hh0, mul_zero, zero_re, mul_zero]
  rw [circleSquareMean_def]
  have heq : (∫ θ in (0 : ℝ)..2 * Real.pi, ‖a + h (circleMap 0 r θ)‖ ^ 2) =
      (∫ _ in (0 : ℝ)..2 * Real.pi, ‖a‖ ^ 2) +
        (∫ θ in (0 : ℝ)..2 * Real.pi, 2 * (starRingEnd ℂ a * h (circleMap 0 r θ)).re) +
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖h (circleMap 0 r θ)‖ ^ 2 := by
    simp_rw [norm_add_sq_complex]
    rw [intervalIntegral.integral_add ((intervalIntegrable_const).add hint_cross) hint_sq,
      intervalIntegral.integral_add intervalIntegrable_const hint_cross]
  rw [heq, hcross_zero, add_zero, mul_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), ← circleSquareMean_def]

/-- Orthogonal `dslope` decomposition of `Complex.circleSquareMean`: for any `f : ℂ → ℂ`
complex differentiable on `Metric.ball 0 R` and `0 ≤ r < R`,
`circleSquareMean f r = ‖f 0‖ ^ 2 + r ^ 2 * circleSquareMean (dslope f 0) r`. -/
theorem circleSquareMean_eq_add_mul_dslope {f : ℂ → ℂ} {r R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hr0 : 0 ≤ r) (hrR : r < R) :
    circleSquareMean f r = ‖f 0‖ ^ 2 + r ^ 2 * circleSquareMean (dslope f 0) r := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · simp
  · have hh : DiffContOnCl ℂ (fun z ↦ z * dslope f 0 z) (Metric.ball 0 r) :=
      ((differentiableOn_id.mul (differentiableOn_dslope_ball (hrpos.trans hrR) hf)).mono
        (closure_ball_subset_closedBall.trans (closedBall_subset_ball hrR))).diffContOnCl
    rw [circleSquareMean_congr fun z _ ↦ eq_add_mul_dslope_zero f z,
      circleSquareMean_const_add_of_map_zero (f 0) hrpos hh (by simp),
      circleSquareMean_def, circleSquareMean_def, mul_left_comm (r ^ 2)]
    congr 2; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [norm_mul, norm_circleMap_zero, abs_of_nonneg hr0, mul_pow]

/-- Exact Parseval identity for complex polynomials on the circle of radius `r ≥ 0`. -/
theorem circleSquareMean_sum_mul_pow (c : ℕ → ℂ) (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) :
    circleSquareMean (fun z ↦ ∑ k ∈ Finset.range (n + 1), c k * z ^ k) r =
      ∑ k ∈ Finset.range (n + 1), ‖c k‖ ^ 2 * r ^ (2 * k) := by
  induction n generalizing c with
  | zero => simp
  | succ m ih =>
    let Q : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.range (m + 1), c (k + 1) * z ^ k
    have hQ : Differentiable ℂ Q := fun _ ↦
      DifferentiableAt.fun_sum fun k _ ↦ (differentiableAt_id.pow k).const_mul (c (k + 1))
    have hP_eq : (fun z ↦ ∑ k ∈ Finset.range (m + 2), c k * z ^ k) = fun z ↦ c 0 + z * Q z := by
      ext z; rw [Finset.sum_range_succ' _ (m + 1), pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_succ']; ring
    have hstep := circleSquareMean_eq_add_mul_dslope
      (f := fun z ↦ c 0 + z * Q z) (R := r + 1)
      ((differentiable_const (c 0)).add (differentiable_id.mul hQ)).differentiableOn
      hr0 (lt_add_one r)
    rw [hP_eq, hstep, dslope_const_add_mul_zero (c 0) hQ.continuous.continuousAt,
      ih (fun k ↦ c (k + 1)), zero_mul, add_zero, Finset.mul_sum,
      Finset.sum_range_succ' _ (m + 1), mul_zero, pow_zero, mul_one, add_comm]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_add, mul_one, pow_add]; ring

private lemma taylorCoeffZero_dslope_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero (dslope f 0) k = taylorCoeffZero f (k + 1) := by
  let a : ℕ → ℂ := fun n ↦ match n with | 0 => f 0 | m + 1 => taylorCoeffZero (dslope f 0) m
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) := fun z hz ↦ by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, a, pow_zero, mul_one]
    rw [← eq_sub_of_add_eq' (eq_add_mul_dslope_zero f z).symm]
    exact ((hasSum_taylorCoeffZero_mul_pow (differentiableOn_dslope_ball one_pos hf) hz).mul_left
      z).congr_fun fun m ↦ by rw [pow_succ']; ring
  exact (taylorCoeffZero_eq_of_hasSum_on_ball hsum (k + 1)).symm

/-- **Parseval partial-sum inequality**: for any `f : ℂ → ℂ` complex differentiable on
`Metric.ball 0 1`, any radius `0 ≤ r < 1`, and any `n : ℕ`, the weighted squared Taylor partial
sum is bounded above by `Complex.circleSquareMean f r`. -/
theorem sum_norm_taylorCoeffZero_sq_mul_pow_le_circleSquareMean {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖ ^ 2 * r ^ (2 * k)) ≤
      circleSquareMean f r := by
  induction n generalizing f with
  | zero =>
    rw [Finset.sum_range_one, mul_zero, pow_zero, mul_one, taylorCoeffZero_zero,
      circleSquareMean_eq_add_mul_dslope hf hr0 hr1]
    linarith [mul_nonneg (sq_nonneg r) (circleSquareMean_nonneg (dslope f 0) r)]
  | succ m ih =>
    rw [Finset.sum_range_succ' _ (m + 1), mul_zero, pow_zero, mul_one, taylorCoeffZero_zero,
      circleSquareMean_eq_add_mul_dslope hf hr0 hr1, add_comm]
    have hrewrite :
        (∑ k ∈ Finset.range (m + 1), ‖taylorCoeffZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) =
          r ^ 2 * ∑ k ∈ Finset.range (m + 1),
            ‖taylorCoeffZero (dslope f 0) k‖ ^ 2 * r ^ (2 * k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← taylorCoeffZero_dslope_zero hf k, mul_add, mul_one, pow_add]; ring
    rw [hrewrite]
    linarith [mul_le_mul_of_nonneg_left (ih (differentiableOn_dslope_ball one_pos hf))
      (sq_nonneg r)]

/-! ### Horner polynomial $L^2$ subordination and Rogosinski's theorem -/

/-- **Horner polynomial $L^2$ subordination bound**: if `φ : ℂ → ℂ` is complex differentiable on
`Metric.ball 0 R` (`1 < R`) with `φ 0 = 0` and `‖φ z‖ ≤ 1` on `Metric.sphere 0 1`, then for every
polynomial `Q(w) = ∑ k ∈ Finset.range (m + 1), b k * w ^ k`, the unit-circle mean square of
`Q ∘ φ` is at most `∑ k ∈ Finset.range (m + 1), ‖b k‖ ^ 2`. -/
theorem circleSquareMean_sum_mul_pow_comp_le {φ : ℂ → ℂ} {R : ℝ}
    (hR : 1 < R) (hφ : DifferentiableOn ℂ φ (Metric.ball 0 R)) (hφ0 : φ 0 = 0)
    (hφ_le : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖φ z‖ ≤ 1) (b : ℕ → ℂ) (m : ℕ) :
    circleSquareMean (fun z ↦ ∑ k ∈ Finset.range (m + 1), b k * (φ z) ^ k) 1 ≤
      ∑ k ∈ Finset.range (m + 1), ‖b k‖ ^ 2 := by
  induction m generalizing b with
  | zero => simp
  | succ n ih =>
    let Q₁ : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.range (n + 1), b (k + 1) * (φ z) ^ k
    have hQ₁_diff : DifferentiableOn ℂ Q₁ (Metric.ball 0 R) := fun z hz ↦
      DifferentiableWithinAt.fun_sum fun k _ ↦ ((hφ z hz).pow k).const_mul (b (k + 1))
    have hh_diff : DiffContOnCl ℂ (fun z ↦ φ z * Q₁ z) (Metric.ball 0 1) :=
      ((hφ.mul hQ₁_diff).mono
        (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR))).diffContOnCl
    have hhorner : (fun z ↦ ∑ k ∈ Finset.range (n + 2), b k * (φ z) ^ k) =
        fun z ↦ b 0 + φ z * Q₁ z := by
      ext z; rw [Finset.sum_range_succ' _ (n + 1), pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_succ']; ring
    rw [hhorner, circleSquareMean_const_add_of_map_zero (b 0) one_pos hh_diff (by simp [hφ0]),
      Finset.sum_range_succ' _ (n + 1), add_comm (∑ k ∈ Finset.range (n + 1), ‖b (k + 1)‖ ^ 2)]
    have hle_Q₁ : circleSquareMean (fun z ↦ φ z * Q₁ z) 1 ≤ circleSquareMean Q₁ 1 := by
      rw [circleSquareMean_def, circleSquareMean_def]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
      have hQ₁_cont : Continuous (fun θ : ℝ ↦ Q₁ (circleMap 0 1 θ)) :=
        (hQ₁_diff.continuousOn.mono (sphere_subset_ball hR)).comp_continuous
          (continuous_circleMap 0 1) fun θ ↦ circleMap_mem_sphere 0 zero_le_one θ
      have hφ_cont : Continuous (fun θ : ℝ ↦ φ (circleMap 0 1 θ)) :=
        (hφ.continuousOn.mono (sphere_subset_ball hR)).comp_continuous
          (continuous_circleMap 0 1) fun θ ↦ circleMap_mem_sphere 0 zero_le_one θ
      refine intervalIntegral.integral_mono_on (by positivity)
        (((hφ_cont.mul hQ₁_cont).norm.pow 2).intervalIntegrable 0 (2 * Real.pi))
        ((hQ₁_cont.norm.pow 2).intervalIntegrable 0 (2 * Real.pi)) fun θ _ ↦ ?_
      rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _)
          (hφ_le _ (circleMap_mem_sphere 0 zero_le_one θ))) 2
    linarith [ih fun k ↦ b (k + 1)]

private lemma exists_differentiableOn_taylor_remainder {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    ∃ R_n : ℂ → ℂ, DifferentiableOn ℂ R_n (Metric.ball 0 1) ∧
      ∀ w : ℂ, g w =
        (∑ k ∈ Finset.range (n + 1), taylorCoeffZero g k * w ^ k) + w ^ (n + 1) * R_n w := by
  induction n generalizing g with
  | zero =>
    exact ⟨dslope g 0, differentiableOn_dslope_ball one_pos hg,
      fun w ↦ by simpa using eq_add_mul_dslope_zero g w⟩
  | succ m ih =>
    obtain ⟨R_m, hRm, hdecomp⟩ := ih (differentiableOn_dslope_ball one_pos hg)
    refine ⟨R_m, hRm, fun w ↦ ?_⟩
    rw [eq_add_mul_dslope_zero g w, hdecomp w, Finset.sum_range_succ' _ (m + 1), pow_zero,
      mul_one, taylorCoeffZero_zero, mul_add, Finset.mul_sum]
    have hsum_eq : (∑ x ∈ Finset.range (m + 1), w * (taylorCoeffZero (dslope g 0) x * w ^ x)) =
        ∑ k ∈ Finset.range (m + 1), taylorCoeffZero g (k + 1) * w ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [taylorCoeffZero_dslope_zero hg k, pow_succ']; ring
    rw [hsum_eq, pow_succ']; ring

private lemma taylorCoeffZero_eq_of_eqOn_add_pow_mul {f₁ f₂ H : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (hf₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1))
    (hH : DifferentiableOn ℂ H (Metric.ball 0 1))
    {m : ℕ} (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, f₁ z = f₂ z + z ^ m * H z) :
    ∀ k < m, taylorCoeffZero f₁ k = taylorCoeffZero f₂ k := by
  induction m generalizing f₁ f₂ H with
  | zero => intro _ hk; omega
  | succ n ih =>
    have hf₁0 : f₁ 0 = f₂ 0 := by simpa using heq 0 (mem_ball_self one_pos)
    rintro (_ | j) hk
    · simp [hf₁0]
    · have hd₁ := differentiableOn_dslope_ball one_pos hf₁
      have hd₂ := differentiableOn_dslope_ball one_pos hf₂
      let G : ℂ → ℂ := fun z ↦ dslope f₂ 0 z + z ^ n * H z
      have hG_cont : ContinuousAt G 0 :=
        (hd₂.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt.add
          ((continuousAt_id.pow n).mul
            (hH.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt)
      have hf₁_eq : EqOn f₁ (fun z ↦ f₂ 0 + z * G z) (Metric.ball 0 1) := fun z hz ↦ by
        rw [heq z hz, eq_add_mul_dslope_zero f₂ z, pow_succ']; simp only [G]; ring
      have hdsl_congr : EqOn (dslope f₁ 0) G (Metric.ball 0 1) := fun z hz ↦ by
        by_cases hz0 : z = 0
        · subst hz0
          have hev := hf₁_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
          rw [dslope_same, hev.deriv_eq, ← dslope_same, dslope_const_add_mul_zero (f₂ 0) hG_cont]
        · rw [dslope_of_ne _ hz0, slope_def_field, hf₁_eq hz, hf₁0, sub_zero,
            add_sub_cancel_left, mul_div_cancel_left₀ _ hz0]
      rw [← taylorCoeffZero_dslope_zero hf₁ j, ← taylorCoeffZero_dslope_zero hf₂ j]
      exact ih hd₁ hd₂ hH (fun z hz ↦ hdsl_congr hz) j (Nat.lt_of_succ_lt_succ hk)

/-- **Rogosinski's theorem**: if `f, g : ℂ → ℂ` are complex differentiable on `Metric.ball 0 1`
and `f` is subordinate to `g` (`IsSubordinate f g`), then for every `n : ℕ`,
`∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖ ^ 2 ≤
  ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero g k‖ ^ 2`. -/
theorem IsSubordinate.sum_norm_taylorCoeffZero_sq_le {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hsub : IsSubordinate f g) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖ ^ 2) ≤
      ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero g k‖ ^ 2 := by
  obtain ⟨ω, hω, hfg⟩ := isSubordinate_iff.mp hsub
  obtain ⟨R_n, hRn, hg_decomp⟩ := exists_differentiableOn_taylor_remainder hg n
  let P : ℂ → ℂ := fun w ↦ ∑ k ∈ Finset.range (n + 1), taylorCoeffZero g k * w ^ k
  have hP_diff : Differentiable ℂ P := fun _ ↦
    DifferentiableAt.fun_sum fun k _ ↦ (differentiableAt_id.pow k).const_mul (taylorCoeffZero g k)
  have hPω_diff : DifferentiableOn ℂ (P ∘ ω) (Metric.ball 0 1) :=
    hP_diff.comp_differentiableOn hω.differentiableOn
  have hH_diff : DifferentiableOn ℂ
      (fun z ↦ dslope ω 0 z ^ (n + 1) * R_n (ω z)) (Metric.ball 0 1) :=
    ((differentiableOn_dslope_ball one_pos hω.differentiableOn).pow (n + 1)).mul
      (hRn.comp hω.differentiableOn hω.mapsTo)
  have hf_decomp : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      f z = (P ∘ ω) z + z ^ (n + 1) * (dslope ω 0 z ^ (n + 1) * R_n (ω z)) := fun z hz ↦ by
    have hωz : ω z = z * dslope ω 0 z := by simpa [hω.map_zero] using eq_add_mul_dslope_zero ω z
    rw [hfg hz, Function.comp_apply, hg_decomp (ω z), Function.comp_apply, hωz, mul_pow]; ring
  have hcoeff : ∀ k ∈ Finset.range (n + 1),
      taylorCoeffZero f k = taylorCoeffZero (P ∘ ω) k := fun k hk ↦
    taylorCoeffZero_eq_of_eqOn_add_pow_mul hf hPω_diff hH_diff hf_decomp k
      (Finset.mem_range.mp hk)
  have hcont : Continuous (fun r : ℝ ↦
      ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖ ^ 2 * r ^ (2 * k)) := by
    induction n + 1 with
    | zero => simpa using continuous_const
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (continuous_const.mul (continuous_pow (2 * m)))
  have htend : Tendsto (fun r : ℝ ↦
      ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖ ^ 2 * r ^ (2 * k))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖ ^ 2)) := by
    simpa using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
  rw [show (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖ ^ 2 * r ^ (2 * k)) =
      ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero (P ∘ ω) k‖ ^ 2 * r ^ (2 * k) from
    Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff k hk]]
  refine (sum_norm_taylorCoeffZero_sq_mul_pow_le_circleSquareMean
    hPω_diff hr.1.le hr.2 n).trans ?_
  let φ : ℂ → ℂ := fun ζ ↦ ω ((r : ℂ) * ζ) / (r : ℂ)
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 r⁻¹) := by
    refine (hω.differentiableOn.comp (differentiableOn_id.const_mul (r : ℂ)) fun ζ hζ ↦ ?_
      ).div_const (r : ℂ)
    rw [mem_ball_zero_iff] at hζ ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr.1.le]
    exact (mul_lt_mul_of_pos_left hζ hr.1).trans_eq (mul_inv_cancel₀ hr.1.ne')
  have hφ_le : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ‖φ ζ‖ ≤ 1 := fun ζ hζ ↦ by
    have hζ_norm : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
    have hrζ_mem : (r : ℂ) * ζ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr.1.le, hζ_norm, mul_one]
      exact hr.2
    have hle := hω.norm_le_norm hrζ_mem
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr.1.le, hζ_norm, mul_one] at hle
    simp only [φ, norm_div, norm_real, Real.norm_of_nonneg hr.1.le]
    exact (div_le_one hr.1).mpr hle
  have hmean_eq : circleSquareMean (P ∘ ω) r =
      circleSquareMean (fun ζ ↦ ∑ k ∈ Finset.range (n + 1),
        (taylorCoeffZero g k * (r : ℂ) ^ k) * (φ ζ) ^ k) 1 := by
    rw [circleSquareMean_def, circleSquareMean_def]
    refine congrArg _ (intervalIntegral.integral_congr fun θ _ ↦ ?_)
    have hrφ : (r : ℂ) * φ (circleMap 0 1 θ) = ω (circleMap 0 r θ) := by
      simp [φ, circleMap, mul_div_cancel₀ _ hr_ne]
    congr 2; simp only [Function.comp_apply, P]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc, ← mul_pow, hrφ]
  rw [hmean_eq]
  refine (circleSquareMean_sum_mul_pow_comp_le ((one_lt_inv₀ hr.1).mpr hr.2) hφ_diff
    (by simp [φ, hω.map_zero]) hφ_le (fun k ↦ taylorCoeffZero g k * (r : ℂ) ^ k) n).trans
    (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr.1.le, mul_pow, ← pow_mul]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)

/-- **Rogosinski's homogeneous partial-sum inequality**: if `f, g : ℂ → ℂ` are complex
differentiable on `Metric.ball 0 1` and `IsSubordinate f g`, then for every `n : ℕ`,
`∑ k ∈ Finset.Icc 1 n, ‖taylorCoeffZero f k‖ ^ 2 ≤
  ∑ k ∈ Finset.Icc 1 n, ‖taylorCoeffZero g k‖ ^ 2`. -/
theorem IsSubordinate.sum_Icc_norm_taylorCoeffZero_sq_le {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hsub : IsSubordinate f g) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, ‖taylorCoeffZero f k‖ ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 n, ‖taylorCoeffZero g k‖ ^ 2 := by
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  have hle := hsub.sum_norm_taylorCoeffZero_sq_le hf hg n
  rw [hrange, Finset.sum_insert h0_not_mem, Finset.sum_insert h0_not_mem, taylorCoeffZero_zero,
    taylorCoeffZero_zero, hsub.map_zero_eq] at hle
  linarith

/-! ### Extremal realizations and sharpness counterexamples -/

/-- Explicit realization of Jack's boundary lemma on `ω z = z ^ 2` at `z₀ = 1 / 2`: all boundary
hypotheses hold on `Metric.closedBall 0 (1 / 2)` with multiplier `k = 2 > 1`. -/
theorem exists_real_ge_one_mul_deriv_eq_sq_half :
    let ω : ℂ → ℂ := fun z ↦ z ^ 2
    DifferentiableOn ℂ ω (Metric.ball 0 1) ∧ ω 0 = 0 ∧
      (1 / 2 : ℂ) ∈ Metric.sphere (0 : ℂ) (1 / 2) ∧ ω (1 / 2 : ℂ) ≠ 0 ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2), ‖ω z‖ ≤ ‖ω (1 / 2 : ℂ)‖) ∧
      (1 / 2 : ℂ) * deriv ω (1 / 2 : ℂ) = ((2 : ℝ) : ℂ) * ω (1 / 2 : ℂ) := by
  refine ⟨differentiableOn_id.pow 2, by simp, by simp, by norm_num, fun z hz ↦ ?_, ?_⟩
  · rw [mem_closedBall_zero_iff] at hz
    simpa [norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] using
      pow_le_pow_left₀ (norm_nonneg z) hz 2
  · rw [(hasDerivAt_pow 2 (1 / 2 : ℂ)).deriv]; norm_num

/-- Non-identity sharpness witness for Rogosinski's theorem: `f z = z ^ 2` is subordinate to `id`
on `Metric.ball 0 1`, satisfies `‖taylorCoeffZero (fun z ↦ z ^ 2) 2‖ > ‖taylorCoeffZero id 2‖`
(showing termwise domination fails), yet attains exact equality in Rogosinski's partial-sum bound
at `n = 2`. -/
theorem isSubordinate_sq_id_and_sum_norm_taylorCoeffZero_sq_eq :
    IsSubordinate (fun z : ℂ ↦ z ^ 2) id ∧
      ‖taylorCoeffZero id 2‖ < ‖taylorCoeffZero (fun z : ℂ ↦ z ^ 2) 2‖ ∧
      (∑ k ∈ Finset.range 3, ‖taylorCoeffZero (fun z : ℂ ↦ z ^ 2) k‖ ^ 2) =
        ∑ k ∈ Finset.range 3, ‖taylorCoeffZero id k‖ ^ 2 := by
  have hω : IsSchwarzMap (fun z : ℂ ↦ z ^ 2) := by
    rw [isSchwarzMap_iff]
    refine ⟨differentiableOn_id.pow 2, fun z hz ↦ ?_, by simp⟩
    rw [mem_ball_zero_iff] at hz ⊢; rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
  have hsum_id : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (if n = 1 then (1 : ℂ) else 0) * z ^ n) (id z) := fun z _ ↦
    (hasSum_ite_eq (1 : ℕ) z).congr_fun fun n ↦ by split_ifs with h <;> simp [h]
  have hsum_sq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (if n = 2 then (1 : ℂ) else 0) * z ^ n) (z ^ 2) := fun z _ ↦
    (hasSum_ite_eq (2 : ℕ) (z ^ 2)).congr_fun fun n ↦ by split_ifs with h <;> simp [h]
  have hid_c := taylorCoeffZero_eq_of_hasSum_on_ball hsum_id
  have hsq_c := taylorCoeffZero_eq_of_hasSum_on_ball hsum_sq
  refine ⟨isSubordinate_iff.mpr ⟨fun z ↦ z ^ 2, hω, fun _ _ ↦ rfl⟩, ?_, ?_⟩
  · simp [hid_c, hsq_c]
  · simp [Finset.sum_range_succ, hid_c, hsq_c]

/-- Sharpness of the origin-fixing condition `ω 0 = 0` in Rogosinski's theorem: the constant map
`f z = 1` is not subordinate to `id`, and violates the partial-sum bound at `n = 0`. -/
theorem not_sum_norm_taylorCoeffZero_sq_le_const_one_id :
    ¬ IsSubordinate (fun _ : ℂ ↦ (1 : ℂ)) id ∧
      ¬ ((∑ k ∈ Finset.range 1, ‖taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) k‖ ^ 2) ≤
          ∑ k ∈ Finset.range 1, ‖taylorCoeffZero id k‖ ^ 2) :=
  ⟨fun h ↦ zero_ne_one (h.map_zero_eq.symm.trans rfl), by simp⟩

end Complex
