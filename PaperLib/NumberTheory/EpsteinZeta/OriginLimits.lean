module

public import PaperLib.NumberTheory.EpsteinZeta.Derivatives

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Lower Crandall and Incomplete Bessel Partial Derivatives and Origin Limits

This module establishes closed-form multi-index partial derivative identities for the real and
complex lower Crandall functions $g_\nu$ and incomplete Bessel functions $G_\nu(k, \cdot)$ in
terms of the multivariate Crandall--Hermite derivative polynomials $P_{\alpha,\beta}$, together
with continuous origin limits of $\partial^\alpha G_\nu$, $\partial^\alpha g_\nu$, and
$\partial_u^\alpha G_\nu(k, u)$ at $r = 0$ and $(k, r) = (0, 0)$.

## Main declarations

* `Complex.partialDerivVec_lowerCrandall`, `Real.partialDerivVec_lowerCrandall`,
  `Complex.partialDerivVec_lowerCrandall_zero`, `Real.partialDerivVec_lowerCrandall_zero`:
  multi-index partial derivatives $\partial^\alpha g_\nu$ and exact origin evaluations.
* `Complex.partialDerivVec_incompleteBessel`, `Real.partialDerivVec_incompleteBessel`:
  multi-index partial derivatives $\partial_r^\alpha G_\nu(k, r)$ with respect to the second
  argument.
* `Complex.tendsto_partialDerivVec_upperCrandall_zero`,
  `Real.tendsto_partialDerivVec_upperCrandall_zero`,
  `Complex.tendsto_partialDerivVec_lowerCrandall_zero`,
  `Real.tendsto_partialDerivVec_lowerCrandall_zero`,
  `Complex.tendsto_partialDerivVec_incompleteBessel_zero_of_ne_zero`,
  `Complex.tendsto_partialDerivVec_incompleteBessel_zero`,
  `Real.tendsto_partialDerivVec_incompleteBessel_zero_of_ne_zero`,
  `Real.tendsto_partialDerivVec_incompleteBessel_zero`: continuous origin limits at $r = 0$ and
  $(k, r) = (0, 0)$.

## References

* Andreas A. Buchheit, Jonathan K. Busse, Torsten Keßler, Filipp N. Rybakov, *Zeta expansion for
  long-range interactions under periodic boundary conditions with applications to
  micromagnetics*, arXiv:2509.26274 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology

/-! ### Private kernel integrability helpers -/

private lemma image_div_sq_Ioo {a : ℝ} (ha : 0 < a) :
    (fun t : ℝ ↦ a / t ^ 2) '' Ioo 0 1 = Ioi a := by
  ext s; simp only [mem_image, Set.mem_Ioo, Set.mem_Ioi]; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have htsq : t ^ 2 < 1 := (sq_lt_one_iff₀ ht0.le).mpr ht1
    exact (lt_div_iff₀ (sq_pos_of_pos ht0)).mpr (by nlinarith)
  · intro hs
    refine ⟨Real.sqrt (a / s), ⟨Real.sqrt_pos.mpr (div_pos ha (ha.trans hs)), ?_⟩,
      by rw [Real.sq_sqrt (div_nonneg ha.le (ha.trans hs).le), div_div_cancel₀ ha.ne']⟩
    rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact (div_lt_one (ha.trans hs)).mpr hs

private lemma injOn_div_sq_Ioi {a : ℝ} (ha : 0 < a) : InjOn (fun t : ℝ ↦ a / t ^ 2) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ h
  rw [div_eq_div_iff (sq_pos_of_pos ht₁).ne' (sq_pos_of_pos ht₂).ne'] at h
  have hsq : t₁ ^ 2 = t₂ ^ 2 := mul_left_cancel₀ ha.ne' h.symm
  nlinarith [Set.mem_Ioi.mp ht₁, Set.mem_Ioi.mp ht₂]

private lemma hasDerivAt_div_sq (a : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ a / u ^ 2) (-2 * a / t ^ 3) t := by
  refine (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)).const_mul a).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ div_eq_mul_inv a (u ^ 2)) |>.congr_deriv ?_
  field_simp [ht]; ring

private lemma div_sq_jacobian_rpow (ν : ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    |-2 * a / t ^ 3| • ((a / t ^ 2) ^ (ν / 2 - 1) * Real.exp (-(a / t ^ 2))) =
      a ^ (ν / 2) * (2 * (t ^ (-ν - 1) * Real.exp (-a / t ^ 2))) := by
  have hpos : 0 < 2 * a / t ^ 3 := by positivity
  have hpow : (2 * a / t ^ 3) * (a / t ^ 2) ^ (ν / 2 - 1) = a ^ (ν / 2) * (2 * t ^ (-ν - 1)) := by
    rw [Real.div_rpow ha.le (sq_nonneg t), ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le,
      show (2 : ℕ) * (ν / 2 - 1) = ν - 2 by push_cast; ring,
      show (t : ℝ) ^ 3 = t ^ (3 : ℝ) by norm_cast, div_eq_mul_inv (2 * a), ← Real.rpow_neg ht.le,
      div_eq_mul_inv (a ^ (ν / 2 - 1)), ← Real.rpow_neg ht.le]
    have h1 : a * a ^ (ν / 2 - 1) = a ^ (ν / 2) := by
      calc a * a ^ (ν / 2 - 1) = a ^ (1 : ℝ) * a ^ (ν / 2 - 1) := by rw [Real.rpow_one]
        _ = a ^ (ν / 2) := by rw [← Real.rpow_add ha]; congr 1; ring
    calc 2 * a * t ^ (-3 : ℝ) * (a ^ (ν / 2 - 1) * t ^ (-(ν - 2)))
        = (a * a ^ (ν / 2 - 1)) * (2 * (t ^ (-3 : ℝ) * t ^ (-(ν - 2)))) := by ring
      _ = a ^ (ν / 2) * (2 * t ^ (-ν - 1)) := by
            rw [h1, ← Real.rpow_add ht]; congr 3; ring
  rw [smul_eq_mul, show -2 * a / t ^ 3 = -(2 * a / t ^ 3) by ring, abs_neg, abs_of_pos hpos,
    ← mul_assoc, hpow, neg_div]; ring

private lemma integrableOn_Ioo_rpow_mul_exp_neg_div_sq (ν : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-ν - 1) * Real.exp (-a / t ^ 2)) (Ioo 0 1) := by
  have himg := Real.integrableOn_rpow_mul_exp_neg_Ioi (s := ν / 2) ha
  rw [← image_div_sq_Ioo ha, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t ht ↦ (hasDerivAt_div_sq a ht.1.ne').hasDerivWithinAt)
    ((injOn_div_sq_Ioi ha).mono Ioo_subset_Ioi_self)] at himg
  have hmul := himg.congr_fun (fun t ht ↦ div_sq_jacobian_rpow ν ha ht.1) measurableSet_Ioo
  have hne : 2 * a ^ (ν / 2) ≠ 0 := mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos ha _).ne'
  exact IntegrableOn.congr_fun (hmul.const_mul (2 * a ^ (ν / 2))⁻¹)
    (fun t _ ↦ by field_simp [hne]) measurableSet_Ioo

private lemma aestronglyMeasurable_cpow_exp_kernel (p z w c : ℂ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ c * ((t : ℂ) ^ p * Complex.exp (-Real.pi * z / (t : ℂ) ^ 2) *
        Complex.exp (-Real.pi * w * (t : ℂ) ^ 2)))
      (volume.restrict (Ioo 0 1)) := by
  refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioo
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  exact ContinuousAt.continuousWithinAt (continuousAt_const.mul
    (((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.1.ne')).mul
      (Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.div (Complex.continuous_ofReal.continuousAt.pow 2)
          (pow_ne_zero 2 ht0)))).mul (Complex.continuous_exp.continuousAt.comp
            (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.pow 2)))))

private lemma norm_cpow_mul_exp_div_sq (ν z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * z / (t : ℂ) ^ 2)‖ =
      t ^ (-ν.re - 1) * Real.exp (-Real.pi * z.re / t ^ 2) := by
  have hre : (-Real.pi * z / (t : ℂ) ^ 2).re = -Real.pi * z.re / t ^ 2 := by
    rw [show (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re]; simp
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp, hre]; simp

private lemma exp_re_neg_pi_mul_sq_le {z : ℂ} {R t : ℝ} (hz : ‖z‖ ≤ R) (ht : t ∈ Ioo (0 : ℝ) 1) :
    Real.exp ((-Real.pi * z * (t : ℂ) ^ 2).re) ≤ Real.exp (Real.pi * R) := by
  apply Real.exp_le_exp.mpr
  calc (-Real.pi * z * (t : ℂ) ^ 2).re ≤ ‖-Real.pi * z * (t : ℂ) ^ 2‖ := Complex.re_le_norm _
    _ = Real.pi * ‖z‖ * t ^ 2 := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    _ ≤ Real.pi * R * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hz Real.pi_pos.le)
        (by nlinarith [ht.1, ht.2]) (sq_nonneg t)
        (mul_nonneg Real.pi_pos.le ((norm_nonneg z).trans hz))
    _ = Real.pi * R := mul_one _

private lemma integrableOn_upperCrandall_kernel (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * z / (t : ℂ) ^ 2)) (Ioo 0 1) := by
  refine (integrableOn_Ioo_rpow_mul_exp_neg_div_sq ν.re (mul_pos Real.pi_pos hz)).mono'
    (by simpa using aestronglyMeasurable_cpow_exp_kernel (-ν - 1) z 0 1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_cpow_mul_exp_div_sq ν z ht.1, neg_mul]

private lemma integrableOn_incompleteBessel_kernel (ν : ℂ) {a : ℝ} (ha : 0 < a) (z : ℂ) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * (a : ℂ) / (t : ℂ) ^ 2) *
        Complex.exp (-Real.pi * z * (t : ℂ) ^ 2)) (Ioo 0 1) := by
  refine ((integrableOn_Ioo_rpow_mul_exp_neg_div_sq ν.re (mul_pos Real.pi_pos ha)).const_mul
    (Real.exp (Real.pi * ‖z‖))).mono'
    (by simpa using aestronglyMeasurable_cpow_exp_kernel (-ν - 1) (a : ℂ) z 1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_mul, norm_cpow_mul_exp_div_sq ν (a : ℂ) ht.1, Complex.ofReal_re, Complex.norm_exp,
    neg_mul]
  exact (mul_le_mul_of_nonneg_left (exp_re_neg_pi_mul_sq_le le_rfl ht)
    (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le)).trans_eq (mul_comm _ _)

/-! ### Multi-index partial derivatives of lower Crandall and incomplete Bessel functions -/

namespace Complex

private lemma exists_ball_pole_free {z₀ : ℂ} (hz₀ : ∀ j : ℕ, z₀ + 2 * (j : ℂ) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ z ∈ ball z₀ δ, ∀ j : ℕ, δ ≤ ‖z + 2 * (j : ℂ)‖ := by
  let N : ℕ := Nat.ceil ‖z₀‖ + 1
  have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)
  let η : ℝ := min 1 ((Finset.range N).inf' hne fun j ↦ ‖z₀ + 2 * (j : ℂ)‖)
  have hη : 0 < η :=
    lt_min zero_lt_one ((Finset.lt_inf'_iff hne).mpr fun j _ ↦ norm_pos_iff.mpr (hz₀ j))
  have hle0 : ∀ j : ℕ, η ≤ ‖z₀ + 2 * (j : ℂ)‖ := fun j ↦ by
    by_cases hj : j < N
    · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hj))
    · have hj_ge : ‖z₀‖ + 1 ≤ (j : ℝ) := by
        have hcast : ((Nat.ceil ‖z₀‖ : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast not_lt.mp hj
        linarith [Nat.le_ceil ‖z₀‖]
      have hrev := norm_sub_norm_le (2 * (j : ℂ)) (-z₀)
      rw [norm_mul, norm_ofNat, norm_natCast, norm_neg] at hrev
      have hsub : 2 * (j : ℝ) - ‖z₀‖ ≤ ‖z₀ + 2 * (j : ℂ)‖ := by
        simpa [sub_eq_add_neg, add_comm] using hrev
      exact (min_le_left _ _).trans (by linarith [norm_nonneg z₀])
  refine ⟨η / 2, half_pos hη, by linarith [min_le_left 1 ((Finset.range N).inf' hne
    fun j ↦ ‖z₀ + 2 * (j : ℂ)‖)], fun z hz j ↦ ?_⟩
  have hdist : ‖z₀ - z‖ < η / 2 := by simpa [dist_eq_norm, norm_sub_rev] using mem_ball.mp hz
  have htri := norm_sub_norm_le (z₀ + 2 * (j : ℂ)) (z₀ - z)
  have hsub : z₀ + 2 * (j : ℂ) - (z₀ - z) = z + 2 * (j : ℂ) := by ring
  rw [hsub] at htri
  linarith [hle0 j]

private lemma partialDerivVec_lowerCrandall_of_re_pos {ν : ℂ} (hν : 0 < ν.re) {d : ℕ}
    (α : MultiIndex d) (u : Fin d → ℂ) :
    partialDerivVec ℂ α (lowerCrandall ν) u =
      ∑ β ∈ α.iicFinset,
        crandallPoly α β u *
          lowerCrandall (ν + 2 * (α.degree : ℂ) - 2 * (β.degree : ℂ)) u := by
  have hK : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (ν - 1)) (Ioo 0 1) := by
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (ν.re - 1)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    refine hrpow.mono' (ContinuousOn.aestronglyMeasurable (fun t ht ↦
      (continuousAt_ofReal_cpow_const t (ν - 1) (Or.inr ht.1.ne')).continuousWithinAt)
      measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_cpow_eq_rpow_re_of_pos ht.1]; simp
  have hfun : lowerCrandall ν (d := d) = fun z : Fin d → ℂ ↦
      2 * ∫ t in Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (ν - 1) * Complex.exp (-Real.pi * euclidSq z * (t : ℂ) ^ 2) :=
    funext (lowerCrandall_eq_integral hν)
  rw [hfun, partialDerivVec_two_mul_integral_exp_mul_sq hK α u]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hle : β ≤ α := MultiIndex.mem_iicFinset_iff.mp hβ
  have hdeg : β.degree ≤ α.degree := by
    simpa [MultiIndex.degree_def] using Finset.sum_le_sum fun i _ ↦ hle i
  have hre' : 0 < (ν + 2 * (α.degree : ℂ) - 2 * (β.degree : ℂ)).re := by
    have : (2 * (α.degree : ℝ) - 2 * (β.degree : ℝ)) ≥ 0 := by
      have : (β.degree : ℝ) ≤ (α.degree : ℝ) := by exact_mod_cast hdeg
      linarith
    simp only [add_re, sub_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, zero_mul,
      sub_zero]
    linarith
  rw [lowerCrandall_eq_integral hre']
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
  congr 1
  rw [← cpow_natCast, ← cpow_add _ _ htc]
  congr 1; rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hdeg]; ring

/-- **Higher-order multi-index partial derivative of the complex lower Crandall function**:
for $\nu \in \mathbb{C}$ avoiding the poles $-2\mathbb{N}_0$, $\alpha \in \mathbb{N}_0^d$, and
$u \in \mathbb{C}^d$,
$$\partial^\alpha g_\nu(u) = \sum_{\beta \le \alpha} P_{\alpha,\beta}(u)\,
g_{\nu + 2|\alpha| - 2|\beta|}(u).$$ -/
theorem partialDerivVec_lowerCrandall {ν : ℂ} (hν : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0) {d : ℕ}
    (α : MultiIndex d) (u : Fin d → ℂ) :
    partialDerivVec ℂ α (lowerCrandall ν) u =
      ∑ β ∈ α.iicFinset,
        crandallPoly α β u *
          lowerCrandall (ν + 2 * (α.degree : ℂ) - 2 * (β.degree : ℂ)) u := by
  let V : Set ℂ := {z : ℂ | ∀ j : ℕ, z + 2 * (j : ℂ) ≠ 0}
  have hV_open : IsOpen V := isOpen_iff_mem_nhds.mpr fun z₀ hz₀ ↦ by
    obtain ⟨δ, hδ, _, hle⟩ := exists_ball_pole_free hz₀
    exact Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun z hz j h0 ↦
      (hδ.trans_le (hle z hz j)).ne' (by rw [h0, norm_zero])
  let a_poly : ℕ → (Fin d → ℂ) → ℂ := fun j w ↦
    ((2 : ℂ) * ((-(Real.pi : ℂ)) * euclidSq w) ^ j) * ((j.factorial : ℂ))⁻¹
  have ha_diff : ∀ j : ℕ, Differentiable ℂ (a_poly j) := fun j w ↦
    ((((differentiable_euclidSq w).const_mul (-(Real.pi : ℂ))).fun_pow j).const_mul
      (2 : ℂ)).mul_const ((j.factorial : ℂ)⁻¹)
  obtain ⟨R₀, hR₀⟩ := (isCompact_closedBall u 1).exists_bound_of_continuousOn
    differentiable_euclidSq.continuous.continuousOn
  let R : ℝ := max R₀ 0
  have ha_bound : ∀ j : ℕ, ∀ w ∈ closedBall u 1,
      ‖a_poly j w‖ ≤ 2 * ((Real.pi * R) ^ j / (j.factorial : ℝ)) := fun j w hw ↦ by
    have hwR : ‖euclidSq w‖ ≤ R := (hR₀ w hw).trans (le_max_left _ _)
    dsimp [a_poly]
    rw [ ← div_eq_mul_inv, norm_div, norm_mul, norm_ofNat, norm_pow, norm_mul, norm_neg, norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_natCast, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hwR Real.pi_pos.le) j) (Nat.cast_nonneg _)) zero_le_two
  let c : ℕ → ℂ := fun j ↦ partialDerivVec ℂ α (a_poly j) u
  have hc_bound' : ∀ j : ℕ, ‖c j‖ ≤
      (2 * (α.factorial : ℝ) * 2 ^ α.degree) *
        ((Real.pi * R) ^ j / (j.factorial : ℝ)) := fun j ↦ by
    have hb := norm_partialDerivVec_le_of_bound isOpen_ball
      (ha_diff j).differentiableOn (r := 1 / 2) (by positivity)
      (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
      (fun w hw ↦ ha_bound j w (ball_subset_closedBall hw)) α
    calc ‖c j‖ ≤ 2 * ((Real.pi * R) ^ j / (j.factorial : ℝ)) * (α.factorial : ℝ) *
          (1 / 2 : ℝ)⁻¹ ^ α.degree := hb
      _ = (2 * (α.factorial : ℝ) * 2 ^ α.degree) *
          ((Real.pi * R) ^ j / (j.factorial : ℝ)) := by norm_num; ring
  have hLHS_eq : ∀ z ∈ V, partialDerivVec ℂ α (lowerCrandall z) u =
      ∑' j : ℕ, (z + 2 * (j : ℂ))⁻¹ * c j := by
    intro z hz
    obtain ⟨δ, hδ, _, hle⟩ := exists_ball_pole_free hz
    have hz_le : ∀ j : ℕ, δ ≤ ‖z + 2 * (j : ℂ)‖ := hle z (mem_ball_self hδ)
    have hfun : lowerCrandall z (d := d) = fun w ↦ ∑' j : ℕ, (z + 2 * (j : ℂ))⁻¹ * a_poly j w := by
      funext w; rw [lowerCrandall_def]
      exact tsum_congr fun j ↦ by dsimp [a_poly]; rw [div_eq_mul_inv, mul_inv]; ring
    rw [hfun]
    have hsum := hasSum_partialDerivVec_tsum (ι := ℕ) (u₀ := u) zero_lt_one
      (f := fun j w ↦ (z + 2 * (j : ℂ))⁻¹ * a_poly j w)
      (M := fun j ↦ (2 / δ) * ((Real.pi * R) ^ j / (j.factorial : ℝ)))
      (fun j ↦ ((ha_diff j).const_mul _).differentiableOn)
      ((Real.summable_pow_div_factorial (Real.pi * R)).mul_left (2 / δ))
      (fun j w hw ↦ by
        rw [norm_mul, norm_inv]
        calc ‖z + 2 * (j : ℂ)‖⁻¹ * ‖a_poly j w‖
            ≤ δ⁻¹ * (2 * ((Real.pi * R) ^ j / (j.factorial : ℝ))) :=
              mul_le_mul (inv_anti₀ hδ (hz_le j)) (ha_bound j w (ball_subset_closedBall hw))
                (norm_nonneg _) (inv_nonneg.mpr hδ.le)
          _ = (2 / δ) * ((Real.pi * R) ^ j / (j.factorial : ℝ)) := by ring) α
    rw [← hsum.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    have hcd : ContDiffAt ℂ α.degree (a_poly j) u :=
      ((ha_diff j).contDiff_of_finiteDimensional.contDiffAt (x := u)).of_le le_top
    exact partialDerivVec_smul (z + 2 * (j : ℂ))⁻¹ hcd
  have hLHS_diff : DifferentiableOn ℂ (fun z ↦ partialDerivVec ℂ α (lowerCrandall z) u) V := by
    refine DifferentiableOn.congr (f := fun z ↦ ∑' j : ℕ, (z + 2 * (j : ℂ))⁻¹ * c j)
      (fun z₀ hz₀ ↦ ?_) hLHS_eq
    obtain ⟨δ, hδ, _, hle⟩ := exists_ball_pole_free hz₀
    let K_c : ℝ := 2 * (α.factorial : ℝ) * 2 ^ α.degree
    have hball : DifferentiableOn ℂ (fun z ↦ ∑' j : ℕ, (z + 2 * (j : ℂ))⁻¹ * c j) (ball z₀ δ) := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        ((Real.summable_pow_div_factorial (Real.pi * R)).mul_left (K_c / δ))
        (fun j z hz ↦ ?_) isOpen_ball fun j z hz ↦ ?_
      · have hne : id z + 2 * (j : ℂ) ≠ 0 := fun h0 ↦ by
          rw [id_eq] at h0
          exact (hδ.trans_le (hle z hz j)).ne' (by rw [h0, norm_zero])
        exact ((((differentiableAt_id (𝕜 := ℂ)).add_const (2 * (j : ℂ))).inv hne).mul_const
          (c j)).differentiableWithinAt
      · rw [norm_mul, norm_inv]
        calc ‖z + 2 * (j : ℂ)‖⁻¹ * ‖c j‖
            ≤ δ⁻¹ * (K_c * ((Real.pi * R) ^ j / (j.factorial : ℝ))) :=
              mul_le_mul (inv_anti₀ hδ (hle z hz j)) (hc_bound' j) (norm_nonneg _)
                (inv_nonneg.mpr hδ.le)
          _ = (K_c / δ) * ((Real.pi * R) ^ j / (j.factorial : ℝ)) := by ring
    exact (hball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).differentiableWithinAt
  have hlow_z_diff : ∀ m : ℕ, DifferentiableOn ℂ
      (fun z ↦ lowerCrandall (z + 2 * (m : ℂ)) u) V := fun m z₀ hz₀ ↦ by
    have hz₀_m : ∀ j : ℕ, (z₀ + 2 * (m : ℂ)) + 2 * (j : ℂ) ≠ 0 := fun j ↦ by
      simpa [show (z₀ + 2 * (m : ℂ)) + 2 * (j : ℂ) = z₀ + 2 * ((m + j : ℕ) : ℂ) by
        push_cast; ring] using hz₀ (m + j)
    obtain ⟨δ, hδ, _, hle⟩ := exists_ball_pole_free hz₀_m
    have hball : DifferentiableOn ℂ (fun z ↦ ∑' j : ℕ,
        ((z + 2 * (m : ℂ)) + 2 * (j : ℂ))⁻¹ * a_poly j u) (ball z₀ δ) := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        ((Real.summable_pow_div_factorial (Real.pi * R)).mul_left (2 / δ))
        (fun j z hz ↦ ?_) isOpen_ball fun j z hz ↦ ?_
      · have hmem : z + 2 * (m : ℂ) ∈ ball (z₀ + 2 * (m : ℂ)) δ := by
          simpa [mem_ball, dist_eq_norm] using mem_ball.mp hz
        have hne : (id z + 2 * (m : ℂ)) + 2 * (j : ℂ) ≠ 0 := fun h0 ↦ by
          rw [id_eq] at h0
          exact (hδ.trans_le (hle _ hmem j)).ne' (by rw [h0, norm_zero])
        exact ((((((differentiableAt_id (𝕜 := ℂ)).add_const (2 * (m : ℂ))).add_const
          (2 * (j : ℂ))).inv hne).mul_const (a_poly j u)).differentiableWithinAt)
      · have hmem : z + 2 * (m : ℂ) ∈ ball (z₀ + 2 * (m : ℂ)) δ := by
          simpa [mem_ball, dist_eq_norm] using mem_ball.mp hz
        rw [norm_mul, norm_inv]
        calc ‖(z + 2 * (m : ℂ)) + 2 * (j : ℂ)‖⁻¹ * ‖a_poly j u‖
            ≤ δ⁻¹ * (2 * ((Real.pi * R) ^ j / (j.factorial : ℝ))) :=
              mul_le_mul (inv_anti₀ hδ (hle _ hmem j))
                (ha_bound j u (mem_closedBall_self zero_le_one))
                (norm_nonneg _) (inv_nonneg.mpr hδ.le)
          _ = (2 / δ) * ((Real.pi * R) ^ j / (j.factorial : ℝ)) := by ring
    have heq : (fun z ↦ lowerCrandall (z + 2 * (m : ℂ)) u) =
        fun z ↦ ∑' j : ℕ, ((z + 2 * (m : ℂ)) + 2 * (j : ℂ))⁻¹ * a_poly j u := by
      funext z; rw [lowerCrandall_def]
      exact tsum_congr fun j ↦ by dsimp [a_poly]; rw [div_eq_mul_inv, mul_inv]; ring
    rw [heq]
    exact (hball.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).differentiableWithinAt
  have hRHS_diff : DifferentiableOn ℂ
      (fun z ↦ ∑ β ∈ α.iicFinset, crandallPoly α β u *
        lowerCrandall (z + 2 * (α.degree : ℂ) - 2 * (β.degree : ℂ)) u) V := by
    intro z hz
    refine DifferentiableWithinAt.fun_sum fun β hβ ↦ ?_
    have hdeg : β.degree ≤ α.degree := by
      have hle := MultiIndex.mem_iicFinset_iff.mp hβ
      simpa [MultiIndex.degree_def] using Finset.sum_le_sum fun i _ ↦ hle i
    have hshift : ∀ w : ℂ, w + 2 * (α.degree : ℂ) - 2 * (β.degree : ℂ) =
        w + 2 * ((α.degree - β.degree : ℕ) : ℂ) := fun w ↦ by
      rw [Nat.cast_sub hdeg]; ring
    simp_rw [hshift]
    exact (hlow_z_diff (α.degree - β.degree) z hz).const_mul _
  obtain ⟨δ, hδ, _, hle_ν⟩ := exists_ball_pole_free hν
  let sgn : ℝ := if 0 ≤ ν.im then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_im : 0 ≤ sgn * ν.im := by
    dsimp [sgn]; split_ifs with h <;> nlinarith
  let H : Set ℂ := {z : ℂ | 0 < sgn * z.im}
  have hH_open : IsOpen H := isOpen_Ioi.preimage (continuous_const.mul continuous_im)
  have hH_conv : Convex ℝ H :=
      fun x (hx : 0 < sgn * x.im) y (hy : 0 < sgn * y.im) a b ha hb hab ↦ by
    change 0 < sgn * (a • x + b • y).im
    simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · nlinarith [mul_pos ha' hx, mul_nonneg hb hy.le]
  have hHV : H ⊆ V := fun z (hz : 0 < sgn * z.im) j h0 ↦ by
    have him : z.im = 0 := by simpa using congr_arg im h0
    rw [him, mul_zero] at hz
    exact lt_irrefl 0 hz
  have hBV : ball ν δ ⊆ V := fun z hz j h0 ↦
    (hδ.trans_le (hle_ν z hz j)).ne' (by rw [h0, norm_zero])
  let W : Set ℂ := H ∪ ball ν δ
  have hW_open : IsOpen W := hH_open.union isOpen_ball
  have hWV : W ⊆ V := union_subset hHV hBV
  let w_mid : ℂ := ν + ((sgn * (δ / 2) : ℝ) : ℂ) * I
  have hw_H : w_mid ∈ H := by
    change 0 < sgn * w_mid.im
    have him : w_mid.im = ν.im + sgn * (δ / 2) := by simp [w_mid]
    rw [him]; nlinarith [hsgn_sq, hsgn_im, hδ]
  have hw_B : w_mid ∈ ball ν δ := by
    rw [mem_ball, dist_eq_norm]
    have hsub : w_mid - ν = ((sgn * (δ / 2) : ℝ) : ℂ) * I := by dsimp [w_mid]; ring
    have hnorm_sgn : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    rw [hsub, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, hnorm_sgn, one_mul,
      abs_of_pos (half_pos hδ)]
    linarith
  have hW_pre : IsPreconnected W :=
    hH_conv.isPreconnected.union w_mid hw_H hw_B (convex_ball ν δ).isPreconnected
  let z_ref : ℂ := 1 + (sgn : ℂ) * I
  have hz_ref_H : z_ref ∈ H := by
    change 0 < sgn * z_ref.im
    have him : z_ref.im = sgn := by simp [z_ref]
    rw [him, hsgn_sq]; exact zero_lt_one
  have hfreq : ∃ᶠ z in 𝓝[≠] z_ref,
      partialDerivVec ℂ α (lowerCrandall z) u =
        ∑ β ∈ α.iicFinset, crandallPoly α β u *
          lowerCrandall (z + 2 * (α.degree : ℂ) - 2 * (β.degree : ℂ)) u := by
    rw [Filter.frequently_iff]; intro U₀ hU₀
    obtain ⟨U₁, hU₁_open, hz₁, hU₁_sub⟩ := mem_nhdsWithin.mp hU₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU₁_open z_ref hz₁
    let η' : ℝ := min (ε / 2) (1 / 2)
    have hη' : 0 < η' := lt_min (half_pos hε) (by norm_num)
    let z' : ℂ := z_ref + (η' : ℂ)
    have hz'_mem : z' ∈ U₁ \ {z_ref} := by
      refine ⟨hball ?_, fun h ↦ ?_⟩
      · rw [mem_ball, dist_eq_norm, show z' - z_ref = (η' : ℂ) by dsimp [z']; ring,
          norm_real, Real.norm_of_nonneg hη'.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      · have hre := congr_arg re (mem_singleton_iff.mp h)
        simp only [z', add_re, ofReal_re] at hre
        linarith
    have hz'_re : 0 < z'.re := by
      simp only [z', z_ref, add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      linarith
    exact ⟨z', hU₁_sub hz'_mem, partialDerivVec_lowerCrandall_of_re_pos hz'_re α u⟩
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    ((analyticOnNhd_iff_differentiableOn hW_open).mpr (hLHS_diff.mono hWV))
    ((analyticOnNhd_iff_differentiableOn hW_open).mpr (hRHS_diff.mono hWV))
    hW_pre (Or.inl hz_ref_H) hfreq (Or.inr (mem_ball_self hδ))

/-- Exact origin evaluation of `partialDerivVec ℂ α (lowerCrandall ν)` when `ν` avoids `-2ℕ₀`:
$$\partial^\alpha g_\nu(0) = \frac{2\,\chi(\alpha)\,P_{\alpha, \alpha / 2}(0)}{\nu + |\alpha|}.$$ -/
theorem partialDerivVec_lowerCrandall_zero {ν : ℂ} (hν : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0) {d : ℕ}
    (α : MultiIndex d) :
    partialDerivVec ℂ α (lowerCrandall ν) (0 : Fin d → ℂ) =
      2 * (α.evenParityIndicator : ℂ) * crandallPoly α (α / 2) 0 / (ν + (α.degree : ℂ)) := by
  rw [partialDerivVec_lowerCrandall hν α 0]
  by_cases hev : ∀ i : Fin d, Even (α i)
  · have hchi : α.evenParityIndicator = 1 := (α.evenParityIndicator_eq_one_iff).mpr hev
    have hα_eq : α = 2 • (α / 2) := (α.eq_two_smul_div_two_iff).mpr hev
    have hmem : α / 2 ∈ α.iicFinset :=
      (MultiIndex.mem_iicFinset_iff).mpr fun i ↦ Nat.div_le_self (α i) 2
    rw [hchi, Nat.cast_one, mul_one, Finset.sum_eq_single (α / 2)]
    · have hdeg2 : (2 : ℂ) * ((α / 2).degree : ℂ) = (α.degree : ℂ) := by
        exact_mod_cast MultiIndex.two_smul_degree_div_two hev
      rw [hdeg2, show ν + 2 * (α.degree : ℂ) - (α.degree : ℂ) = ν + (α.degree : ℂ) by ring,
        lowerCrandall_zero]
      ring
    · intro β _ hβ_ne
      have hnot : α ≠ 2 • β := fun h ↦ hβ_ne <| funext fun i ↦ by
        have hi : α i = 2 * β i := by simpa [smul_eq_mul] using congr_fun h i
        simp only [Pi.div_apply, Pi.ofNat_apply, hi]; omega
      rw [crandallPoly_zero, ite_eq_right hnot, zero_mul]
    · intro hnot; exact absurd hmem hnot
  · have hchi : α.evenParityIndicator = 0 := (α.evenParityIndicator_eq_zero_iff).mpr hev
    rw [hchi, Nat.cast_zero, mul_zero, zero_mul, zero_div]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    have hnot : α ≠ 2 • β :=
      fun h ↦ hev fun i ↦ ⟨β i, by simpa [smul_eq_mul, two_mul] using congr_fun h i⟩
    rw [crandallPoly_zero, ite_eq_right hnot, zero_mul]

/-- **Higher-order multi-index partial derivative of the complex incomplete Bessel function**:
when `k ≠ 0` or `-ν` avoids `-2ℕ₀`,
$$\partial_u^\alpha G_\nu(k, u) = \sum_{\beta \le \alpha} P_{\alpha,\beta}(u)\,
G_{\nu - 2|\alpha| + 2|\beta|}(k, u).$$ -/
theorem partialDerivVec_incompleteBessel {ν : ℂ} {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)}
    (hkν : k ≠ 0 ∨ ∀ j : ℕ, -ν + 2 * (j : ℂ) ≠ 0) (α : MultiIndex m) (u : Fin m → ℂ) :
    partialDerivVec ℂ α (incompleteBessel ν k) u =
      ∑ β ∈ α.iicFinset,
        crandallPoly α β u *
          incompleteBessel (ν - 2 * (α.degree : ℂ) + 2 * (β.degree : ℂ)) k u := by
  rcases eq_or_ne k 0 with rfl | hk
  · have hν' := hkν.resolve_left (not_not.mpr rfl)
    have hfun : incompleteBessel ν (0 : EuclideanSpace ℝ (Fin n)) (m := m) = lowerCrandall (-ν) :=
      funext (incompleteBessel_zero_left ν)
    rw [hfun, partialDerivVec_lowerCrandall hν' α u]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [incompleteBessel_zero_left]
    congr 2; ring
  · have hK : IntegrableOn
        (fun t : ℝ ↦ (t : ℂ) ^ (-ν - 1) *
          Complex.exp (-Real.pi * ((‖k‖ ^ 2 : ℝ) : ℂ) / (t : ℂ) ^ 2))
        (Ioo 0 1) :=
      integrableOn_upperCrandall_kernel ν (by
        rw [ofReal_re]; exact sq_pos_of_pos (norm_pos_iff.mpr hk))
    have hfun : incompleteBessel ν k (m := m) = fun z : Fin m → ℂ ↦
        2 * ∫ t in Ioo (0 : ℝ) 1,
          ((t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * ((‖k‖ ^ 2 : ℝ) : ℂ) / (t : ℂ) ^ 2)) *
            Complex.exp (-Real.pi * euclidSq z * (t : ℂ) ^ 2) :=
      funext (incompleteBessel_of_ne_zero ν hk)
    rw [hfun, partialDerivVec_two_mul_integral_exp_mul_sq hK α u]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hdeg : β.degree ≤ α.degree := by
      have hle := MultiIndex.mem_iicFinset_iff.mp hβ
      simpa [MultiIndex.degree_def] using Finset.sum_le_sum fun i _ ↦ hle i
    rw [incompleteBessel_of_ne_zero _ hk]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
    have hpow : (t : ℂ) ^ (-ν - 1) * (t : ℂ) ^ (2 * (α.degree - β.degree)) =
        (t : ℂ) ^ (-(ν - 2 * (α.degree : ℂ) + 2 * (β.degree : ℂ)) - 1) := by
      rw [← cpow_natCast, ← cpow_add _ _ htc]
      congr 1; rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hdeg]; ring
    calc (t : ℂ) ^ (-ν - 1) * Complex.exp (-Real.pi * ((‖k‖ ^ 2 : ℝ) : ℂ) / (t : ℂ) ^ 2) *
          (t : ℂ) ^ (2 * (α.degree - β.degree)) *
          Complex.exp (-Real.pi * euclidSq u * (t : ℂ) ^ 2)
        = ((t : ℂ) ^ (-ν - 1) * (t : ℂ) ^ (2 * (α.degree - β.degree))) *
            Complex.exp (-Real.pi * ((‖k‖ ^ 2 : ℝ) : ℂ) / (t : ℂ) ^ 2) *
            Complex.exp (-Real.pi * euclidSq u * (t : ℂ) ^ 2) := by ring
      _ = _ := by rw [hpow]

end Complex

namespace Real

/-- **Higher-order multi-index partial derivative of the real lower Crandall function**:
for $\nu \in \mathbb{R}$ avoiding $-2\mathbb{N}_0$, $\alpha \in \mathbb{N}_0^d$, and
$r \in \mathbb{R}^d$,
$$\partial^\alpha g_\nu(r) = \sum_{\beta \le \alpha} P_{\alpha,\beta}(r)\,
g_{\nu + 2|\alpha| - 2|\beta|}(r).$$ -/
theorem partialDerivVec_lowerCrandall {ν : ℝ} (hν : ∀ j : ℕ, ν + 2 * (j : ℝ) ≠ 0) {d : ℕ}
    (α : MultiIndex d) (r : Fin d → ℝ) :
    partialDerivVec ℝ α (fun y : Fin d → ℝ ↦ lowerCrandall ν (WithLp.toLp 2 y)) r =
      ∑ β ∈ α.iicFinset,
        crandallPoly α β r *
          lowerCrandall (ν + 2 * (α.degree : ℝ) - 2 * (β.degree : ℝ)) (WithLp.toLp 2 r) := by
  have hν_c : ∀ j : ℕ, (ν : ℂ) + 2 * (j : ℂ) ≠ 0 := fun j h0 ↦
    hν j (by exact_mod_cast h0)
  have hF : AnalyticAt ℂ (Complex.lowerCrandall (ν : ℂ)) (ofRealPi r) :=
    (Complex.differentiable_lowerCrandall hν_c).differentiableOn.analyticAt_of_finiteDimensional
      Filter.univ_mem
  have hFf : ∀ᶠ y : Fin d → ℝ in 𝓝 r,
      Complex.lowerCrandall (ν : ℂ) (ofRealPi y) =
        cplxEmbed ℝ (lowerCrandall ν (WithLp.toLp 2 y)) :=
    Eventually.of_forall fun y ↦ by simp [cplxEmbed_apply, ofReal_lowerCrandall]; rfl
  apply Complex.ofReal_inj.mp
  have hcplx : ∀ x : ℝ, (x : ℂ) = cplxEmbed ℝ x := fun x ↦ by simp [cplxEmbed_apply]
  rw [hcplx, ← partialDerivVec_eq_ofReal (𝕜 := ℝ) hF hFf α,
    Complex.partialDerivVec_lowerCrandall hν_c α (ofRealPi r), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Complex.ofReal_mul, ofReal_crandallPoly, ofReal_lowerCrandall]
  congr 2; push_cast; ring

/-- Exact origin evaluation of `partialDerivVec ℝ α (lowerCrandall ν)` when `ν` avoids `-2ℕ₀`. -/
theorem partialDerivVec_lowerCrandall_zero {ν : ℝ} (hν : ∀ j : ℕ, ν + 2 * (j : ℝ) ≠ 0) {d : ℕ}
    (α : MultiIndex d) :
    partialDerivVec ℝ α (fun y : Fin d → ℝ ↦ lowerCrandall ν (WithLp.toLp 2 y)) 0 =
      2 * (α.evenParityIndicator : ℝ) * crandallPoly α (α / 2) 0 / (ν + (α.degree : ℝ)) := by
  have hν_c : ∀ j : ℕ, (ν : ℂ) + 2 * (j : ℂ) ≠ 0 := fun j h0 ↦ hν j (by exact_mod_cast h0)
  have hF : AnalyticAt ℂ (Complex.lowerCrandall (ν : ℂ)) (ofRealPi (0 : Fin d → ℝ)) :=
    (Complex.differentiable_lowerCrandall hν_c).differentiableOn.analyticAt_of_finiteDimensional
      Filter.univ_mem
  have hFf : ∀ᶠ y : Fin d → ℝ in 𝓝 (0 : Fin d → ℝ),
      Complex.lowerCrandall (ν : ℂ) (ofRealPi y) =
        cplxEmbed ℝ (lowerCrandall ν (WithLp.toLp 2 y)) :=
    Eventually.of_forall fun y ↦ by simp [cplxEmbed_apply, ofReal_lowerCrandall]; rfl
  apply Complex.ofReal_inj.mp
  have hcplx : ∀ x : ℝ, (x : ℂ) = cplxEmbed ℝ x := fun x ↦ by simp [cplxEmbed_apply]
  rw [hcplx, ← partialDerivVec_eq_ofReal (𝕜 := ℝ) hF hFf α, ofRealPi_zero,
    Complex.partialDerivVec_lowerCrandall_zero hν_c α]
  push_cast
  rw [ofReal_crandallPoly α (α / 2) 0,
    show (fun i : Fin d ↦ ((0 : Fin d → ℝ) i : ℂ)) = 0 by ext i; simp]

/-- **Higher-order multi-index partial derivative of the real incomplete Bessel function**:
when `k ≠ 0` or `-ν` avoids `-2ℕ₀`,
$$\partial_r^\alpha G_\nu(k, r) = \sum_{\beta \le \alpha} P_{\alpha,\beta}(r)\,
G_{\nu - 2|\alpha| + 2|\beta|}(k, r).$$ -/
theorem partialDerivVec_incompleteBessel {ν : ℝ} {n m : ℕ} {k : EuclideanSpace ℝ (Fin n)}
    (hkν : k ≠ 0 ∨ ∀ j : ℕ, -ν + 2 * (j : ℝ) ≠ 0) (α : MultiIndex m) (r : Fin m → ℝ) :
    partialDerivVec ℝ α (fun y : Fin m → ℝ ↦ incompleteBessel ν k (WithLp.toLp 2 y)) r =
      ∑ β ∈ α.iicFinset,
        crandallPoly α β r *
          incompleteBessel (ν - 2 * (α.degree : ℝ) + 2 * (β.degree : ℝ)) k (WithLp.toLp 2 r) := by
  have hkν_c : k ≠ 0 ∨ ∀ j : ℕ, -(ν : ℂ) + 2 * (j : ℂ) ≠ 0 :=
    hkν.imp_right fun h j h0 ↦ h j (by exact_mod_cast h0)
  have hF : AnalyticAt ℂ (Complex.incompleteBessel (ν : ℂ) k) (ofRealPi r) :=
    (Complex.differentiable_incompleteBessel hkν_c).differentiableOn.analyticAt_of_finiteDimensional
      Filter.univ_mem
  have hFf : ∀ᶠ y : Fin m → ℝ in 𝓝 r,
      Complex.incompleteBessel (ν : ℂ) k (ofRealPi y) =
        cplxEmbed ℝ (incompleteBessel ν k (WithLp.toLp 2 y)) :=
    Eventually.of_forall fun y ↦ by simp [cplxEmbed_apply, ofReal_incompleteBessel]; rfl
  apply Complex.ofReal_inj.mp
  have hcplx : ∀ x : ℝ, (x : ℂ) = cplxEmbed ℝ x := fun x ↦ by simp [cplxEmbed_apply]
  rw [hcplx, ← partialDerivVec_eq_ofReal (𝕜 := ℝ) hF hFf α,
    Complex.partialDerivVec_incompleteBessel hkν_c α (ofRealPi r), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Complex.ofReal_mul, ofReal_crandallPoly, ofReal_incompleteBessel]
  congr 2; push_cast; ring

end Real

/-! ### Continuous origin limits of Crandall and incomplete Bessel partial derivatives -/

private lemma tendsto_finset_sum_aux {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {l : Filter α} {b : ι → β}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma rpow_mul_exp_neg_le_factorial {γ : ℝ} (hγ : 0 ≤ γ) {x : ℝ} (hx : 0 < x) :
    x ^ γ * Real.exp (-x) ≤ ((Nat.ceil γ).factorial : ℝ) := by
  let N : ℕ := Nat.ceil γ
  have hN1 : (1 : ℝ) ≤ (N.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  by_cases hx1 : x ≤ 1
  · calc x ^ γ * Real.exp (-x) ≤ 1 * 1 :=
          mul_le_mul (Real.rpow_le_one hx.le hx1 hγ) (Real.exp_le_one_iff.mpr (by linarith))
            (Real.exp_nonneg _) zero_le_one
      _ = 1 := mul_one 1
      _ ≤ (N.factorial : ℝ) := hN1
  · have hx1' : 1 < x := not_le.mp hx1
    have hpow : x ^ γ ≤ x ^ N := by
      rw [← Real.rpow_natCast x N]
      exact Real.rpow_le_rpow_of_exponent_le hx1'.le (Nat.le_ceil γ)
    have hexp := Real.pow_div_factorial_le_exp x hx.le N
    have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos N)
    have hmul : x ^ N * Real.exp (-x) ≤ (N.factorial : ℝ) := by
      calc x ^ N * Real.exp (-x)
          ≤ (Real.exp x * (N.factorial : ℝ)) * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right ((div_le_iff₀ hfac_pos).mp hexp) (Real.exp_nonneg (-x))
        _ = (Real.exp x * Real.exp (-x)) * (N.factorial : ℝ) := by ring
        _ = (N.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    exact (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)).trans hmul

namespace Complex

/-- **Continuous origin limit of complex upper Crandall partial derivatives** along any
non-tangential complex cone sector `{u | c * ‖u‖ ^ 2 ≤ (euclidSq u).re ∧ u ≠ 0}` (`c > 0`) when
`ν.re + |α| < 0`:
$$\lim_{u \to 0} \partial^\alpha G_\nu(u) =
-\frac{2\,\chi(\alpha)\,P_{\alpha, \alpha / 2}(0)}{\nu + |\alpha|}.$$ -/
theorem tendsto_partialDerivVec_upperCrandall_zero {ν : ℂ} {d : ℕ} {α : MultiIndex d}
    (hν : ν.re + (α.degree : ℝ) < 0) {c : ℝ} (hc : 0 < c) :
    Tendsto (partialDerivVec ℂ α (upperCrandall ν))
      (𝓝[{u : Fin d → ℂ | c * ‖u‖ ^ 2 ≤ (euclidSq u).re ∧ u ≠ 0}] 0)
      (𝓝 (-2 * (α.evenParityIndicator : ℂ) * crandallPoly α (α / 2) 0 /
        (ν + (α.degree : ℂ)))) := by
  let S : Set (Fin d → ℂ) := {u : Fin d → ℂ | c * ‖u‖ ^ 2 ≤ (euclidSq u).re ∧ u ≠ 0}
  have hS_cone : ∀ u ∈ S, inComplexCone u := fun u ⟨hcu, hu0⟩ ↦
    inComplexCone_iff_re_euclidSq_pos.mpr
      ((mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hu0))).trans_le hcu)
  refine Filter.Tendsto.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
    (partialDerivVec_upperCrandall ν α (hS_cone u hu)).symm) ?_
  let ε : ℝ := -(ν.re + (α.degree : ℝ))
  have hε : 0 < ε := neg_pos.mpr hν
  have hterm : ∀ β ∈ α.iicFinset,
      Tendsto (fun u : Fin d → ℂ ↦ crandallPoly α β u *
          upperCrandall (ν + 2 * (α.degree : ℂ) - 2 * (β.degree : ℂ)) u)
        (𝓝[S] 0)
        (𝓝 (if α = 2 • β then -2 * crandallPoly α (α / 2) 0 / (ν + (α.degree : ℂ)) else 0)) := by
    intro β _
    by_cases h2β : ∀ i : Fin d, 2 * β i ≤ α i
    · by_cases heq2 : α = 2 • β
      · rw [ite_eq_left heq2]
        have hβ_half : β = α / 2 := funext fun i ↦ by
          have hi : α i = 2 * β i := by simpa [smul_eq_mul] using congr_fun heq2 i
          simp only [Pi.div_apply, Pi.ofNat_apply, hi]; omega
        subst hβ_half
        have hdeg2 : (2 : ℂ) * ((α / 2).degree : ℂ) = (α.degree : ℂ) := by
          have hev_α : ∀ i : Fin d, Even (α i) := (α.eq_two_smul_div_two_iff).mp heq2
          exact_mod_cast MultiIndex.two_smul_degree_div_two hev_α
        have hμ_eq : ν + 2 * (α.degree : ℂ) - 2 * ((α / 2).degree : ℂ) =
            ν + (α.degree : ℂ) := by linear_combination -hdeg2
        have hpoly_const : ∀ u : Fin d → ℂ,
            crandallPoly α (α / 2) u = crandallPoly α (α / 2) 0 := by
          intro u
          have hsub0 : α - 2 • (α / 2) = 0 := by
            ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            have hi : α i = 2 * (α / 2) i := by simpa [smul_eq_mul] using congr_fun heq2 i
            omega
          rw [crandallPoly_def, crandallPoly_def, ite_eq_left h2β, ite_eq_left h2β, hsub0]
          simp [MultiIndex.monomial_def]
        simp_rw [hpoly_const, hμ_eq]
        suffices hG : Tendsto (upperCrandall (ν + (α.degree : ℂ))) (𝓝[S] 0)
            (𝓝 (-2 / (ν + (α.degree : ℂ)))) by
          convert (tendsto_const_nhds (x := crandallPoly α (α / 2) 0)).mul hG using 2
          ring
        have hre_neg : (ν + (α.degree : ℂ)).re < 0 := by simp [hν]
        have hG_on : EqOn (upperCrandall (ν + (α.degree : ℂ)))
            (fun u ↦ 2 * ∫ t in Ioo (0 : ℝ) 1,
              (t : ℂ) ^ (-(ν + (α.degree : ℂ)) - 1) *
                Complex.exp (-Real.pi * euclidSq u / (t : ℂ) ^ 2)) S :=
          fun u hu ↦ upperCrandall_of_ne_zero _ hu.2
        refine Filter.Tendsto.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
          (hG_on hu).symm) ?_
        rw [← two_mul_integral_Ioo_cpow_neg_sub_one hre_neg]
        refine Tendsto.const_mul 2 (tendsto_integral_filter_of_dominated_convergence
          (μ := volume.restrict (Ioo (0 : ℝ) 1))
          (bound := fun t : ℝ ↦ t ^ (-(ν + (α.degree : ℂ)).re - 1)) ?_ ?_ ?_ ?_)
        · filter_upwards [self_mem_nhdsWithin] with u hu
          exact (integrableOn_upperCrandall_kernel _
            (inComplexCone_iff_re_euclidSq_pos.mp (hS_cone u hu))).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with u hu
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [norm_cpow_mul_exp_div_sq _ _ ht.1]
          have hre_pos : 0 < (euclidSq u).re :=
            inComplexCone_iff_re_euclidSq_pos.mp (hS_cone u hu)
          have hexp_le : Real.exp (-Real.pi * (euclidSq u).re / t ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (by nlinarith [Real.pi_pos, hre_pos]) (sq_nonneg t))
          exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _) hexp_le
        · exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have htc : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr ht.1.ne')
          have hcont_exp : ContinuousAt
              (fun u : Fin d → ℂ ↦ (t : ℂ) ^ (-(ν + (α.degree : ℂ)) - 1) *
                Complex.exp (-Real.pi * euclidSq u / (t : ℂ) ^ 2)) 0 :=
            continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
              ((differentiable_euclidSq.continuous.continuousAt.const_mul (-Real.pi : ℂ)).div_const
                ((t : ℂ) ^ 2)))
          simpa using hcont_exp.tendsto.mono_left nhdsWithin_le_nhds
      · rw [ite_eq_right heq2]
        let m_deg : ℕ := α.degree - 2 * β.degree
        have hm_pos : 1 ≤ m_deg := by
          have h2le : 2 • β ≤ α := fun i ↦ by simpa [smul_eq_mul] using h2β i
          have hex : ∃ i : Fin d, 2 * β i < α i := by
            by_contra! hall
            exact heq2 (funext fun i ↦ le_antisymm (hall i) (h2β i))
          rcases hex with ⟨i₀, hi₀⟩
          have hsum_lt : 2 * β.degree < α.degree := by
            rw [MultiIndex.degree_def, MultiIndex.degree_def, mul_sum]
            exact Finset.sum_lt_sum (fun i _ ↦ h2β i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
          dsimp [m_deg]; omega
        obtain ⟨C_p, hCp_nn, hCp⟩ := Complex.norm_crandallPoly_le_pow α β
        let σ : ℝ := (ν + 2 * (α.degree : ℂ) - 2 * (β.degree : ℂ)).re
        have hσ_eq : σ = (m_deg : ℝ) - ε := by
          have h2le : 2 * β.degree ≤ α.degree := by
            have h2le' : 2 • β ≤ α := fun i ↦ by simpa [smul_eq_mul] using h2β i
            have := MultiIndex.degree_le_half_of_two_smul_le h2le'; omega
          have hre_σ : σ = ν.re + 2 * (α.degree : ℝ) - 2 * (β.degree : ℝ) := by simp [σ]
          have hm_cast : (m_deg : ℝ) = (α.degree : ℝ) - 2 * (β.degree : ℝ) := by
            dsimp [m_deg]; rw [Nat.cast_sub h2le, Nat.cast_mul, Nat.cast_ofNat]
          dsimp [ε]; linarith
        let γ : ℝ := max 0 (((m_deg : ℝ) - ε / 2) / 2)
        have hγ_nn : 0 ≤ γ := le_max_left _ _
        have h2γ_lt : 2 * γ < (m_deg : ℝ) := by
          have hm1 : (1 : ℝ) ≤ (m_deg : ℝ) := by exact_mod_cast hm_pos
          dsimp [γ]
          rcases le_total 0 (((m_deg : ℝ) - ε / 2) / 2) with hle | hle
          · rw [max_eq_right hle]; linarith
          · rw [max_eq_left hle]; linarith
        have hexp_int : 0 < 2 * γ - σ := by
          have hge : ((m_deg : ℝ) - ε / 2) / 2 ≤ γ := le_max_right _ _
          linarith [hσ_eq]
        let M_fac : ℝ := ((Nat.ceil γ).factorial : ℝ)
        let K_tot : ℝ := C_p * 2 * M_fac * (Real.pi * c) ^ (-γ) / (2 * γ - σ)
        refine squeeze_zero_norm' (a := fun u : Fin d → ℂ ↦ K_tot * ‖u‖ ^ ((m_deg : ℝ) - 2 * γ))
          ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with u hu
          have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu.2
          have hre_pos : 0 < (euclidSq u).re :=
            (mul_pos hc (sq_pos_of_pos hu_pos)).trans_le hu.1
          rw [norm_mul, upperCrandall_of_ne_zero _ hu.2, norm_mul, norm_ofNat]
          have hint_le : ‖∫ t in Ioo (0 : ℝ) 1,
                (t : ℂ) ^ (-(ν + 2 * (α.degree : ℂ) - 2 * (β.degree : ℂ)) - 1) *
                  Complex.exp (-Real.pi * euclidSq u / (t : ℂ) ^ 2)‖ ≤
              M_fac * (Real.pi * c * ‖u‖ ^ 2) ^ (-γ) / (2 * γ - σ) := by
            have hdom_int : IntegrableOn
                (fun t : ℝ ↦ M_fac * (Real.pi * c * ‖u‖ ^ 2) ^ (-γ) * t ^ ((2 * γ - σ) - 1))
                (Ioo 0 1) :=
              ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
                (by linarith)).const_mul _
            have hval : ∫ t in Ioo (0 : ℝ) 1,
                  M_fac * (Real.pi * c * ‖u‖ ^ 2) ^ (-γ) * t ^ ((2 * γ - σ) - 1) =
                M_fac * (Real.pi * c * ‖u‖ ^ 2) ^ (-γ) / (2 * γ - σ) := by
              rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
                ← intervalIntegral.integral_of_le zero_le_one,
                integral_rpow (Or.inl (by linarith)),
                show 2 * γ - σ - 1 + 1 = 2 * γ - σ by ring,
                Real.zero_rpow hexp_int.ne', sub_zero, Real.one_rpow, mul_one_div]
            rw [← hval]
            refine (norm_integral_le_integral_norm _).trans
              (setIntegral_mono_on (integrableOn_upperCrandall_kernel _ hre_pos).norm hdom_int
                measurableSet_Ioo fun t ht ↦ ?_)
            rw [norm_cpow_mul_exp_div_sq _ _ ht.1]
            change t ^ (-σ - 1) * Real.exp (-Real.pi * (euclidSq u).re / t ^ 2) ≤ _
            set x : ℝ := Real.pi * (euclidSq u).re / t ^ 2
            have hx_pos : 0 < x := div_pos (mul_pos Real.pi_pos hre_pos) (sq_pos_of_pos ht.1)
            have hx_ge : Real.pi * c * ‖u‖ ^ 2 / t ^ 2 ≤ x :=
              div_le_div_of_nonneg_right (by nlinarith [hu.1, Real.pi_pos]) (sq_nonneg t)
            have hexp_b : Real.exp (-x) ≤ M_fac * x ^ (-γ) := by
              have h1 := rpow_mul_exp_neg_le_factorial hγ_nn hx_pos
              have hxγ_pos : 0 < x ^ γ := Real.rpow_pos_of_pos hx_pos γ
              rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv, le_div_iff₀ hxγ_pos, mul_comm]
              exact h1
            have hx_rpow : x ^ (-γ) ≤ (Real.pi * c * ‖u‖ ^ 2 / t ^ 2) ^ (-γ) := by
              rw [Real.rpow_neg hx_pos.le,
                Real.rpow_neg (div_nonneg (by positivity) (sq_nonneg t))]
              exact inv_anti₀ (Real.rpow_pos_of_pos (div_pos (by positivity)
                (sq_pos_of_pos ht.1)) γ) (Real.rpow_le_rpow (by positivity) hx_ge hγ_nn)
            have hsplit : (Real.pi * c * ‖u‖ ^ 2 / t ^ 2) ^ (-γ) =
                (Real.pi * c * ‖u‖ ^ 2) ^ (-γ) * t ^ (2 * γ) := by
              rw [Real.div_rpow (by positivity) (sq_nonneg t), div_eq_mul_inv,
                ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1.le, ← Real.rpow_neg ht.1.le]
              congr 2; push_cast; ring
            calc t ^ (-σ - 1) * Real.exp (-Real.pi * (euclidSq u).re / t ^ 2)
                = t ^ (-σ - 1) * Real.exp (-x) := by congr 2; dsimp [x]; ring
              _ ≤ t ^ (-σ - 1) * (M_fac * x ^ (-γ)) :=
                  mul_le_mul_of_nonneg_left hexp_b (Real.rpow_nonneg ht.1.le _)
              _ ≤ t ^ (-σ - 1) * (M_fac * ((Real.pi * c * ‖u‖ ^ 2) ^ (-γ) * t ^ (2 * γ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hx_rpow.trans_eq hsplit)
                    (Nat.cast_nonneg _)) (Real.rpow_nonneg ht.1.le _)
              _ = M_fac * (Real.pi * c * ‖u‖ ^ 2) ^ (-γ) * (t ^ (-σ - 1) * t ^ (2 * γ)) := by ring
              _ = M_fac * (Real.pi * c * ‖u‖ ^ 2) ^ (-γ) * t ^ ((2 * γ - σ) - 1) := by
                  rw [← Real.rpow_add ht.1]; congr 2; ring
          have hu_pow : ‖u‖ ^ m_deg * (Real.pi * c * ‖u‖ ^ 2) ^ (-γ) =
              (Real.pi * c) ^ (-γ) * ‖u‖ ^ ((m_deg : ℝ) - 2 * γ) := by
            rw [Real.mul_rpow (mul_nonneg Real.pi_pos.le hc.le) (sq_nonneg ‖u‖),
              ← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul hu_pos.le,
              ← Real.rpow_natCast ‖u‖ m_deg]
            calc ‖u‖ ^ (m_deg : ℝ) * ((Real.pi * c) ^ (-γ) * ‖u‖ ^ ((2 : ℕ) * -γ))
                = (Real.pi * c) ^ (-γ) * (‖u‖ ^ (m_deg : ℝ) * ‖u‖ ^ ((2 : ℕ) * -γ)) := by ring
              _ = (Real.pi * c) ^ (-γ) * ‖u‖ ^ ((m_deg : ℝ) - 2 * γ) := by
                  rw [← Real.rpow_add hu_pos]; congr 2; push_cast; ring
          calc ‖crandallPoly α β u‖ * (2 * ‖∫ t in Ioo (0 : ℝ) 1,
                (t : ℂ) ^ (-(ν + 2 * (α.degree : ℂ) - 2 * (β.degree : ℂ)) - 1) *
                  Complex.exp (-Real.pi * euclidSq u / (t : ℂ) ^ 2)‖)
              ≤ (C_p * ‖u‖ ^ m_deg) * (2 * (M_fac * (Real.pi * c * ‖u‖ ^ 2) ^ (-γ) /
                  (2 * γ - σ))) :=
                mul_le_mul (hCp u) (mul_le_mul_of_nonneg_left hint_le zero_le_two)
                  (by positivity) (by positivity)
            _ = C_p * 2 * M_fac * (‖u‖ ^ m_deg * (Real.pi * c * ‖u‖ ^ 2) ^ (-γ)) /
                  (2 * γ - σ) := by ring
            _ = K_tot * ‖u‖ ^ ((m_deg : ℝ) - 2 * γ) := by
                rw [hu_pow]; dsimp [K_tot]; ring
        · have hlim : Tendsto (fun u : Fin d → ℂ ↦ K_tot * ‖u‖ ^ ((m_deg : ℝ) - 2 * γ))
              (𝓝 0) (𝓝 0) := by
            have hpos_exp : 0 < (m_deg : ℝ) - 2 * γ := sub_pos.mpr h2γ_lt
            have hc_rpow : ContinuousAt (fun u : Fin d → ℂ ↦ ‖u‖ ^ ((m_deg : ℝ) - 2 * γ)) 0 :=
              continuous_norm.continuousAt.rpow_const (Or.inr hpos_exp.le)
            simpa [Real.zero_rpow hpos_exp.ne'] using tendsto_const_nhds.mul hc_rpow.tendsto
          exact hlim.mono_left nhdsWithin_le_nhds
    · have hnot_eq : α ≠ 2 • β := fun h ↦ h2β fun i ↦ by
        have hi : α i = 2 * β i := by simpa [smul_eq_mul] using congr_fun h i
        omega
      have hzero : ∀ u : Fin d → ℂ, crandallPoly α β u = 0 :=
        fun u ↦ by rw [crandallPoly_def, ite_eq_right h2β]
      simp_rw [ite_eq_right hnot_eq, hzero, zero_mul]
      exact tendsto_const_nhds
  have hsum := tendsto_finset_sum_aux α.iicFinset hterm
  have hval : (∑ β ∈ α.iicFinset,
        if α = 2 • β then -2 * crandallPoly α (α / 2) 0 / (ν + (α.degree : ℂ)) else 0) =
      -2 * (α.evenParityIndicator : ℂ) * crandallPoly α (α / 2) 0 / (ν + (α.degree : ℂ)) := by
    by_cases hev_α : ∀ i : Fin d, Even (α i)
    · rw [(α.evenParityIndicator_eq_one_iff).mpr hev_α, Nat.cast_one, mul_one,
        Finset.sum_eq_single (α / 2)]
      · rw [ite_eq_left ((α.eq_two_smul_div_two_iff).mpr hev_α)]
      · intro β _ hne
        refine ite_eq_right fun h ↦ hne <| funext fun i ↦ ?_
        have hi : α i = 2 * β i := by simpa [smul_eq_mul] using congr_fun h i
        simp only [Pi.div_apply, Pi.ofNat_apply, hi]; omega
      · intro hnot
        exact absurd ((MultiIndex.mem_iicFinset_iff).mpr fun i ↦ Nat.div_le_self (α i) 2) hnot
    · rw [(α.evenParityIndicator_eq_zero_iff).mpr hev_α, Nat.cast_zero, mul_zero, zero_mul,
        zero_div]
      exact Finset.sum_eq_zero fun β _ ↦
        ite_eq_right fun h ↦
          hev_α fun i ↦ ⟨β i, by simpa [smul_eq_mul, two_mul] using congr_fun h i⟩
  rwa [hval] at hsum

/-- Continuous origin limit of `partialDerivVec ℂ α (lowerCrandall ν)` when `ν` avoids `-2ℕ₀`. -/
theorem tendsto_partialDerivVec_lowerCrandall_zero {ν : ℂ} (hν : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0)
    {d : ℕ} (α : MultiIndex d) :
    Tendsto (partialDerivVec ℂ α (lowerCrandall ν)) (𝓝 (0 : Fin d → ℂ))
      (𝓝 (2 * (α.evenParityIndicator : ℂ) * crandallPoly α (α / 2) 0 /
        (ν + (α.degree : ℂ)))) := by
  rw [← partialDerivVec_lowerCrandall_zero hν α]
  have heq : partialDerivVec ℂ α (lowerCrandall ν (d := d)) = fun u ↦
      ∑ β ∈ α.iicFinset, crandallPoly α β u *
        lowerCrandall (ν + 2 * (α.degree : ℂ) - 2 * (β.degree : ℂ)) u :=
    funext (partialDerivVec_lowerCrandall hν α)
  rw [heq]
  refine tendsto_finset_sum_aux α.iicFinset fun β hβ ↦
    ((Complex.continuous_crandallPoly α β).tendsto 0).mul ?_
  have hdeg : β.degree ≤ α.degree := by
    have hle := MultiIndex.mem_iicFinset_iff.mp hβ
    simpa [MultiIndex.degree_def] using Finset.sum_le_sum fun i _ ↦ hle i
  refine (differentiable_lowerCrandall fun j ↦ ?_).continuous.tendsto 0
  simpa [show ν + 2 * (α.degree : ℂ) - 2 * (β.degree : ℂ) + 2 * (j : ℂ) =
    ν + 2 * ((α.degree - β.degree + j : ℕ) : ℂ) by rw [Nat.cast_add, Nat.cast_sub hdeg]; ring]
    using hν (α.degree - β.degree + j)

/-- Continuous origin limit `u → 0` of `partialDerivVec ℂ α (incompleteBessel ν k)` for fixed
`k ≠ 0`. -/
theorem tendsto_partialDerivVec_incompleteBessel_zero_of_ne_zero (ν : ℂ) {n m : ℕ}
    (α : MultiIndex m) {k : EuclideanSpace ℝ (Fin n)} (hk : k ≠ 0) :
    Tendsto (partialDerivVec ℂ α (incompleteBessel ν k)) (𝓝 (0 : Fin m → ℂ))
      (𝓝 ((α.evenParityIndicator : ℂ) * crandallPoly α (α / 2) 0 *
        upperCrandall (ν - (α.degree : ℂ)) (fun j ↦ (k.ofLp j : ℂ)))) := by
  have hk_c : (fun j : Fin n ↦ (k.ofLp j : ℂ)) ≠ 0 := by
    intro h0; exact hk (by ext j; exact ofReal_eq_zero.mp (congr_fun h0 j))
  have h0_eq : ∀ μ : ℂ, incompleteBessel μ k (0 : Fin m → ℂ) =
      upperCrandall μ (fun j ↦ (k.ofLp j : ℂ)) := fun μ ↦ by
    rw [incompleteBessel_of_ne_zero μ hk, upperCrandall_of_ne_zero μ hk_c, euclidSq_ofReal]
    simp
  have hval : partialDerivVec ℂ α (incompleteBessel ν k) (0 : Fin m → ℂ) =
      (α.evenParityIndicator : ℂ) * crandallPoly α (α / 2) 0 *
        upperCrandall (ν - (α.degree : ℂ)) (fun j ↦ (k.ofLp j : ℂ)) := by
    rw [partialDerivVec_incompleteBessel (Or.inl hk) α 0]
    by_cases hev : ∀ i : Fin m, Even (α i)
    · rw [(α.evenParityIndicator_eq_one_iff).mpr hev, Nat.cast_one, one_mul,
        Finset.sum_eq_single (α / 2)]
      · have hdeg2 : (2 : ℂ) * ((α / 2).degree : ℂ) = (α.degree : ℂ) := by
          exact_mod_cast MultiIndex.two_smul_degree_div_two hev
        rw [h0_eq]
        congr 2; linear_combination hdeg2
      · intro β _ hne
        have hnot : α ≠ 2 • β := fun h ↦ hne <| funext fun i ↦ by
          have hi : α i = 2 * β i := by simpa [smul_eq_mul] using congr_fun h i
          simp only [Pi.div_apply, Pi.ofNat_apply, hi]; omega
        rw [crandallPoly_zero, ite_eq_right hnot, zero_mul]
      · intro hnot
        exact absurd ((MultiIndex.mem_iicFinset_iff).mpr fun i ↦ Nat.div_le_self (α i) 2) hnot
    · rw [(α.evenParityIndicator_eq_zero_iff).mpr hev, Nat.cast_zero, zero_mul, zero_mul]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      have hnot : α ≠ 2 • β :=
      fun h ↦ hev fun i ↦ ⟨β i, by simpa [smul_eq_mul, two_mul] using congr_fun h i⟩
      rw [crandallPoly_zero, ite_eq_right hnot, zero_mul]
  rw [← hval]
  have heq : partialDerivVec ℂ α (incompleteBessel ν k (m := m)) = fun u ↦
      ∑ β ∈ α.iicFinset, crandallPoly α β u *
        incompleteBessel (ν - 2 * (α.degree : ℂ) + 2 * (β.degree : ℂ)) k u :=
    funext (partialDerivVec_incompleteBessel (Or.inl hk) α)
  rw [heq]
  exact tendsto_finset_sum_aux α.iicFinset fun β _ ↦
    ((Complex.continuous_crandallPoly α β).tendsto 0).mul
      ((differentiable_incompleteBessel (Or.inl hk)).continuous.tendsto 0)

/-- **Joint continuous origin limit `(k, u) → (0, 0)` of complex incomplete Bessel partial
derivatives** along `{p | p.1 ≠ 0}` when `ν.re - |α| < 0`:
$$\lim_{(k, u) \to (0, 0),\, k \neq 0} \partial_u^\alpha G_\nu(k, u) =
-\frac{2\,\chi(\alpha)\,P_{\alpha, \alpha / 2}(0)}{\nu - |\alpha|}.$$ -/
theorem tendsto_partialDerivVec_incompleteBessel_zero {ν : ℂ} {n m : ℕ} {α : MultiIndex m}
    (hν : ν.re - (α.degree : ℝ) < 0) :
    Tendsto
      (fun p : EuclideanSpace ℝ (Fin n) × (Fin m → ℂ) ↦
        partialDerivVec ℂ α (incompleteBessel ν p.1) p.2)
      (𝓝[{p : EuclideanSpace ℝ (Fin n) × (Fin m → ℂ) | p.1 ≠ 0}] (0, 0))
      (𝓝 (-2 * (α.evenParityIndicator : ℂ) * crandallPoly α (α / 2) 0 /
        (ν - (α.degree : ℂ)))) := by
  let S : Set (EuclideanSpace ℝ (Fin n) × (Fin m → ℂ)) := {p | p.1 ≠ 0}
  refine Filter.Tendsto.congr' (eventually_nhdsWithin_of_forall
    fun (p : EuclideanSpace ℝ (Fin n) × (Fin m → ℂ)) (hp : p.1 ≠ 0) ↦
      (partialDerivVec_incompleteBessel (Or.inl hp) α p.2).symm) ?_
  obtain ⟨R₀, hR₀⟩ := (isCompact_closedBall (0 : Fin m → ℂ) 1).exists_bound_of_continuousOn
    differentiable_euclidSq.continuous.continuousOn
  let R : ℝ := max R₀ 0
  have hterm : ∀ β ∈ α.iicFinset,
      Tendsto (fun p : EuclideanSpace ℝ (Fin n) × (Fin m → ℂ) ↦ crandallPoly α β p.2 *
          incompleteBessel (ν - 2 * (α.degree : ℂ) + 2 * (β.degree : ℂ)) p.1 p.2)
        (𝓝[S] (0, 0))
        (𝓝 (if α = 2 • β then -2 * crandallPoly α (α / 2) 0 / (ν - (α.degree : ℂ)) else 0)) := by
    intro β _
    by_cases h2β : ∀ i : Fin m, 2 * β i ≤ α i
    · have h2le : 2 • β ≤ α := fun i ↦ by simpa [smul_eq_mul] using h2β i
      have hβ_deg : 2 * β.degree ≤ α.degree := by
        have := MultiIndex.degree_le_half_of_two_smul_le h2le; omega
      let μ : ℂ := ν - 2 * (α.degree : ℂ) + 2 * (β.degree : ℂ)
      have hμ_re : μ.re < 0 := by
        have hcast : (2 * (β.degree : ℝ)) ≤ (α.degree : ℝ) := by exact_mod_cast hβ_deg
        have hre_μ : μ.re = ν.re - 2 * (α.degree : ℝ) + 2 * (β.degree : ℝ) := by simp [μ]
        linarith
      have hG_lim : Tendsto (fun p : EuclideanSpace ℝ (Fin n) × (Fin m → ℂ) ↦
            incompleteBessel μ p.1 p.2) (𝓝[S] (0, 0)) (𝓝 (-2 / μ)) := by
        have hG_on : EqOn (fun p : EuclideanSpace ℝ (Fin n) × (Fin m → ℂ) ↦
              incompleteBessel μ p.1 p.2)
            (fun p ↦ 2 * ∫ t in Ioo (0 : ℝ) 1,
              (t : ℂ) ^ (-μ - 1) * Complex.exp (-Real.pi * ((‖p.1‖ ^ 2 : ℝ) : ℂ) / (t : ℂ) ^ 2) *
                Complex.exp (-Real.pi * euclidSq p.2 * (t : ℂ) ^ 2)) S :=
          fun p hp ↦ incompleteBessel_of_ne_zero μ hp p.2
        refine Filter.Tendsto.congr' (eventually_nhdsWithin_of_forall fun p hp ↦
          (hG_on hp).symm) ?_
        rw [← two_mul_integral_Ioo_cpow_neg_sub_one hμ_re]
        have hu_ball : {p : EuclideanSpace ℝ (Fin n) × (Fin m → ℂ) | p.2 ∈ closedBall 0 1} ∈
            𝓝[S] (0, 0) :=
          nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds
            (closedBall_mem_nhds 0 zero_lt_one))
        refine Tendsto.const_mul 2 (tendsto_integral_filter_of_dominated_convergence
          (μ := volume.restrict (Ioo (0 : ℝ) 1))
          (bound := fun t : ℝ ↦ Real.exp (Real.pi * R) * t ^ (-μ.re - 1)) ?_ ?_ ?_ ?_)
        · filter_upwards [self_mem_nhdsWithin] with p hp
          exact (integrableOn_incompleteBessel_kernel μ
            (sq_pos_of_pos (norm_pos_iff.mpr hp)) (euclidSq p.2)).aestronglyMeasurable
        · filter_upwards [hu_ball] with p hp
          have hpR : ‖euclidSq p.2‖ ≤ R := (hR₀ p.2 hp).trans (le_max_left _ _)
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [norm_mul, norm_cpow_mul_exp_div_sq μ ((‖p.1‖ ^ 2 : ℝ) : ℂ) ht.1, ofReal_re,
            norm_exp]
          have hexp1 : Real.exp (-Real.pi * ‖p.1‖ ^ 2 / t ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (by nlinarith [Real.pi_pos, sq_nonneg ‖p.1‖]) (sq_nonneg t))
          calc t ^ (-μ.re - 1) * Real.exp (-Real.pi * ‖p.1‖ ^ 2 / t ^ 2) *
                Real.exp (-Real.pi * euclidSq p.2 * (t : ℂ) ^ 2).re
              ≤ t ^ (-μ.re - 1) * 1 * Real.exp (Real.pi * R) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (Real.rpow_nonneg ht.1.le _))
                  (exp_re_neg_pi_mul_sq_le hpR ht) (Real.exp_nonneg _)
                  (mul_nonneg (Real.rpow_nonneg ht.1.le _) zero_le_one)
            _ = Real.exp (Real.pi * R) * t ^ (-μ.re - 1) := by ring
        · exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
            (by linarith)).const_mul _
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hcont_p : ContinuousAt
              (fun p : EuclideanSpace ℝ (Fin n) × (Fin m → ℂ) ↦
                (t : ℂ) ^ (-μ - 1) * Complex.exp (-Real.pi * ((‖p.1‖ ^ 2 : ℝ) : ℂ) / (t : ℂ) ^ 2) *
                  Complex.exp (-Real.pi * euclidSq p.2 * (t : ℂ) ^ 2)) (0, 0) :=
            (continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp
              (((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).comp
                continuous_fst).continuousAt.const_mul (-Real.pi : ℂ) |>.div_const
                ((t : ℂ) ^ 2)))).mul
              (Complex.continuous_exp.continuousAt.comp
                (((differentiable_euclidSq.continuous.comp
                  continuous_snd).continuousAt.const_mul (-Real.pi : ℂ)).mul_const ((t : ℂ) ^ 2)))
          simpa using hcont_p.tendsto.mono_left nhdsWithin_le_nhds
      have hpoly_lim : Tendsto (fun p : EuclideanSpace ℝ (Fin n) × (Fin m → ℂ) ↦
            crandallPoly α β p.2) (𝓝[S] (0, 0)) (𝓝 (crandallPoly α β 0)) :=
        ((Complex.continuous_crandallPoly α β).comp continuous_snd).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      have hprod := hpoly_lim.mul hG_lim
      by_cases heq2 : α = 2 • β
      · rw [ite_eq_left heq2]
        have hβ_half : β = α / 2 := funext fun i ↦ by
          have hi : α i = 2 * β i := by simpa [smul_eq_mul] using congr_fun heq2 i
          simp only [Pi.div_apply, Pi.ofNat_apply, hi]; omega
        subst hβ_half
        have hdeg2 : (2 : ℂ) * ((α / 2).degree : ℂ) = (α.degree : ℂ) := by
          exact_mod_cast MultiIndex.two_smul_degree_div_two
            ((α.eq_two_smul_div_two_iff).mp heq2)
        have hμ_eq : μ = ν - (α.degree : ℂ) := by dsimp [μ]; linear_combination hdeg2
        dsimp only [μ] at hprod
        rw [show ν - 2 * (α.degree : ℂ) + 2 * ((α / 2).degree : ℂ) = ν - (α.degree : ℂ) from hμ_eq]
          at hprod ⊢
        convert hprod using 2
        ring
      · rw [ite_eq_right heq2]
        rw [crandallPoly_zero, ite_eq_right heq2, zero_mul] at hprod
        exact hprod
    · have hnot_eq : α ≠ 2 • β := fun h ↦ h2β fun i ↦ by
        have hi : α i = 2 * β i := by simpa [smul_eq_mul] using congr_fun h i
        omega
      have hzero : ∀ u : Fin m → ℂ, crandallPoly α β u = 0 :=
        fun u ↦ by rw [crandallPoly_def, ite_eq_right h2β]
      simp_rw [ite_eq_right hnot_eq, hzero, zero_mul]
      exact tendsto_const_nhds
  have hsum := tendsto_finset_sum_aux α.iicFinset hterm
  have hval : (∑ β ∈ α.iicFinset,
        if α = 2 • β then -2 * crandallPoly α (α / 2) 0 / (ν - (α.degree : ℂ)) else 0) =
      -2 * (α.evenParityIndicator : ℂ) * crandallPoly α (α / 2) 0 / (ν - (α.degree : ℂ)) := by
    by_cases hev_α : ∀ i : Fin m, Even (α i)
    · rw [(α.evenParityIndicator_eq_one_iff).mpr hev_α, Nat.cast_one, mul_one,
        Finset.sum_eq_single (α / 2)]
      · rw [ite_eq_left ((α.eq_two_smul_div_two_iff).mpr hev_α)]
      · intro β _ hne
        refine ite_eq_right fun h ↦ hne <| funext fun i ↦ ?_
        have hi : α i = 2 * β i := by simpa [smul_eq_mul] using congr_fun h i
        simp only [Pi.div_apply, Pi.ofNat_apply, hi]; omega
      · intro hnot
        exact absurd ((MultiIndex.mem_iicFinset_iff).mpr fun i ↦ Nat.div_le_self (α i) 2) hnot
    · rw [(α.evenParityIndicator_eq_zero_iff).mpr hev_α, Nat.cast_zero, mul_zero, zero_mul,
        zero_div]
      exact Finset.sum_eq_zero fun β _ ↦
        ite_eq_right fun h ↦
          hev_α fun i ↦ ⟨β i, by simpa [smul_eq_mul, two_mul] using congr_fun h i⟩
  rwa [hval] at hsum

end Complex

namespace Real

/-- **Continuous origin limit of real upper Crandall partial derivatives** on `ℝ^d \ {0}` when
`ν + |α| < 0`:
$$\lim_{r \to 0,\, r \neq 0} \partial^\alpha G_\nu(r) =
-\frac{2\,\chi(\alpha)\,P_{\alpha, \alpha / 2}(0)}{\nu + |\alpha|}.$$ -/
theorem tendsto_partialDerivVec_upperCrandall_zero {ν : ℝ} {d : ℕ} {α : MultiIndex d}
    (hν : ν + (α.degree : ℝ) < 0) :
    Tendsto (partialDerivVec ℝ α (fun y : Fin d → ℝ ↦ upperCrandall ν (WithLp.toLp 2 y)))
      (𝓝[≠] (0 : Fin d → ℝ))
      (𝓝 (-2 * (α.evenParityIndicator : ℝ) * crandallPoly α (α / 2) 0 /
        (ν + (α.degree : ℝ)))) := by
  let S : Set (Fin d → ℂ) := {u : Fin d → ℂ | 1 * ‖u‖ ^ 2 ≤ (Complex.euclidSq u).re ∧ u ≠ 0}
  have hmaps : MapsTo (ofRealPi (d := d)) {(0 : Fin d → ℝ)}ᶜ S := by
    intro r hr
    refine ⟨?_, fun h0 ↦ hr (ofRealPi_injective d (h0.trans ofRealPi_zero.symm))⟩
    rw [one_mul, norm_ofRealPi]
    have hre : (Complex.euclidSq (ofRealPi r)).re = ∑ i : Fin d, r i ^ 2 := by
      rw [Complex.re_euclidSq]
      simp
    rw [hre]
    have hle : ‖r‖ ≤ Real.sqrt (∑ i : Fin d, r i ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (r j))
          (Finset.mem_univ i))
    calc ‖r‖ ^ 2 = ‖r‖ * ‖r‖ := sq ‖r‖
      _ ≤ Real.sqrt (∑ i : Fin d, r i ^ 2) * Real.sqrt (∑ i : Fin d, r i ^ 2) :=
          mul_self_le_mul_self (norm_nonneg r) hle
      _ = ∑ i : Fin d, r i ^ 2 :=
          Real.mul_self_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (r i))
  have htend_0 : Tendsto (ofRealPi (d := d)) (𝓝 (0 : Fin d → ℝ)) (𝓝 0) := by
    simpa [ofRealPi_zero] using (continuous_ofRealPi d).tendsto (0 : Fin d → ℝ)
  have htend_emb : Tendsto (ofRealPi (d := d)) (𝓝[≠] (0 : Fin d → ℝ)) (𝓝[S] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨htend_0.mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall hmaps⟩
  have hlim_c := (Complex.tendsto_partialDerivVec_upperCrandall_zero
    (ν := (ν : ℂ)) (by simpa using hν) zero_lt_one).comp htend_emb
  have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hlim_c
  have hrhs_re : (-2 * (α.evenParityIndicator : ℂ) * Complex.crandallPoly α (α / 2) 0 /
        ((ν : ℂ) + (α.degree : ℂ))).re =
      -2 * (α.evenParityIndicator : ℝ) * crandallPoly α (α / 2) 0 / (ν + (α.degree : ℝ)) := by
    have hcast : (((-2 * (α.evenParityIndicator : ℝ) * crandallPoly α (α / 2) 0 /
          (ν + (α.degree : ℝ))) : ℝ) : ℂ) =
        -2 * (α.evenParityIndicator : ℂ) * Complex.crandallPoly α (α / 2) 0 /
          ((ν : ℂ) + (α.degree : ℂ)) := by
      push_cast; rw [ofReal_crandallPoly α (α / 2) 0,
        show (fun i : Fin d ↦ ((0 : Fin d → ℝ) i : ℂ)) = 0 by ext i; simp]
    rw [← hcast, Complex.ofReal_re]
  rw [hrhs_re] at hre_lim
  refine hre_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  dsimp only [Function.comp_apply]
  have hlp : (WithLp.toLp 2 r : EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    fun h0 ↦ hr (congrArg WithLp.ofLp h0)
  have hcone : Complex.inComplexCone (ofRealPi r) := Complex.inComplexCone_ofReal hlp
  have hF : AnalyticAt ℂ (Complex.upperCrandall (ν : ℂ)) (ofRealPi r) :=
    ((TauCeti.analyticOnNhd_iff_differentiableOn_of_finiteDimensional
        Complex.isOpen_inComplexCone).mpr
      (Complex.differentiableOn_upperCrandall (ν : ℂ))) (ofRealPi r) hcone
  have hFf : ∀ᶠ y : Fin d → ℝ in 𝓝 r,
      Complex.upperCrandall (ν : ℂ) (ofRealPi y) =
        cplxEmbed ℝ (upperCrandall ν (WithLp.toLp 2 y)) :=
    Eventually.of_forall fun y ↦ by simp [cplxEmbed_apply, ofReal_upperCrandall]; rfl
  rw [partialDerivVec_eq_ofReal (𝕜 := ℝ) hF hFf α, cplxEmbed_re, RCLike.re_to_real]

/-- Continuous origin limit of `partialDerivVec ℝ α (lowerCrandall ν)` when `ν` avoids `-2ℕ₀`. -/
theorem tendsto_partialDerivVec_lowerCrandall_zero {ν : ℝ} (hν : ∀ j : ℕ, ν + 2 * (j : ℝ) ≠ 0)
    {d : ℕ} (α : MultiIndex d) :
    Tendsto (partialDerivVec ℝ α (fun y : Fin d → ℝ ↦ lowerCrandall ν (WithLp.toLp 2 y)))
      (𝓝 (0 : Fin d → ℝ))
      (𝓝 (2 * (α.evenParityIndicator : ℝ) * crandallPoly α (α / 2) 0 /
        (ν + (α.degree : ℝ)))) := by
  have hν_c : ∀ j : ℕ, (ν : ℂ) + 2 * (j : ℂ) ≠ 0 := fun j h0 ↦ hν j (by exact_mod_cast h0)
  have htend_0 : Tendsto (ofRealPi (d := d)) (𝓝 (0 : Fin d → ℝ)) (𝓝 0) := by
    simpa [ofRealPi_zero] using (continuous_ofRealPi d).tendsto (0 : Fin d → ℝ)
  have hlim_c := (Complex.tendsto_partialDerivVec_lowerCrandall_zero hν_c α).comp htend_0
  have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hlim_c
  have hrhs_re : (2 * (α.evenParityIndicator : ℂ) * Complex.crandallPoly α (α / 2) 0 /
        ((ν : ℂ) + (α.degree : ℂ))).re =
      2 * (α.evenParityIndicator : ℝ) * crandallPoly α (α / 2) 0 / (ν + (α.degree : ℝ)) := by
    have hcast : (((2 * (α.evenParityIndicator : ℝ) * crandallPoly α (α / 2) 0 /
          (ν + (α.degree : ℝ))) : ℝ) : ℂ) =
        2 * (α.evenParityIndicator : ℂ) * Complex.crandallPoly α (α / 2) 0 /
          ((ν : ℂ) + (α.degree : ℂ)) := by
      push_cast; rw [ofReal_crandallPoly α (α / 2) 0,
        show (fun i : Fin d ↦ ((0 : Fin d → ℝ) i : ℂ)) = 0 by ext i; simp]
    rw [← hcast, Complex.ofReal_re]
  rw [hrhs_re] at hre_lim
  refine hre_lim.congr fun r ↦ ?_
  dsimp only [Function.comp_apply]
  have hF : AnalyticAt ℂ (Complex.lowerCrandall (ν : ℂ)) (ofRealPi r) :=
    (Complex.differentiable_lowerCrandall hν_c).differentiableOn.analyticAt_of_finiteDimensional
      Filter.univ_mem
  have hFf : ∀ᶠ y : Fin d → ℝ in 𝓝 r,
      Complex.lowerCrandall (ν : ℂ) (ofRealPi y) =
        cplxEmbed ℝ (lowerCrandall ν (WithLp.toLp 2 y)) :=
    Eventually.of_forall fun y ↦ by simp [cplxEmbed_apply, ofReal_lowerCrandall]; rfl
  rw [partialDerivVec_eq_ofReal (𝕜 := ℝ) hF hFf α, cplxEmbed_re, RCLike.re_to_real]

/-- Continuous origin limit `r → 0` of `partialDerivVec ℝ α (incompleteBessel ν k)` for fixed
`k ≠ 0`. -/
theorem tendsto_partialDerivVec_incompleteBessel_zero_of_ne_zero (ν : ℝ) {n m : ℕ}
    (α : MultiIndex m) {k : EuclideanSpace ℝ (Fin n)} (hk : k ≠ 0) :
    Tendsto (partialDerivVec ℝ α (fun y : Fin m → ℝ ↦ incompleteBessel ν k (WithLp.toLp 2 y)))
      (𝓝 (0 : Fin m → ℝ))
      (𝓝 ((α.evenParityIndicator : ℝ) * crandallPoly α (α / 2) 0 *
        upperCrandall (ν - (α.degree : ℝ)) k)) := by
  have htend_0 : Tendsto (ofRealPi (d := m)) (𝓝 (0 : Fin m → ℝ)) (𝓝 0) := by
    simpa [ofRealPi_zero] using (continuous_ofRealPi m).tendsto (0 : Fin m → ℝ)
  have hlim_c :=
    (Complex.tendsto_partialDerivVec_incompleteBessel_zero_of_ne_zero (ν : ℂ) α hk).comp htend_0
  have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hlim_c
  have hrhs_re : ((α.evenParityIndicator : ℂ) * Complex.crandallPoly α (α / 2) 0 *
        Complex.upperCrandall ((ν : ℂ) - (α.degree : ℂ)) (fun j ↦ (k.ofLp j : ℂ))).re =
      (α.evenParityIndicator : ℝ) * crandallPoly α (α / 2) 0 *
        upperCrandall (ν - (α.degree : ℝ)) k := by
    have hcast : (((α.evenParityIndicator : ℝ) * crandallPoly α (α / 2) 0 *
          upperCrandall (ν - (α.degree : ℝ)) k : ℝ) : ℂ) =
        (α.evenParityIndicator : ℂ) * Complex.crandallPoly α (α / 2) 0 *
          Complex.upperCrandall ((ν : ℂ) - (α.degree : ℂ)) (fun j ↦ (k.ofLp j : ℂ)) := by
      push_cast; rw [ofReal_crandallPoly α (α / 2) 0, ofReal_upperCrandall]; push_cast; rfl
    rw [← hcast, Complex.ofReal_re]
  rw [hrhs_re] at hre_lim
  refine hre_lim.congr fun r ↦ ?_
  dsimp only [Function.comp_apply]
  have hF : AnalyticAt ℂ (Complex.incompleteBessel (ν : ℂ) k) (ofRealPi r) :=
    (Complex.differentiable_incompleteBessel (Or.inl hk)).differentiableOn
      |>.analyticAt_of_finiteDimensional Filter.univ_mem
  have hFf : ∀ᶠ y : Fin m → ℝ in 𝓝 r,
      Complex.incompleteBessel (ν : ℂ) k (ofRealPi y) =
        cplxEmbed ℝ (incompleteBessel ν k (WithLp.toLp 2 y)) :=
    Eventually.of_forall fun y ↦ by simp [cplxEmbed_apply, ofReal_incompleteBessel]; rfl
  rw [partialDerivVec_eq_ofReal (𝕜 := ℝ) hF hFf α, cplxEmbed_re, RCLike.re_to_real]

/-- **Joint continuous origin limit `(k, r) → (0, 0)` of real incomplete Bessel partial
derivatives** along `{p | p.1 ≠ 0}` when `ν - |α| < 0`:
$$\lim_{(k, r) \to (0, 0),\, k \neq 0} \partial_r^\alpha G_\nu(k, r) =
-\frac{2\,\chi(\alpha)\,P_{\alpha, \alpha / 2}(0)}{\nu - |\alpha|}.$$ -/
theorem tendsto_partialDerivVec_incompleteBessel_zero {ν : ℝ} {n m : ℕ} {α : MultiIndex m}
    (hν : ν - (α.degree : ℝ) < 0) :
    Tendsto
      (fun p : EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) ↦
        partialDerivVec ℝ α (fun y : Fin m → ℝ ↦ incompleteBessel ν p.1 (WithLp.toLp 2 y)) p.2)
      (𝓝[{p : EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) | p.1 ≠ 0}] (0, 0))
      (𝓝 (-2 * (α.evenParityIndicator : ℝ) * crandallPoly α (α / 2) 0 /
        (ν - (α.degree : ℝ)))) := by
  let φ : EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) → EuclideanSpace ℝ (Fin n) × (Fin m → ℂ) :=
    fun p ↦ (p.1, ofRealPi p.2)
  have hφ_cont : Continuous φ := continuous_fst.prodMk ((continuous_ofRealPi m).comp continuous_snd)
  have htend_0 : Tendsto φ (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa [φ, ofRealPi_zero] using hφ_cont.tendsto (0, 0)
  have htend_φ : Tendsto φ
      (𝓝[{p : EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) | p.1 ≠ 0}] (0, 0))
      (𝓝[{q : EuclideanSpace ℝ (Fin n) × (Fin m → ℂ) | q.1 ≠ 0}] (0, 0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨htend_0.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun p hp ↦ hp⟩
  have hlim_c := (Complex.tendsto_partialDerivVec_incompleteBessel_zero
    (ν := (ν : ℂ)) (by simpa using hν)).comp htend_φ
  have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hlim_c
  have hrhs_re : (-2 * (α.evenParityIndicator : ℂ) * Complex.crandallPoly α (α / 2) 0 /
        ((ν : ℂ) - (α.degree : ℂ))).re =
      -2 * (α.evenParityIndicator : ℝ) * crandallPoly α (α / 2) 0 / (ν - (α.degree : ℝ)) := by
    have hcast : (((-2 * (α.evenParityIndicator : ℝ) * crandallPoly α (α / 2) 0 /
          (ν - (α.degree : ℝ))) : ℝ) : ℂ) =
        -2 * (α.evenParityIndicator : ℂ) * Complex.crandallPoly α (α / 2) 0 /
          ((ν : ℂ) - (α.degree : ℂ)) := by
      push_cast; rw [ofReal_crandallPoly α (α / 2) 0,
        show (fun i : Fin m ↦ ((0 : Fin m → ℝ) i : ℂ)) = 0 by ext i; simp]
    rw [← hcast, Complex.ofReal_re]
  rw [hrhs_re] at hre_lim
  refine hre_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  dsimp only [Function.comp_apply, φ]
  have hF : AnalyticAt ℂ (Complex.incompleteBessel (ν : ℂ) p.1) (ofRealPi p.2) :=
    (Complex.differentiable_incompleteBessel (Or.inl hp)).differentiableOn
      |>.analyticAt_of_finiteDimensional Filter.univ_mem
  have hFf : ∀ᶠ y : Fin m → ℝ in 𝓝 p.2,
      Complex.incompleteBessel (ν : ℂ) p.1 (ofRealPi y) =
        cplxEmbed ℝ (incompleteBessel ν p.1 (WithLp.toLp 2 y)) :=
    Eventually.of_forall fun y ↦ by simp [cplxEmbed_apply, ofReal_incompleteBessel]; rfl
  rw [partialDerivVec_eq_ofReal (𝕜 := ℝ) hF hFf α, cplxEmbed_re, RCLike.re_to_real]

end Real

end
