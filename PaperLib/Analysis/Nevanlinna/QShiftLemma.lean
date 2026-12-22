module

public import PaperLib.Analysis.Nevanlinna.QShiftDivisor

import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.PoissonJensen
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Zero-Order `q`-Shift Lemma and Valiron Zero-Deficiency

The zero-order `q`-shift lemma on the logarithmic difference (Barnett–Halburd–Korhonen–Morgan;
Liu–Qi), zero-order `q`-shift invariance of Nevanlinna counting and characteristic functions
(Zhang–Korhonen; Xu–Liu–Cao), and Valiron's zero-deficiency theorem for zero-order entire
functions on `ℂ`.

## Main declarations

* `ValueDistribution.proximity_qShift_div_le`,
  `ValueDistribution.proximity_qShift_div_isLogSmallError`,
  `ValueDistribution.proximity_div_qShift_isLogSmallError`,
  `ValueDistribution.proximity_qShift_sub_isLogSmallError`
* `ValueDistribution.logCounting_top_qShift_sub_isLogSmallError`,
  `ValueDistribution.logCounting_zero_qShift_sub_isLogSmallError`,
  `ValueDistribution.truncatedLogCounting_top_qShift_sub_isLogSmallError`,
  `ValueDistribution.truncatedLogCounting_zero_qShift_sub_isLogSmallError`,
  `ValueDistribution.characteristic_qShift_sub_isLogSmallError`
* `ValueDistribution.proximity_inv_isLogSmallError_of_differentiable_order_zero`,
  `ValueDistribution.exists_const_proximity_inv_sub_isLogSmallError_of_differentiable_order_zero`,
  `ValueDistribution.exists_const_proximity_inv_le_of_differentiable_order_zero`,
  `ValueDistribution.proximity_inv_id_isLogSmallError_and_not_characteristic`
  (and counting-form Valiron zero-deficiency)

## References

* Goutam Haldar, *Value distribution and uniqueness for q-difference of meromorphic functions
  Sharing Two Sets*, arXiv:2103.03630 (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ComplexConjugate ENNReal NNReal

namespace ValueDistribution

/-! ### Section 1: Zero-Order `q`-Shift Lemma -/

section QShiftDifferenceLemma

private lemma eventually_codiscrete_qShift {P : ℂ → Prop} {q : ℂ} (hq : q ≠ 0) (c : ℂ)
    (h : ∀ᶠ w in codiscrete ℂ, P w) : ∀ᶠ z in codiscrete ℂ, P (q * z + c) := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE] at h ⊢; intro z
  have hmem : ∀ᶠ w in 𝓝[≠] (q * z + c), P w := h (q * z + c)
  change ∀ᶠ w in 𝓝[≠] z, P (q * w + c)
  rw [eventually_nhdsWithin_iff] at hmem ⊢
  filter_upwards [(show ContinuousAt (fun w : ℂ ↦ q * w + c) z by fun_prop).preimage_mem_nhds hmem]
    with w hw hne
  exact hw fun heq ↦ hne (mul_left_cancel₀ hq (add_right_cancel heq))

private lemma circleAverage_mono_codiscreteWithin {f₁ f₂ : ℂ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hf₁ : CircleIntegrable f₁ 0 r) (hf₂ : CircleIntegrable f₂ 0 r)
    (h : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), f₁ z ≤ f₂ z) :
    circleAverage f₁ 0 r ≤ circleAverage f₂ 0 r := by
  have hmin_int : CircleIntegrable (fun z ↦ min (f₁ z) (f₂ z)) 0 r := by
    have hinf : (fun z ↦ min (f₁ z) (f₂ z)) =
        fun z ↦ (2 : ℝ)⁻¹ • (f₁ z + f₂ z - |f₁ z - f₂ z|) := by
      ext z; rw [smul_eq_mul]
      rcases le_total (f₁ z) (f₂ z) with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    rw [hinf]; exact ((hf₁.add hf₂).sub (hf₁.sub hf₂).abs).const_smul (a := (2 : ℝ)⁻¹)
  rw [circleAverage_congr_codiscreteWithin (h.mono fun _ hz ↦ (min_eq_left hz).symm) hr]
  exact circleAverage_mono hmin_int hf₂ fun _ _ ↦ min_le_right _ _

private lemma abs_planarPoissonIntegral_log_norm_sub_le {f : ℂ → ℂ} {R : ℝ} {w₁ w₂ : ℂ}
    (hf : Meromorphic f) (hR : 0 < R) (hw₁ : ‖w₁‖ < R) (hw₂ : ‖w₂‖ < R) :
    |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R w₁ -
      TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R w₂| ≤
      (2 * R * ‖w₁ - w₂‖ / ((R - ‖w₁‖) * (R - ‖w₂‖))) * (proximity f ⊤ R + proximity f 0 R) := by
  have hg := hf.meromorphicOn.circleIntegrable_log_norm (c := 0) (R := R)
  have hnot : ∀ w : ℂ, ‖w‖ < R → w ∉ sphere (0 : ℂ) |R| := fun w hw ↦ by
    rw [mem_sphere_zero_iff_norm, abs_of_pos hR]; exact hw.ne
  have hi₁ := hg.continuousOn_smul (TauCeti.continuousOn_poissonKernel (c := 0) (hnot w₁ hw₁))
  have hi₂ := hg.continuousOn_smul (TauCeti.continuousOn_poissonKernel (c := 0) (hnot w₂ hw₂))
  rw [TauCeti.planarPoissonIntegral_def, TauCeti.planarPoissonIntegral_def,
    ← circleAverage_sub hi₁ hi₂, ← circleAverage_abs_log_norm_eq hf]
  set C : ℝ := 2 * R * ‖w₁ - w₂‖ / ((R - ‖w₁‖) * (R - ‖w₂‖))
  have hCint : CircleIntegrable (C • |fun ζ ↦ Real.log ‖f ζ‖|) 0 R := hg.abs.const_smul (a := C)
  refine abs_circleAverage_le_circleAverage_abs.trans ((circleAverage_mono (hi₁.sub hi₂).abs
    hCint fun ζ hζ ↦ ?_).trans_eq (by
      rw [circleAverage_smul, smul_eq_mul]; rfl))
  have hζ_norm : ‖ζ‖ = R := by simpa [mem_sphere, dist_zero_right, abs_of_pos hR] using hζ
  have hsub₁ : ζ - w₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h] at hζ_norm; linarith
  have hsub₂ : ζ - w₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h] at hζ_norm; linarith
  have hdiff : poissonKernel 0 w₁ ζ - poissonKernel 0 w₂ ζ =
      (2 * ζ * (w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))).re := by
    have hk : ∀ w, poissonKernel 0 w ζ = ((ζ + w) / (ζ - w)).re := fun w ↦ by
      simpa [herglotzRieszKernel_def] using
        congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := w)) ζ
    rw [hk w₁, hk w₂, ← Complex.sub_re]; congr 1; field_simp [hsub₁, hsub₂]; ring
  have hk_le : |poissonKernel 0 w₁ ζ - poissonKernel 0 w₂ ζ| ≤ C := by
    rw [hdiff]
    calc |(2 * ζ * (w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))).re|
        ≤ ‖2 * ζ * (w₁ - w₂) / ((ζ - w₁) * (ζ - w₂))‖ := Complex.abs_re_le_norm _
      _ = 2 * R * ‖w₁ - w₂‖ / (‖ζ - w₁‖ * ‖ζ - w₂‖) := by simp [hζ_norm]
      _ ≤ C := div_le_div_of_nonneg_left (by positivity)
          (mul_pos (sub_pos.mpr hw₁) (sub_pos.mpr hw₂))
          (mul_le_mul (by linarith [norm_sub_norm_le ζ w₁])
            (by linarith [norm_sub_norm_le ζ w₂]) (sub_pos.mpr hw₂).le (norm_nonneg _))
  change |poissonKernel 0 w₁ ζ * Real.log ‖f ζ‖ - poissonKernel 0 w₂ ζ * Real.log ‖f ζ‖| ≤
    C * |Real.log ‖f ζ‖|
  rw [← sub_mul, abs_mul]; exact mul_le_mul_of_nonneg_right hk_le (abs_nonneg _)

private lemma circleIntegrable_neg_log_norm_blaschkeFactor_qShift {r R : ℝ} {q c a : ℂ}
    (hr : 0 < r) (hq : q ≠ 0) (hqcR : ‖q‖ * r + ‖c‖ < R) (ha : ‖a‖ < R) :
    CircleIntegrable (fun z ↦ -Real.log ‖blaschkeFactor R a (q * z + c)‖) 0 r := by
  have hR : 0 < R := by linarith [mul_pos (norm_pos_iff.mpr hq) hr, norm_nonneg c]
  have han : AnalyticOnNhd ℂ (fun z : ℂ ↦ blaschkeFactor R a (q * z + c)) (sphere (0 : ℂ) |r|) :=
    fun z hz ↦ AnalyticAt.fun_comp (analyticAt_blaschkeFactor hR ha ((norm_add_le _ _).trans (by
      rw [norm_mul, show ‖z‖ = r by simpa [mem_sphere, dist_zero_right, abs_of_pos hr] using hz]
      exact hqcR.le))) ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
  exact han.meromorphicOn.circleIntegrable_log_norm.neg

private lemma circleAverage_neg_log_norm_blaschkeFactor_qShift_le {r R : ℝ} {q c a : ℂ}
    (hr : 0 < r) (hq : q ≠ 0) (hqcR : ‖q‖ * r + ‖c‖ < R) (ha : ‖a‖ < R) :
    circleAverage (fun z ↦ -Real.log ‖blaschkeFactor R a (q * z + c)‖) 0 r ≤
      Real.log (2 * R / (‖q‖ * r)) := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hR : 0 < R := by linarith [mul_pos hq_pos hr, norm_nonneg c]
  have hden_ne : ∀ z ∈ closedBall (0 : ℂ) |r|,
      (R : ℂ) ^ 2 - starRingEnd ℂ a * (q * z + c) ≠ 0 := fun z hz ↦ by
    rw [mem_closedBall_zero_iff, abs_of_pos hr] at hz
    exact denom_blaschkeFactor_ne_zero hR ha
      ((norm_add_le _ _).trans (by rw [norm_mul]; nlinarith [norm_nonneg q]))
  have hden_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ (R : ℂ) ^ 2 - starRingEnd ℂ a * (q * z + c))
      (closedBall (0 : ℂ) |r|) := analyticOnNhd_const.sub (analyticOnNhd_const.mul
        ((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const))
  set b : ℂ := (a - c) / q
  have hcod : (fun z ↦ -Real.log ‖blaschkeFactor R a (q * z + c)‖) =ᶠ[codiscreteWithin
      (sphere (0 : ℂ) |r|)] fun z ↦ (Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * (q * z + c)‖ -
        Real.log (R * ‖q‖)) - Real.log ‖z - b‖ := by
    filter_upwards [compl_singleton_mem_codiscreteWithin (s := sphere (0 : ℂ) |r|) b,
      self_mem_codiscreteWithin (sphere (0 : ℂ) |r|)] with z hz hzs
    have hzb : z - b ≠ 0 := sub_ne_zero.mpr (by simpa using hz)
    rw [blaschkeFactor_def, show q * z + c - a = q * (z - b) by dsimp [b]; field_simp [hq]; ring,
      norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Real.log_div (mul_ne_zero hR.ne' (mul_ne_zero hq_pos.ne' (norm_ne_zero_iff.mpr hzb)))
        (norm_ne_zero_iff.mpr (hden_ne z (sphere_subset_closedBall hzs))),
      Real.log_mul hR.ne' (mul_ne_zero hq_pos.ne' (norm_ne_zero_iff.mpr hzb)),
      Real.log_mul hq_pos.ne' (norm_ne_zero_iff.mpr hzb), Real.log_mul hR.ne' hq_pos.ne']; ring
  have h1 := (hden_an.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    (c := 0) (R := r)
  have h2 : CircleIntegrable (fun _ : ℂ ↦ Real.log (R * ‖q‖)) 0 r := circleIntegrable_const _ _ _
  have h12 : CircleIntegrable
      (fun z ↦ Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * (q * z + c)‖ - Real.log (R * ‖q‖)) 0 r :=
    h1.sub h2
  have h3 : CircleIntegrable (fun z ↦ Real.log ‖z - b‖) 0 r :=
    (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
  have havg_b : Real.log r ≤ circleAverage (fun z ↦ Real.log ‖z - b‖) 0 r := by
    rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne']
    linarith [posLog_nonneg (x := r⁻¹ * ‖0 - b‖)]
  rw [circleAverage_congr_codiscreteWithin hcod hr.ne', circleAverage_fun_sub h12 h3,
    circleAverage_fun_sub h1 h2, hden_an.circleAverage_log_norm_of_ne_zero hden_ne,
    circleAverage_const]
  simp only [mul_zero, zero_add]
  have hden0_pos : 0 < ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * c‖ :=
    norm_pos_iff.mpr (denom_blaschkeFactor_ne_zero hR ha (by linarith [mul_pos hq_pos hr]))
  have hden0_le : ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * c‖ ≤ 2 * R ^ 2 := by
    have := norm_sub_le ((R : ℂ) ^ 2) (starRingEnd ℂ a * c)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at this
    nlinarith [norm_nonneg a, norm_nonneg c, mul_pos hq_pos hr]
  calc Real.log ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * c‖ - Real.log (R * ‖q‖) -
          circleAverage (fun z ↦ Real.log ‖z - b‖) 0 r
      ≤ Real.log (2 * R ^ 2) - Real.log (R * ‖q‖) - Real.log r := by
        linarith [Real.log_le_log hden0_pos hden0_le]
    _ = Real.log (2 * R / (‖q‖ * r)) := by
        rw [show 2 * R ^ 2 = (2 * R) * R by ring, Real.log_mul (by positivity) hR.ne',
          Real.log_mul hR.ne' hq_pos.ne', Real.log_div (by positivity) (by positivity),
          Real.log_mul hq_pos.ne' hr.ne']; ring

private lemma int_mul_sub_le_toNat (d : ℤ) {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    (d : ℝ) * (y - x) ≤ (d.toNat : ℝ) * (-x) + ((-d).toNat : ℝ) * (-y) := by
  rcases le_or_gt 0 d with hnn | hneg
  · have hc : (d.toNat : ℝ) = (d : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
    have h0 : (0 : ℝ) ≤ (d : ℝ) := Int.cast_nonneg hnn
    rw [hc]; nlinarith [Nat.cast_nonneg (α := ℝ) (-d).toNat]
  · have hc : ((-d).toNat : ℝ) = -(d : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -d)
    have h0 : (0 : ℝ) ≤ -(d : ℝ) := by exact_mod_cast (by omega : 0 ≤ -d)
    rw [hc]; nlinarith [Nat.cast_nonneg (α := ℝ) d.toNat]

private lemma pointwise_posLog_qShift_div_le {f : ℂ → ℂ} {R : ℝ} {q c z : ℂ} {S : Finset ℂ}
    (hR : 0 < R) (hf : Meromorphic f) (hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤)
    (hsph_cb : ∀ ζ ∈ sphere (0 : ℂ) R, MeromorphicOn.divisor f (closedBall (0 : ℂ) R) ζ = 0)
    (hS_iff : ∀ a, a ∈ S ↔ a ∈ (MeromorphicOn.divisor f (closedBall (0 : ℂ) R)).support)
    (hS_ball : ∀ a ∈ S, ‖a‖ < R) (hz_ball : z ∈ ball (0 : ℂ) R)
    (hqzc_ball : q * z + c ∈ ball (0 : ℂ) R) (hfz_an : AnalyticAt ℂ f z) (hfz0 : f z ≠ 0)
    (hfqzc_an : AnalyticAt ℂ f (q * z + c)) (hfqzc0 : f (q * z + c) ≠ 0) :
    log⁺ ‖f (q * z + c) / f z‖ ≤
      |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R (q * z + c) -
        TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z| +
      ∑ a ∈ S, ((zeroMultiplicity f a : ℝ) * (-Real.log ‖blaschkeFactor R a z‖) +
        (poleMultiplicity f a : ℝ) * (-Real.log ‖blaschkeFactor R a (q * z + c)‖)) := by
  let D := MeromorphicOn.divisor f (closedBall (0 : ℂ) R)
  have hD_eq : ∀ u ∈ closedBall (0 : ℂ) R, D u = MeromorphicOn.divisor f Set.univ u := fun u hu ↦
    by rw [divisor_apply hf.meromorphicOn hu, divisor_apply hf.meromorphicOn (mem_univ u)]
  have hfinsum : ∀ w : ℂ, (∑ᶠ a ∈ ball (0 : ℂ) R, (D a : ℝ) * Real.log ‖blaschkeFactor R a w‖) =
      ∑ a ∈ S, (D a : ℝ) * Real.log ‖blaschkeFactor R a w‖ := fun w ↦
    finsum_mem_eq_sum_of_subset _ (fun a ha ↦ by
      simp only [mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at ha
      exact (hS_iff a).mpr ha.2.1) (fun a ha ↦ mem_ball_zero_iff.mpr (hS_ball a ha))
  have hpj_z := poisson_jensen_formula hR hf.meromorphicOn (fun u _ ↦ hntop u) hsph_cb
    hz_ball hfz_an hfz0
  have hpj_qzc := poisson_jensen_formula hR hf.meromorphicOn (fun u _ ↦ hntop u) hsph_cb
    hqzc_ball hfqzc_an hfqzc0
  rw [hfinsum z] at hpj_z; rw [hfinsum (q * z + c)] at hpj_qzc
  have hbl : ∀ a ∈ S, ∀ w ∈ ball (0 : ℂ) R, Real.log ‖blaschkeFactor R a w‖ ≤ 0 := fun a ha w hw ↦
    Real.log_nonpos (norm_nonneg _)
      (norm_blaschkeFactor_le_one_of_mem_closedBall hR (hS_ball a ha) (mem_ball_zero_iff.mp hw).le)
  have hsum_le : ∑ a ∈ S, (D a : ℝ) * Real.log ‖blaschkeFactor R a (q * z + c)‖ -
        ∑ a ∈ S, (D a : ℝ) * Real.log ‖blaschkeFactor R a z‖ ≤
      ∑ a ∈ S, ((zeroMultiplicity f a : ℝ) * (-Real.log ‖blaschkeFactor R a z‖) +
        (poleMultiplicity f a : ℝ) * (-Real.log ‖blaschkeFactor R a (q * z + c)‖)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [← mul_sub, zeroMultiplicity_def, poleMultiplicity_def,
      ← hD_eq a (mem_closedBall_zero_iff.mpr (hS_ball a ha).le)]
    exact int_mul_sub_le_toNat (D a) (hbl a ha z hz_ball) (hbl a ha (q * z + c) hqzc_ball)
  have hG_nn : 0 ≤ |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R (q * z + c) -
      TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z| +
      ∑ a ∈ S, ((zeroMultiplicity f a : ℝ) * (-Real.log ‖blaschkeFactor R a z‖) +
        (poleMultiplicity f a : ℝ) * (-Real.log ‖blaschkeFactor R a (q * z + c)‖)) :=
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun a ha ↦ add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr (hbl a ha z hz_ball)))
      (mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr (hbl a ha (q * z + c) hqzc_ball))))
  have hP_le := le_abs_self
    (TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R (q * z + c) -
      TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z)
  rw [Real.posLog_def, Pi.sup_apply, Pi.zero_apply, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hfqzc0) (norm_ne_zero_iff.mpr hfz0), hpj_qzc, hpj_z]
  exact sup_le hG_nn (by linarith)

/-- **Quantitative `q`-shift proximity bound**: for meromorphic `f`, `q ≠ 0`, `‖c‖ ≤ r`,
`2 * (‖q‖ + 2) ≤ M`, and divisor-free `R ∈ (M * r, (M + 1) * r)`, bounds
`proximity (fun z ↦ f (q * z + c) / f z) ⊤ r` via Poisson-kernel and Blaschke estimates. -/
theorem proximity_qShift_div_le {f : ℂ → ℂ} {r R M : ℝ} {q c : ℂ}
    (hf : Meromorphic f) (hq : q ≠ 0) (hr : 0 < r) (hc : ‖c‖ ≤ r)
    (hM : 2 * (‖q‖ + 2) ≤ M) (hR_gt : M * r < R) (hR_lt : R < (M + 1) * r)
    (hsph : ∀ ζ ∈ sphere (0 : ℂ) R, MeromorphicOn.divisor f Set.univ ζ = 0) :
    proximity (fun z ↦ f (q * z + c) / f z) ⊤ r ≤
      (8 * (‖q‖ + 2) / M) * (proximity f ⊤ R + proximity f 0 R) +
        Real.log (2 * (M + 1) / min 1 ‖q‖) *
          (unintegratedCounting f R + unintegratedCounting f⁻¹ R) := by
  classical
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hM_pos : 0 < M := by linarith
  have hR_pos : 0 < R := (mul_pos hM_pos hr).trans hR_gt
  have hq₀_pos : 0 < min 1 ‖q‖ := lt_min zero_lt_one hq_pos
  have hlog_nn : 0 ≤ Real.log (2 * (M + 1) / min 1 ‖q‖) :=
    Real.log_nonneg ((one_le_div hq₀_pos).mpr (by linarith [min_le_left (1 : ℝ) ‖q‖]))
  have hqcR : ‖q‖ * r + ‖c‖ < R := by nlinarith
  have hrR : r < R := by nlinarith
  by_cases hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤
  · let D := MeromorphicOn.divisor f (closedBall (0 : ℂ) R)
    have hD_eq : ∀ u ∈ closedBall (0 : ℂ) R, D u = MeromorphicOn.divisor f Set.univ u := fun u hu ↦
      by rw [divisor_apply hf.meromorphicOn hu, divisor_apply hf.meromorphicOn (mem_univ u)]
    have hsph_cb : ∀ ζ ∈ sphere (0 : ℂ) R, D ζ = 0 := fun ζ hζ ↦ by
      rw [hD_eq ζ (sphere_subset_closedBall hζ), hsph ζ hζ]
    have hD_fin : D.support.Finite := D.finiteSupport (isCompact_closedBall 0 R)
    set S : Finset ℂ := hD_fin.toFinset
    have hS_iff : ∀ a, a ∈ S ↔ a ∈ D.support := fun a ↦ hD_fin.mem_toFinset
    have hS_ball : ∀ a ∈ S, ‖a‖ < R := fun a ha ↦ by
      have ha_supp : a ∈ D.support := (hS_iff a).mp ha
      have ha_mem : a ∈ closedBall (0 : ℂ) R := D.supportWithinDomain ha_supp
      have ha_le : ‖a‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using ha_mem
      exact lt_of_le_of_ne ha_le fun heq ↦ ha_supp
        (hsph_cb a (by simpa [mem_sphere, dist_zero_right] using heq))
    have hcod_f : ∀ᶠ w in codiscrete ℂ, AnalyticAt ℂ f w ∧ f w ≠ 0 :=
      Filter.Eventually.and (show ∀ᶠ w in codiscrete ℂ, AnalyticAt ℂ f w from
        hf.meromorphicOn.analyticAt_mem_codiscreteWithin)
        (hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦ hntop u)
    set Pbd : ℝ := (8 * (‖q‖ + 2) / M) * (proximity f ⊤ R + proximity f 0 R)
    let B : ℂ → ℂ → ℝ := fun a z ↦
      (zeroMultiplicity f a : ℝ) * (-Real.log ‖blaschkeFactor R a z‖) +
        (poleMultiplicity f a : ℝ) * (-Real.log ‖blaschkeFactor R a (q * z + c)‖)
    have hpoint : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|),
        log⁺ ‖f (q * z + c) / f z‖ ≤ Pbd + ∑ a ∈ S, B a z := by
      filter_upwards [Filter.Eventually.and (self_mem_codiscreteWithin _)
        ((hcod_f.and (eventually_codiscrete_qShift hq c hcod_f)).filter_mono
          (codiscreteWithin_mono (subset_univ _)))]
        with z ⟨hz_sph, ⟨hfz_an, hfz0⟩, ⟨hfqzc_an, hfqzc0⟩⟩
      have hz_norm : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right, abs_of_pos hr] using hz_sph
      have hqzc_norm : ‖q * z + c‖ ≤ (‖q‖ + 1) * r :=
        (norm_add_le _ _).trans (by rw [norm_mul, hz_norm]; linarith)
      have hqzc_lt : ‖q * z + c‖ < R := hqzc_norm.trans_lt (by nlinarith)
      have hcoeff_le : 2 * R * ‖(q * z + c) - z‖ / ((R - ‖q * z + c‖) * (R - ‖z‖)) ≤
          8 * (‖q‖ + 2) / M := by
        have hdn : ‖(q * z + c) - z‖ ≤ (‖q‖ + 2) * r :=
          (norm_sub_le _ _).trans (by rw [hz_norm]; linarith)
        calc 2 * R * ‖(q * z + c) - z‖ / ((R - ‖q * z + c‖) * (R - ‖z‖))
            ≤ 2 * R * ((‖q‖ + 2) * r) / ((R / 2) * (R / 2)) := div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hdn (by positivity)) (by positivity)
              (mul_le_mul (by nlinarith) (by rw [hz_norm]; nlinarith)
                (by positivity) (by nlinarith))
          _ = 8 * (‖q‖ + 2) * (r / R) := by field_simp [hR_pos.ne']; ring
          _ ≤ 8 * (‖q‖ + 2) * (1 / M) := mul_le_mul_of_nonneg_left
              ((div_le_div_iff₀ hR_pos hM_pos).mpr (by linarith)) (by positivity)
          _ = 8 * (‖q‖ + 2) / M := by ring
      have hP_le := (abs_planarPoissonIntegral_log_norm_sub_le hf hR_pos hqzc_lt
        (by rw [hz_norm]; exact hrR)).trans (mul_le_mul_of_nonneg_right hcoeff_le
          (add_nonneg (proximity_nonneg (f := f) (a := ⊤) R)
            (proximity_nonneg (f := f) (a := 0) R)))
      have hpt := pointwise_posLog_qShift_div_le hR_pos hf hntop hsph_cb hS_iff hS_ball
        (by rw [mem_ball_zero_iff, hz_norm]; exact hrR) (mem_ball_zero_iff.mpr hqzc_lt)
        hfz_an hfz0 hfqzc_an hfqzc0
      linarith
    have hbf0 : ∀ a ∈ S, CircleIntegrable (fun z ↦ -Real.log ‖blaschkeFactor R a z‖) 0 r :=
      fun a ha ↦ by
        simpa using circleIntegrable_neg_log_norm_blaschkeFactor_qShift hr one_ne_zero
          (c := 0) (by simpa using hrR) (hS_ball a ha)
    have hbfq : ∀ a ∈ S,
        CircleIntegrable (fun z ↦ -Real.log ‖blaschkeFactor R a (q * z + c)‖) 0 r :=
      fun a ha ↦ circleIntegrable_neg_log_norm_blaschkeFactor_qShift hr hq hqcR (hS_ball a ha)
    have hint_B : ∀ a ∈ S, CircleIntegrable (B a) 0 r := fun a ha ↦
      ((hbf0 a ha).const_smul (a := (zeroMultiplicity f a : ℝ))).add
        ((hbfq a ha).const_smul (a := (poleMultiplicity f a : ℝ)))
    have hint_sum : CircleIntegrable (fun z ↦ ∑ a ∈ S, B a z) 0 r := by
      rw [show (fun z ↦ ∑ a ∈ S, B a z) = ∑ a ∈ S, B a by ext z; simp [Finset.sum_apply]]
      exact CircleIntegrable.sum S hint_B
    have havg_B : ∀ a ∈ S, circleAverage (B a) 0 r ≤
        Real.log (2 * (M + 1) / min 1 ‖q‖) *
          ((poleMultiplicity f a : ℝ) + (zeroMultiplicity f a : ℝ)) := fun a ha ↦ by
      have heqB : circleAverage (B a) 0 r =
          (zeroMultiplicity f a : ℝ) *
            circleAverage (fun z ↦ -Real.log ‖blaschkeFactor R a z‖) 0 r +
          (poleMultiplicity f a : ℝ) *
            circleAverage (fun z ↦ -Real.log ‖blaschkeFactor R a (q * z + c)‖) 0 r := by
        rw [show B a = ((zeroMultiplicity f a : ℝ) • fun z ↦ -Real.log ‖blaschkeFactor R a z‖) +
            ((poleMultiplicity f a : ℝ) • fun z ↦ -Real.log ‖blaschkeFactor R a (q * z + c)‖) by
              ext z; simp [B], circleAverage_add (hbf0 a ha).const_smul (hbfq a ha).const_smul,
          circleAverage_smul, circleAverage_smul, smul_eq_mul, smul_eq_mul]
      have hb1 : circleAverage (fun z ↦ -Real.log ‖blaschkeFactor R a z‖) 0 r ≤
          Real.log (2 * (M + 1) / min 1 ‖q‖) := by
        rw [circleAverage_neg_log_norm_blaschkeFactor hr hrR (hS_ball a ha)]
        refine Real.log_le_log (div_pos hR_pos (lt_max_of_lt_left hr)) ?_
        calc R / max r ‖a‖ ≤ R / r := div_le_div_of_nonneg_left hR_pos.le hr (le_max_left _ _)
          _ ≤ M + 1 := (div_le_iff₀ hr).mpr hR_lt.le
          _ ≤ 2 * (M + 1) / min 1 ‖q‖ := (le_div_iff₀ hq₀_pos).mpr
              (by nlinarith [min_le_left (1 : ℝ) ‖q‖])
      have hb2 : circleAverage (fun z ↦ -Real.log ‖blaschkeFactor R a (q * z + c)‖) 0 r ≤
          Real.log (2 * (M + 1) / min 1 ‖q‖) :=
        (circleAverage_neg_log_norm_blaschkeFactor_qShift_le hr hq hqcR (hS_ball a ha)).trans
          (Real.log_le_log (by positivity) (calc
            2 * R / (‖q‖ * r) = (2 / ‖q‖) * (R / r) := by field_simp [hq_pos.ne', hr.ne']
            _ ≤ (2 / ‖q‖) * (M + 1) := by gcongr; exact (div_le_iff₀ hr).mpr hR_lt.le
            _ = 2 * (M + 1) / ‖q‖ := by ring
            _ ≤ 2 * (M + 1) / min 1 ‖q‖ :=
                div_le_div_of_nonneg_left (by positivity) hq₀_pos (min_le_right 1 ‖q‖)))
      rw [heqB]
      nlinarith [Nat.cast_nonneg (α := ℝ) (zeroMultiplicity f a),
        Nat.cast_nonneg (α := ℝ) (poleMultiplicity f a)]
    have hsum_mult : ∀ (m : ℂ → ℕ), (∀ a, MeromorphicOn.divisor f Set.univ a = 0 → m a = 0) →
        ∑ a ∈ S, (m a : ℝ) = ∑ᶠ a ∈ closedBall (0 : ℂ) R, (m a : ℝ) := fun m hm ↦ by
      symm; refine finsum_mem_eq_sum_of_subset _ (fun a ha ↦ ?_)
        (fun a ha ↦ mem_closedBall_zero_iff.mpr (hS_ball a ha).le)
      simp only [mem_inter_iff, Function.mem_support, Nat.cast_ne_zero] at ha
      rw [Finset.mem_coe, hS_iff, Function.mem_support, hD_eq a ha.1]; exact fun h0 ↦ ha.2 (hm a h0)
    have hsp : ∑ a ∈ S, (poleMultiplicity f a : ℝ) = unintegratedCounting f R := by
      rw [unintegratedCounting_def]
      exact hsum_mult (poleMultiplicity f) fun a h0 ↦ by simp [poleMultiplicity_def, h0]
    have hsz : ∑ a ∈ S, (zeroMultiplicity f a : ℝ) = unintegratedCounting f⁻¹ R := by
      rw [unintegratedCounting_def]; simp_rw [poleMultiplicity_inv_eq_zeroMultiplicity]
      exact hsum_mult (zeroMultiplicity f) fun a h0 ↦ by simp [zeroMultiplicity_def, h0]
    rw [proximity_top]
    calc circleAverage (fun z ↦ log⁺ ‖f (q * z + c) / f z‖) 0 r
        ≤ circleAverage (fun z ↦ Pbd + ∑ a ∈ S, B a z) 0 r := circleAverage_mono_codiscreteWithin
          hr.ne' ((meromorphic_qShift hf hq c).div hf).meromorphicOn.circleIntegrable_posLog_norm
          ((circleIntegrable_const _ _ _).add hint_sum) hpoint
      _ = Pbd + ∑ a ∈ S, circleAverage (B a) 0 r := by
          rw [circleAverage_fun_add (circleIntegrable_const _ _ _) hint_sum, circleAverage_const,
            circleAverage_fun_sum hint_B]
      _ ≤ Pbd + ∑ a ∈ S, Real.log (2 * (M + 1) / min 1 ‖q‖) *
            ((poleMultiplicity f a : ℝ) + (zeroMultiplicity f a : ℝ)) :=
          add_le_add le_rfl (Finset.sum_le_sum havg_B)
      _ = Pbd + Real.log (2 * (M + 1) / min 1 ‖q‖) *
            (unintegratedCounting f R + unintegratedCounting f⁻¹ R) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hsp, hsz]
  · push Not at hntop
    have hdiv_zero : (fun z ↦ f (q * z + c) / f z) =ᶠ[codiscrete ℂ] fun _ ↦ (0 : ℂ) :=
      ((Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp hntop).mono
        fun _ hz ↦ by simp [hz]
    rw [proximity_congr_codiscrete hdiv_zero hr.ne', proximity_const, norm_zero, posLog_zero]
    have hp1 : 0 ≤ proximity f ⊤ R := proximity_nonneg (f := f) (a := ⊤) R
    have hp2 : 0 ≤ proximity f 0 R := proximity_nonneg (f := f) (a := 0) R
    have hn1 : 0 ≤ unintegratedCounting f R := unintegratedCounting_nonneg f R
    have hn2 : 0 ≤ unintegratedCounting f⁻¹ R := unintegratedCounting_nonneg f⁻¹ R
    positivity

private lemma logCounting_zero_le_characteristic_add {f : ℂ → ℂ} (hf : Meromorphic f) (r : ℝ) :
    logCounting f 0 r ≤ characteristic f ⊤ r +
      max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have hinv : characteristic f⁻¹ ⊤ r ≤ characteristic f ⊤ r +
      max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
    linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := r))).1]
  have hm : 0 ≤ proximity f⁻¹ ⊤ r := proximity_nonneg (f := f⁻¹) (a := ⊤) r
  have hN : logCounting f 0 r ≤ characteristic f⁻¹ ⊤ r := by
    rw [← logCounting_inv]
    change logCounting f⁻¹ ⊤ r ≤ proximity f⁻¹ ⊤ r + logCounting f⁻¹ ⊤ r; linarith
  exact hN.trans hinv

private lemma proximity_zero_le_characteristic_add {f : ℂ → ℂ} (hf : Meromorphic f) {r : ℝ}
    (hr : 1 ≤ r) : proximity f 0 r ≤ characteristic f ⊤ r +
      max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have hN : 0 ≤ logCounting f⁻¹ ⊤ r := logCounting_nonneg hr
  have hinv : characteristic f⁻¹ ⊤ r ≤ characteristic f ⊤ r +
      max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
    linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := r))).1]
  rw [← proximity_inv]
  exact (show proximity f⁻¹ ⊤ r ≤ proximity f⁻¹ ⊤ r + logCounting f⁻¹ ⊤ r by linarith).trans hinv

private lemma logCounting_zero_mul_shift_sub_isLogSmallError {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) {lam : ℝ} (hlam : 0 < lam) :
    IsLogSmallError f (fun r ↦ logCounting f 0 (lam * r) - logCounting f 0 r) := by
  simpa [logCounting_zero] using logCounting_divisor_mul_shift_sub_isLogSmallError hf hord
    (posPart_nonneg _) (C := 1)
    (C' := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) hlam
    (Eventually.of_forall fun r ↦ by
      rw [← logCounting_zero, one_mul]; exact logCounting_zero_le_characteristic_add hf r)

private lemma proximity_div_const_isLogSmallError {f g : ℂ → ℂ} {w : ℂ}
    (hf : f =ᶠ[codiscrete ℂ] fun _ ↦ w) (hg : g =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    IsLogSmallError f (fun r ↦ proximity (fun z ↦ g z / f z) ⊤ r) := by
  have hdiv : (fun z ↦ g z / f z) =ᶠ[codiscrete ℂ] fun _ ↦ w / w := by
    filter_upwards [hg, hf] with z h1 h2; rw [h1, h2]
  refine (IsLogSmallError.zero f).congr_eventually
    ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
  dsimp only; rw [proximity_congr_codiscrete hdiv hr.ne', proximity_const]
  have hww : ‖w / w‖ ≤ 1 := by by_cases hw0 : w = 0 <;> simp [hw0]
  exact ((posLog_eq_zero_iff _).mpr (by rwa [abs_of_nonneg (norm_nonneg _)])).symm

private lemma unintegratedCounting_le_logCounting_sub_div_log_two (g : ℂ → ℂ) {r R M : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hR_gt : M * r < R) (hR_lt : R < (M + 1) * r) :
    unintegratedCounting g R ≤
      (logCounting g ⊤ (2 * (M + 1) * r) - logCounting g ⊤ (M * r)) / Real.log 2 := by
  have hR_pos : 0 < R := (mul_pos hM hr).trans hR_gt
  have h1 := unintegratedCounting_mul_log_div_le_logCounting_sub g hR_pos (by linarith : R ≤ 2 * R)
  rw [show 2 * R / R = 2 by field_simp [hR_pos.ne']] at h1
  have hmono1 := logCounting_monotoneOn (f := g) (e := ⊤) (mem_Ioi.mpr (by linarith))
    (mem_Ioi.mpr (by positivity)) (by linarith : 2 * R ≤ 2 * (M + 1) * r)
  have hmono2 := logCounting_monotoneOn (f := g) (e := ⊤) (mem_Ioi.mpr (by positivity))
    (mem_Ioi.mpr hR_pos) hR_gt.le
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]; linarith

/-- **Barnett--Halburd--Korhonen--Morgan / Liu--Qi Zero-Order `q`-Shift Lemma**: for meromorphic
`f : ℂ → ℂ` with `nevanlinnaOrder f = 0`, `q ≠ 0`, and `c : ℂ`,
`proximity (fun z ↦ f (q * z + c) / f z) ⊤` is `IsLogSmallError f`. -/
theorem proximity_qShift_div_isLogSmallError {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    IsLogSmallError f (fun r ↦ proximity (fun z ↦ f (q * z + c) / f z) ⊤ r) := by
  by_cases hconst : ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨w, hw⟩ := hconst
    exact proximity_div_const_isLogSmallError hw (eventually_codiscrete_qShift hq c hw)
  · refine isLogSmallError_of_forall_add
      ((eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦ characteristic_nonneg hr) fun k ↦ ?_
    set M : ℝ := 32 * ((k : ℝ) + 1) * (‖q‖ + 2)
    have hM_ge : 2 * (‖q‖ + 2) ≤ M := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; dsimp [M]; nlinarith [norm_nonneg q]
    have hM_pos : 0 < M := by linarith [norm_nonneg q]
    set K : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    set B : ℝ := Real.log (2 * (M + 1) / min 1 ‖q‖) / Real.log 2
    let S : ℝ → ℝ := fun r ↦
      (16 * (‖q‖ + 2) / M) * (characteristic f ⊤ ((M + 1) * r) - characteristic f ⊤ r) +
      (8 * (‖q‖ + 2) / M) * K +
      B * ((logCounting f ⊤ (2 * (M + 1) * r) - logCounting f ⊤ (M * r)) +
        (logCounting f 0 (2 * (M + 1) * r) - logCounting f 0 (M * r)))
    refine ⟨S, ?_, ?_⟩
    · have hNtop : ∀ {lam : ℝ}, 0 < lam →
          IsLogSmallError f (fun r ↦ logCounting f ⊤ (lam * r) - logCounting f ⊤ r) :=
        fun hlam ↦ by
          simpa [logCounting_top] using logCounting_divisor_mul_shift_sub_isLogSmallError hf hord
            (negPart_nonneg _) (C := 1) (C' := 0) hlam (Eventually.of_forall fun r ↦ by
              have hm : 0 ≤ proximity f ⊤ r := proximity_nonneg (f := f) (a := ⊤) r
              rw [← logCounting_top]
              change logCounting f ⊤ r ≤ 1 * (proximity f ⊤ r + logCounting f ⊤ r) + 0; linarith)
      have h3 : IsLogSmallError f
          (fun r ↦ logCounting f ⊤ (2 * (M + 1) * r) - logCounting f ⊤ (M * r)) :=
        ((hNtop (by linarith : 0 < 2 * (M + 1))).sub (hNtop hM_pos)).congr_eventually
          (Eventually.of_forall fun r ↦ by ring)
      have h4 : IsLogSmallError f
          (fun r ↦ logCounting f 0 (2 * (M + 1) * r) - logCounting f 0 (M * r)) :=
        ((logCounting_zero_mul_shift_sub_isLogSmallError hf hord
            (by linarith : 0 < 2 * (M + 1))).sub
          (logCounting_zero_mul_shift_sub_isLogSmallError hf hord hM_pos)).congr_eventually
          (Eventually.of_forall fun r ↦ by ring)
      exact (((characteristic_mul_shift_sub_isLogSmallError hf hord
          (by linarith : 0 < M + 1)).const_mul (16 * (‖q‖ + 2) / M)).add
        (IsLogSmallError.of_const_of_not_const hf hconst ((8 * (‖q‖ + 2) / M) * K))).add
        ((h3.add h4).const_mul B)
    · filter_upwards [eventually_ge_atTop (max 1 ‖c‖)] with r hr
      have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
      have hr_pos : 0 < r := zero_lt_one.trans_le hr1
      obtain ⟨R, hR_Ioo, hR_sph⟩ := exists_radius_no_divisor_on_sphere hf
        (r₂ := (M + 1) * r) (mul_pos hM_pos hr_pos) (by nlinarith)
      have hR_pos : 0 < R := (mul_pos hM_pos hr_pos).trans hR_Ioo.1
      have hR1 : 1 ≤ R := by nlinarith [norm_nonneg q, hR_Ioo.1]
      have hbase := proximity_qShift_div_le hf hq hr_pos ((le_max_right _ _).trans hr)
        hM_ge hR_Ioo.1 hR_Ioo.2 hR_sph
      have hprox_top : proximity f ⊤ R ≤ characteristic f ⊤ R := by
        have hN : 0 ≤ logCounting f ⊤ R := logCounting_nonneg hR1
        change proximity f ⊤ R ≤ proximity f ⊤ R + logCounting f ⊤ R; linarith
      have hprox_zero := proximity_zero_le_characteristic_add hf hR1
      have hT_mono := characteristic_monotoneOn hf (mem_Ioi.mpr hR_pos)
        (mem_Ioi.mpr (by positivity)) hR_Ioo.2.le
      have hn_top := unintegratedCounting_le_logCounting_sub_div_log_two f hr_pos hM_pos
        hR_Ioo.1 hR_Ioo.2
      have hn_zero := unintegratedCounting_le_logCounting_sub_div_log_two f⁻¹ hr_pos hM_pos
        hR_Ioo.1 hR_Ioo.2
      rw [logCounting_inv] at hn_zero
      have hlog_nn : 0 ≤ Real.log (2 * (M + 1) / min 1 ‖q‖) :=
        Real.log_nonneg ((one_le_div (lt_min zero_lt_one (norm_pos_iff.mpr hq))).mpr
          (by linarith [min_le_left (1 : ℝ) ‖q‖]))
      have hcoeff_eq : 16 * (‖q‖ + 2) / M = 1 / (2 * ((k : ℝ) + 1)) := by
        dsimp [M]; have hq2 : 0 < ‖q‖ + 2 := by linarith [norm_nonneg q]
        field_simp [hq2.ne']; ring
      have hmul1 := (mul_le_mul_of_nonneg_left
        (show proximity f ⊤ R + proximity f 0 R ≤ 2 * characteristic f ⊤ ((M + 1) * r) + K by
          linarith) (show 0 ≤ 8 * (‖q‖ + 2) / M by positivity)).trans_eq (show
        8 * (‖q‖ + 2) / M * (2 * characteristic f ⊤ ((M + 1) * r) + K) =
          16 * (‖q‖ + 2) / M * characteristic f ⊤ r +
            16 * (‖q‖ + 2) / M * (characteristic f ⊤ ((M + 1) * r) - characteristic f ⊤ r) +
            8 * (‖q‖ + 2) / M * K by ring)
      have hmul2 : Real.log (2 * (M + 1) / min 1 ‖q‖) *
            (unintegratedCounting f R + unintegratedCounting f⁻¹ R) ≤
          B * ((logCounting f ⊤ (2 * (M + 1) * r) - logCounting f ⊤ (M * r)) +
            (logCounting f 0 (2 * (M + 1) * r) - logCounting f 0 (M * r))) :=
        (mul_le_mul_of_nonneg_left (add_le_add hn_top hn_zero) hlog_nn).trans_eq
          (by dsimp [B]; ring)
      rw [abs_of_nonneg (proximity_nonneg (f := fun z ↦ f (q * z + c) / f z) (a := ⊤) r)]
      dsimp [S]; rw [← hcoeff_eq]; linarith

/-- Reciprocal form of the zero-order `q`-shift lemma: `proximity (f z / f (q * z + c)) ⊤` is
`IsLogSmallError f`. -/
theorem proximity_div_qShift_isLogSmallError {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    IsLogSmallError f (fun r ↦ proximity (fun z ↦ f z / f (q * z + c)) ⊤ r) := by
  by_cases hconst : ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨w, hw⟩ := hconst
    have hq_eq : (fun z ↦ f (q * z + c)) =ᶠ[codiscrete ℂ] fun _ ↦ w :=
      eventually_codiscrete_qShift hq c hw
    exact (isLogSmallError_congr_codiscrete (hw.trans hq_eq.symm)).mpr
      (proximity_div_const_isLogSmallError hq_eq hw)
  · have h := proximity_qShift_div_isLogSmallError hf.inv (by rw [nevanlinnaOrder_inv hf, hord])
      hq c
    rw [show (fun z ↦ f⁻¹ (q * z + c) / f⁻¹ z) = fun z ↦ f z / f (q * z + c) by
      ext z; simp [div_eq_mul_inv, mul_comm]] at h
    set K : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    exact isLogSmallError_of_characteristic_le (C := 1) (S₀ := fun _ ↦ K)
      hasZeroLogarithmicDensity_empty (IsLogSmallError.of_const_of_not_const hf hconst K)
      (Eventually.of_forall fun r _ ↦ by
        rw [one_mul]
        linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := r))).1]) h

/-- For meromorphic `f` of order `0`, `q ≠ 0`, and `c : ℂ`,
`proximity (fun z ↦ f (q * z + c)) ⊤ r - proximity f ⊤ r` is `IsLogSmallError f`. -/
theorem proximity_qShift_sub_isLogSmallError {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    IsLogSmallError f (fun r ↦ proximity (fun z ↦ f (q * z + c)) ⊤ r - proximity f ⊤ r) := by
  by_cases hconst : ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨w, hw⟩ := hconst
    have hq_eq : (fun z ↦ f (q * z + c)) =ᶠ[codiscrete ℂ] fun _ ↦ w :=
      eventually_codiscrete_qShift hq c hw
    refine (IsLogSmallError.zero f).congr_eventually ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦
      by dsimp only; rw [proximity_congr_codiscrete hq_eq hr.ne',
        proximity_congr_codiscrete hw hr.ne', sub_self])
  · have hfq : Meromorphic (fun z ↦ f (q * z + c)) := meromorphic_qShift hf hq c
    have hf_ne : ∀ᶠ z in codiscrete ℂ, f z ≠ 0 :=
      hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ hu ↦
        hconst ⟨0, (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp ⟨u, hu⟩⟩
    refine IsLogSmallError.of_abs_le ?_ ((proximity_qShift_div_isLogSmallError hf hord hq c).add
      (proximity_div_qShift_isLogSmallError hf hord hq c))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hup : proximity (fun z ↦ f (q * z + c)) ⊤ r ≤
        proximity (fun z ↦ f (q * z + c) / f z) ⊤ r + proximity f ⊤ r := by
      have hmul : (fun z ↦ f (q * z + c) / f z) * f =ᶠ[codiscrete ℂ] fun z ↦ f (q * z + c) :=
        hf_ne.mono fun z hz ↦ by simp [div_mul_cancel₀ _ hz]
      rw [← proximity_congr_codiscrete hmul hr.ne']
      exact proximity_mul_top_le (hfq.div hf) hf r
    have hlo : proximity f ⊤ r ≤
        proximity (fun z ↦ f z / f (q * z + c)) ⊤ r + proximity (fun z ↦ f (q * z + c)) ⊤ r := by
      have hmul : (fun z ↦ f z / f (q * z + c)) * (fun z ↦ f (q * z + c)) =ᶠ[codiscrete ℂ] f :=
        (eventually_codiscrete_qShift hq c hf_ne).mono fun z hz ↦ by
          simp [div_mul_cancel₀ _ hz]
      rw [← proximity_congr_codiscrete hmul hr.ne']
      exact proximity_mul_top_le (hf.div hfq) hfq r
    have h1 : 0 ≤ proximity (fun z ↦ f (q * z + c) / f z) ⊤ r :=
      proximity_nonneg (f := fun z ↦ f (q * z + c) / f z) (a := ⊤) r
    have h2 : 0 ≤ proximity (fun z ↦ f z / f (q * z + c)) ⊤ r :=
      proximity_nonneg (f := fun z ↦ f z / f (q * z + c)) (a := ⊤) r
    rw [abs_of_nonneg (add_nonneg h1 h2), abs_le]; exact ⟨by linarith, by linarith⟩

end QShiftDifferenceLemma

/-! ### Section 2: `q`-Shift Invariance and Valiron Zero-Deficiency -/

section QShiftInvarianceAndValiron

/-- Zero-order `q`-shift invariance of the pole counting function. -/
theorem logCounting_top_qShift_sub_isLogSmallError {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    IsLogSmallError f (fun r ↦ logCounting (fun z ↦ f (q * z + c)) ⊤ r - logCounting f ⊤ r) := by
  simpa only [logCounting_top, divisor_qShift_univ f hq c, qShiftDivisor_negPart] using
    logCounting_divisor_qShift_sub_isLogSmallError hf hord hq c (negPart_nonneg _)
      (C := 1) (C' := 0) (Eventually.of_forall fun r ↦ by
        have hm : 0 ≤ proximity f ⊤ r := proximity_nonneg (f := f) (a := ⊤) r
        rw [← logCounting_top]
        change logCounting f ⊤ r ≤ 1 * (proximity f ⊤ r + logCounting f ⊤ r) + 0; linarith)

/-- Zero-order `q`-shift invariance of the zero counting function. -/
theorem logCounting_zero_qShift_sub_isLogSmallError {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    IsLogSmallError f (fun r ↦ logCounting (fun z ↦ f (q * z + c)) 0 r - logCounting f 0 r) := by
  simpa only [logCounting_zero, divisor_qShift_univ f hq c, qShiftDivisor_posPart] using
    logCounting_divisor_qShift_sub_isLogSmallError hf hord hq c (posPart_nonneg _)
      (C := 1) (C' := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|)
      (Eventually.of_forall fun r ↦ by
        rw [← logCounting_zero, one_mul]; exact logCounting_zero_le_characteristic_add hf r)

/-- Zero-order `q`-shift invariance of the reduced pole counting function. -/
theorem truncatedLogCounting_top_qShift_sub_isLogSmallError {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    IsLogSmallError f (fun r ↦
      truncatedLogCounting (fun z ↦ f (q * z + c)) ⊤ r - truncatedLogCounting f ⊤ r) := by
  simpa only [truncatedLogCounting_top, divisor_qShift_univ f hq c, qShiftDivisor_negPart,
    qShiftDivisor_truncate₁] using
    logCounting_divisor_qShift_sub_isLogSmallError hf hord hq c
      (Function.locallyFinsuppWithin.truncate_nonneg 1 zero_le_one (negPart_nonneg _))
      (C := 1) (C' := 0) ((eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦ by
        have h1 : truncatedLogCounting f ⊤ r ≤ logCounting f ⊤ r := truncatedLogCounting_le hr1
        have hm : 0 ≤ proximity f ⊤ r := proximity_nonneg (f := f) (a := ⊤) r
        rw [← truncatedLogCounting_top]
        change truncatedLogCounting f ⊤ r ≤ 1 * (proximity f ⊤ r + logCounting f ⊤ r) + 0
        linarith)

/-- Zero-order `q`-shift invariance of the reduced zero counting function. -/
theorem truncatedLogCounting_zero_qShift_sub_isLogSmallError {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    IsLogSmallError f (fun r ↦
      truncatedLogCounting (fun z ↦ f (q * z + c)) 0 r - truncatedLogCounting f 0 r) := by
  simpa only [truncatedLogCounting_zero, divisor_qShift_univ f hq c, qShiftDivisor_posPart,
    qShiftDivisor_truncate₁] using
    logCounting_divisor_qShift_sub_isLogSmallError hf hord hq c
      (Function.locallyFinsuppWithin.truncate_nonneg 1 zero_le_one (posPart_nonneg _))
      (C := 1) (C' := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|)
      ((eventually_ge_atTop (1 : ℝ)).mono fun r hr1 ↦ by
        rw [← truncatedLogCounting_zero, one_mul]
        exact (truncatedLogCounting_le hr1).trans (logCounting_zero_le_characteristic_add hf r))

/-- **Zero-order `q`-shift invariance of the Nevanlinna characteristic**:
`characteristic (fun z ↦ f (q * z + c)) ⊤ r - characteristic f ⊤ r` is `IsLogSmallError f`. -/
theorem characteristic_qShift_sub_isLogSmallError {f : ℂ → ℂ} (hf : Meromorphic f)
    (hord : nevanlinnaOrder f = 0) {q : ℂ} (hq : q ≠ 0) (c : ℂ) :
    IsLogSmallError f (fun r ↦
      characteristic (fun z ↦ f (q * z + c)) ⊤ r - characteristic f ⊤ r) :=
  ((proximity_qShift_sub_isLogSmallError hf hord hq c).add
    (logCounting_top_qShift_sub_isLogSmallError hf hord hq c)).congr_eventually
    (Eventually.of_forall fun r ↦ by
      change _ = (proximity (fun z ↦ f (q * z + c)) ⊤ r +
        logCounting (fun z ↦ f (q * z + c)) ⊤ r) - (proximity f ⊤ r + logCounting f ⊤ r); ring)

/-- **Valiron Zero-Deficiency Theorem for Zero-Order Entire Functions**: for every non-constant
entire function `h : ℂ → ℂ` with `nevanlinnaOrder h = 0`, `proximity h⁻¹ ⊤` is
`IsLogSmallError h`. -/
theorem proximity_inv_isLogSmallError_of_differentiable_order_zero {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) (hne : ¬ ∃ w : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ w)
    (hord : nevanlinnaOrder h = 0) :
    IsLogSmallError h (fun r ↦ proximity h⁻¹ ⊤ r) := by
  classical
  have hh_an : AnalyticOnNhd ℂ h Set.univ := hh.differentiableOn.analyticOnNhd isOpen_univ
  have hh_mero : Meromorphic h := fun z ↦ (hh_an z trivial).meromorphicAt
  have hntop : ∀ u : ℂ, meromorphicOrderAt h u ≠ ⊤ := fun u hu ↦
    hne ⟨0, (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hh_mero).mp ⟨u, hu⟩⟩
  set K : ℝ := max |Real.log ‖h 0‖| |Real.log ‖meromorphicTrailingCoeffAt h 0‖|
  have hK_nn : 0 ≤ K := (abs_nonneg _).trans (le_max_left _ _)
  refine isLogSmallError_of_forall_add
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hr ↦ characteristic_nonneg hr) fun k ↦ ?_
  set M : ℝ := 8 * ((k : ℝ) + 1) + 1
  have hM1_pos : 0 < M - 1 := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hM_pos : 0 < M := by linarith
  let S : ℝ → ℝ := fun r ↦ (logCounting h 0 ((M + 1) * r) - logCounting h 0 r) +
    (4 / (M - 1)) * (characteristic h ⊤ ((M + 1) * r) - characteristic h ⊤ r) +
    (2 + 2 / (M - 1)) * K
  refine ⟨S, (((logCounting_zero_mul_shift_sub_isLogSmallError hh_mero hord
      (by linarith : 0 < M + 1)).add ((characteristic_mul_shift_sub_isLogSmallError hh_mero hord
        (by linarith : 0 < M + 1)).const_mul (4 / (M - 1)))).add
      (IsLogSmallError.of_const_of_not_const hh_mero hne ((2 + 2 / (M - 1)) * K))), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  obtain ⟨R, hR_Ioo, hR_sph⟩ := exists_radius_no_divisor_on_sphere hh_mero
    (r₂ := (M + 1) * r) (mul_pos hM_pos hr_pos) (by nlinarith)
  have hrR : r < R := by nlinarith [hR_Ioo.1]
  have hR_pos : 0 < R := hr_pos.trans hrR
  have hR1 : 1 ≤ R := hr1.trans hrR.le
  let D := MeromorphicOn.divisor h (closedBall (0 : ℂ) R)
  have hsph_cb : ∀ ζ ∈ sphere (0 : ℂ) R, D ζ = 0 := fun ζ hζ ↦ by
    rw [divisor_apply hh_mero.meromorphicOn (sphere_subset_closedBall hζ),
      ← divisor_apply hh_mero.meromorphicOn (mem_univ ζ), hR_sph ζ hζ]
  have hP0 : TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖h ζ‖) 0 R 0 =
      logCounting h 0 R + Real.log ‖meromorphicTrailingCoeffAt h 0‖ := by
    have hjen := logCounting_zero_sub_logCounting_top_eq_circleAverage_sub_const hh_mero hR_pos.ne'
    simp only [Pi.sub_apply, logCounting_top_of_differentiable hh R, sub_zero] at hjen
    have hK0 : TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖h ζ‖) 0 R 0 =
        circleAverage (fun ζ ↦ Real.log ‖h ζ‖) 0 R := by
      rw [TauCeti.planarPoissonIntegral_def]; refine circleAverage_congr_sphere fun ζ hζ ↦ ?_
      have hζ_norm : ‖ζ‖ = R := by
        simpa [mem_sphere, dist_zero_right, abs_of_pos hR_pos] using hζ
      change poissonKernel 0 0 ζ * Real.log ‖h ζ‖ = Real.log ‖h ζ‖
      simp [poissonKernel_def, hζ_norm, hR_pos.ne']
    rw [hK0]; linarith
  have hprox_top : proximity h ⊤ R = characteristic h ⊤ R :=
    (characteristic_top_eq_proximity_of_differentiable hh R).symm
  have hprox_zero := proximity_zero_le_characteristic_add hh_mero hR1
  have hT_R_nn : 0 ≤ characteristic h ⊤ R := characteristic_nonneg hR1
  set U : ℝ := logCounting h 0 R + K + (2 * r / (R - r)) * (2 * characteristic h ⊤ R + K)
  have hU_nn : 0 ≤ U := by
    have : 0 ≤ logCounting h 0 R := logCounting_nonneg hR1
    have := sub_pos.mpr hrR; dsimp [U]; positivity
  have hcod : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), z ∈ sphere (0 : ℂ) |r| ∧ h z ≠ 0 :=
    Filter.Eventually.and (self_mem_codiscreteWithin _)
      ((hh_mero.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦
        hntop u).filter_mono (codiscreteWithin_mono (subset_univ _)))
  have hpoint : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) |r|), log⁺ ‖h z‖ ≤ U := by
    filter_upwards [hcod] with z ⟨hz_sph, hhz0⟩
    have hz_norm : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right, abs_of_pos hr_pos] using hz_sph
    have hpj := poisson_jensen_formula hR_pos hh_mero.meromorphicOn (fun u _ ↦ hntop u)
      hsph_cb (by rw [mem_ball_zero_iff, hz_norm]; exact hrR) (hh_an z trivial) hhz0
    have hbl_nonpos : (∑ᶠ a ∈ ball (0 : ℂ) R, (D a : ℝ) * Real.log ‖blaschkeFactor R a z‖) ≤ 0 := by
      have hfin := D.finiteSupport (isCompact_closedBall 0 R)
      have hsub : ball (0 : ℂ) R ∩
          Function.support (fun a ↦ (D a : ℝ) * Real.log ‖blaschkeFactor R a z‖) ⊆
          hfin.toFinset.filter (· ∈ ball (0 : ℂ) R) := fun a ha ↦ by
        simp only [mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at ha
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ha.2.1, ha.1⟩)
      rw [finsum_mem_eq_sum_of_subset _ hsub fun _ ha ↦ (Finset.mem_filter.mp ha).2]
      exact Finset.sum_nonpos fun a ha ↦ mul_nonpos_of_nonneg_of_nonpos
        (Int.cast_nonneg ((hh_an.mono (subset_univ _)).divisor_nonneg a))
        (Real.log_nonpos (norm_nonneg _) (norm_blaschkeFactor_le_one_of_mem_closedBall hR_pos
          (mem_ball_zero_iff.mp (Finset.mem_filter.mp ha).2) (by rw [hz_norm]; exact hrR.le)))
    dsimp only [D] at hbl_nonpos
    have hPdiff := abs_planarPoissonIntegral_log_norm_sub_le hh_mero hR_pos
      (by rw [hz_norm]; exact hrR) (by rw [norm_zero]; exact hR_pos)
    rw [sub_zero, norm_zero, sub_zero, hz_norm,
      show 2 * R * r / ((R - r) * R) = 2 * r / (R - r) by
        field_simp [hR_pos.ne', (sub_pos.mpr hrR).ne']] at hPdiff
    have hmul := mul_le_mul_of_nonneg_left
      (show proximity h ⊤ R + proximity h 0 R ≤ 2 * characteristic h ⊤ R + K by linarith)
      (show 0 ≤ 2 * r / (R - r) by have := sub_pos.mpr hrR; positivity)
    have h1 := (le_abs_self _).trans hPdiff
    have h2 : Real.log ‖meromorphicTrailingCoeffAt h 0‖ ≤ K :=
      (le_abs_self _).trans (le_max_right _ _)
    rw [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]
    exact sup_le hU_nn (by dsimp [U]; linarith)
  have hT_le_U : characteristic h ⊤ r ≤ U := by
    rw [characteristic_top_eq_proximity_of_differentiable hh r, proximity_top,
      ← circleAverage_const U (0 : ℂ) r]
    exact circleAverage_mono_codiscreteWithin hr_pos.ne'
      hh_mero.meromorphicOn.circleIntegrable_posLog_norm (circleIntegrable_const _ _ _) hpoint
  have hfmt : proximity h⁻¹ ⊤ r ≤ characteristic h ⊤ r + K - logCounting h 0 r := by
    have h1 : characteristic h⁻¹ ⊤ r ≤ characteristic h ⊤ r + K := by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hh_mero (R := r))).1]
    change proximity h⁻¹ ⊤ r + logCounting h⁻¹ ⊤ r ≤ _ at h1; rw [logCounting_inv] at h1; linarith
  have hfrac : 2 * r / (R - r) ≤ 2 / (M - 1) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hrR) hM1_pos]; nlinarith [hR_Ioo.1]
  have hN_mono := logCounting_monotoneOn (f := h) (e := 0) (mem_Ioi.mpr hR_pos)
    (mem_Ioi.mpr (by positivity)) hR_Ioo.2.le
  have hT_mono := characteristic_monotoneOn hh_mero (mem_Ioi.mpr hR_pos)
    (mem_Ioi.mpr (by positivity)) hR_Ioo.2.le
  have hcoeff_eq : 4 / (M - 1) = 1 / (2 * ((k : ℝ) + 1)) := by dsimp [M]; field_simp; ring
  have hmul_le := (mul_le_mul hfrac
      (show 2 * characteristic h ⊤ R + K ≤ 2 * characteristic h ⊤ ((M + 1) * r) + K by linarith)
      (by positivity) (by positivity)).trans_eq
    (show (2 / (M - 1)) * (2 * characteristic h ⊤ ((M + 1) * r) + K) =
      (4 / (M - 1)) * characteristic h ⊤ r +
        (4 / (M - 1)) * (characteristic h ⊤ ((M + 1) * r) - characteristic h ⊤ r) +
        (2 / (M - 1)) * K by ring)
  rw [abs_of_nonneg (proximity_nonneg (f := h⁻¹) (a := ⊤) r)]
  dsimp [S]; rw [← hcoeff_eq]; linarith

/-- Valiron zero-deficiency in counting form: `characteristic h ⊤ r - logCounting h 0 r` is
`IsLogSmallError h` for non-constant zero-order entire `h`. -/
theorem characteristic_sub_logCounting_zero_isLogSmallError_of_differentiable_order_zero
    {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hne : ¬ ∃ w : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ w) (hord : nevanlinnaOrder h = 0) :
    IsLogSmallError h (fun r ↦ characteristic h ⊤ r - logCounting h 0 r) := by
  have hh_mero : Meromorphic h :=
    fun z ↦ ((hh.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt
  set K : ℝ := max |Real.log ‖h 0‖| |Real.log ‖meromorphicTrailingCoeffAt h 0‖|
  refine IsLogSmallError.of_abs_le ?_
    ((proximity_inv_isLogSmallError_of_differentiable_order_zero hh hne hord).add
      (IsLogSmallError.of_const_of_not_const hh_mero hne K))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
  have h1 := abs_le.mp (characteristic_sub_characteristic_inv_le hh_mero (R := r))
  have h2 : characteristic h⁻¹ ⊤ r = proximity h⁻¹ ⊤ r + logCounting h 0 r := by
    rw [← logCounting_inv]; rfl
  have hp_nn : 0 ≤ proximity h⁻¹ ⊤ r := proximity_nonneg (f := h⁻¹) (a := ⊤) r
  rw [abs_of_nonneg (add_nonneg hp_nn ((abs_nonneg _).trans (le_max_left _ _))), abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Valiron zero-deficiency allowing constant entire functions: there exists `C ≥ 0` such that
`r ↦ proximity h⁻¹ ⊤ r - C` is `IsLogSmallError h`. -/
theorem exists_const_proximity_inv_sub_isLogSmallError_of_differentiable_order_zero
    {h : ℂ → ℂ} (hh : Differentiable ℂ h) (hord : nevanlinnaOrder h = 0) :
    ∃ C ≥ 0, IsLogSmallError h (fun r ↦ proximity h⁻¹ ⊤ r - C) := by
  by_cases hconst : ∃ w : ℂ, h =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨w, hw⟩ := hconst
    have hinv : h⁻¹ =ᶠ[codiscrete ℂ] fun _ ↦ w⁻¹ := hw.mono fun _ hz ↦ by simp [hz]
    refine ⟨posLog ‖w⁻¹‖, posLog_nonneg, (IsLogSmallError.zero h).congr_eventually
      ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)⟩
    dsimp only; rw [proximity_congr_codiscrete hinv hr.ne', proximity_const, sub_self]
  · exact ⟨0, le_rfl, by simpa using
      proximity_inv_isLogSmallError_of_differentiable_order_zero hh hconst hord⟩

/-- Upper-bound corollary of Valiron zero-deficiency for arbitrary zero-order entire functions. -/
theorem exists_const_proximity_inv_le_of_differentiable_order_zero {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) (hord : nevanlinnaOrder h = 0) :
    ∃ C ≥ 0, ∃ E : Set ℝ, HasZeroLogarithmicDensity E ∧
      ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E → proximity h⁻¹ ⊤ r ≤ ε * characteristic h ⊤ r + C := by
  obtain ⟨C, hC, hS⟩ :=
    exists_const_proximity_inv_sub_isLogSmallError_of_differentiable_order_zero hh hord
  rw [isLogSmallError_def] at hS
  rcases hS with ⟨E, hE, hS⟩
  exact ⟨C, hC, E, hE, fun ε hε ↦ (hS ε hε).mono fun _ hr hrE ↦ by
    linarith [(le_abs_self _).trans (hr hrE)]⟩

/-- Non-vacuity witness: `id : ℂ → ℂ` satisfies Valiron zero-deficiency while
`characteristic id ⊤` is not `IsLogSmallError id`. -/
theorem proximity_inv_id_isLogSmallError_and_not_characteristic :
    IsLogSmallError (id : ℂ → ℂ) (fun r ↦ proximity (id : ℂ → ℂ)⁻¹ ⊤ r) ∧
      ¬ IsLogSmallError (id : ℂ → ℂ) (characteristic (id : ℂ → ℂ) ⊤) := by
  have hne : ¬ ∃ w : ℂ, (id : ℂ → ℂ) =ᶠ[codiscrete ℂ] fun _ ↦ w :=
    (isBigO_characteristic_top_one_iff Meromorphic.id).not.mp not_isBigO_characteristic_id_top_one
  have hord : nevanlinnaOrder (id : ℂ → ℂ) = 0 := by
    have heq : (Polynomial.X : Polynomial ℂ).eval = (id : ℂ → ℂ) := by ext z; simp
    rw [← heq]; exact nevanlinnaOrder_polynomial_eval (Polynomial.X : Polynomial ℂ)
  exact ⟨proximity_inv_isLogSmallError_of_differentiable_order_zero differentiable_id hne hord,
    not_isLogSmallError_characteristic_of_not_const Meromorphic.id hne⟩

end QShiftInvarianceAndValiron

end ValueDistribution
