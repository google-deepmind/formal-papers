module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.QSpaceKernel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# Forward `Q_β` → `ℋ^{-β, 2}` Poisson Carleson Bound

This module proves the forward direction of Proposition (i)
(Lemma 7 / Eq. (32) of Xiao 2015) for `β ∈ (0, 1)` on an arbitrary nontrivial finite-dimensional
real inner product space `E`: every `f ∈ Q_β(E)` satisfies
`scaledHarmonicCarlesonSeminorm (-β) (poissonExtension f) ≤ C(E, β) * qSpaceSeminorm β f`.

The proof avoids Fourier analysis and uses `fderiv_poissonExtension_eq_integral_sub` with
`c = f x`, splitting the integral into `ball x₀ (2r)` (handled by Cauchy–Schwarz with the exact
exponent split `(n + 1 - β) + (n + 1 + β) = 2(n + 1)` followed by Tonelli and
`lintegral_time_kernel_split`) and `(ball x₀ (2r))ᶜ` (handled via `Q_β ⊆ BMO` and
`setIntegral_exterior_bmo_tail` / `setIntegral_exterior_rpow_neg`).

## Main declarations

* `MeasureTheory.scaledHarmonicCarlesonSeminorm_poissonExtension_le_qSpaceSeminorm`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

section ForwardQSpaceCarleson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma ennrpow_sq_half_qu (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma ennrpow_half_sq_qu (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma ofReal_rpow_half_eq_sqrt_qu {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt a) := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by positivity), ← Real.sqrt_eq_rpow]

/-- Pointwise gradient-squared bound for `poissonExtension f` on `ball x₀ r × (0, ∞)` splitting
into the near ball `ball x₀ (2r)` (via Cauchy–Schwarz) and the exterior `(ball x₀ (2r))ᶜ` (via
`Q_β ⊆ BMO` tail bounds). -/
private lemma grad_sq_pointwise_bound_of_memQSpace
    {β C_d C_t K_ext I_β C_bmo : ℝ} (hC_d : 0 < C_d) (hC_t : 0 < C_t)
    (hbd_d : ∀ (x : E) {t : ℝ}, 0 < t →
      ‖fderiv ℝ (toUpperHalfSpace (fun (y : E) (s : ℝ) ↦ poissonKernel s y))
        (WithLp.toLp 2 (x, t))‖ ≤ C_d * (‖x‖ + t) ^ (-((finrank ℝ E : ℝ) + 1)))
    (hbd_t : ∀ {f : E → ℝ}, MemSquareCampanato 0 f → ∀ (x₀ : E) {r : ℝ}, 0 < r →
      ∫ y in (ball x₀ (2 * r))ᶜ,
          ‖y - x₀‖ ^ (-((finrank ℝ E : ℝ) + 1)) * |f y - ⨍ z in ball x₀ (2 * r), f z| ≤
        C_t * r⁻¹ * (squareCampanatoSeminorm 0 f).toReal)
    (hext_int : ∀ (x₀ : E) {r : ℝ}, 0 < r →
      ∫ y in (ball x₀ (2 * r))ᶜ, ‖y - x₀‖ ^ (-((finrank ℝ E : ℝ) + 1)) ≤ K_ext * r⁻¹)
    (hint_Sβ : Integrable (fun w : E ↦ (‖w‖ + 1) ^ (-((finrank ℝ E : ℝ) + 1 - β))) volume)
    (hI_def : I_β = ∫ w : E, (‖w‖ + 1) ^ (-((finrank ℝ E : ℝ) + 1 - β)))
    {f : E → ℝ} (hf : MemQSpace β f) (hf_bmo : MemSquareCampanato 0 f)
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (hBMO_le : (squareCampanatoSeminorm 0 f).toReal ≤ C_bmo * (qSpaceSeminorm β f).toReal)
    (x₀ : E) {r : ℝ} (hr : 0 < r) {x : E} (hx : x ∈ ball x₀ r) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (totalGradNormSq (poissonExtension f) x t) ≤
      ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * t ^ (-(1 - β))) *
        (∫⁻ y in ball x₀ (2 * r), ENNReal.ofReal (|f x - f y| ^ 2 *
          (‖x - y‖ + t) ^ (-((finrank ℝ E : ℝ) + 1 + β)))) +
      ENNReal.ofReal (3 * (C_d * 2 ^ ((finrank ℝ E : ℝ) + 1) * C_t * C_bmo * r⁻¹ *
        (qSpaceSeminorm β f).toReal) ^ 2) +
      ENNReal.ofReal (3 * (C_d * 2 ^ ((finrank ℝ E : ℝ) + 1) * K_ext * r⁻¹) ^ 2 *
        (f x - ⨍ z in ball x₀ (2 * r), f z) ^ 2) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set Q : ℝ := (qSpaceSeminorm β f).toReal
  set c2B : ℝ := ⨍ z in ball x₀ (2 * r), f z
  have hscale_β : ∫ w : E, (‖w‖ + t) ^ (-(n + 1 - β)) = t ^ (-(1 - β)) * I_β := by
    have hrew : (fun w : E ↦ (‖w‖ + t) ^ (-(n + 1 - β))) =
        fun w ↦ t ^ (-(n + 1 - β)) * (‖t⁻¹ • w‖ + 1) ^ (-(n + 1 - β)) := by
      ext w
      rw [show ‖w‖ + t = t * (‖t⁻¹ • w‖ + 1) by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]; field_simp,
        Real.mul_rpow ht.le (by positivity)]
    rw [hrew, integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E)
        (fun w : E ↦ (‖w‖ + 1) ^ (-(n + 1 - β))) ht.le, ← hI_def]
    simp only [smul_eq_mul, ← Real.rpow_natCast t]
    rw [← mul_assoc, ← Real.rpow_add ht]; congr 2; ring
  rw [totalGradNormSq_def, fderiv_poissonExtension_eq_integral_sub hf.1.aestronglyMeasurable
    hf_tail (f x) x ht]
  have hwt : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1))) volume := by
    simpa only [add_comm (‖_‖) 1] using integrable_norm_add_rpow_neg (E := E) one_pos
  have hf_sub_tail (c : ℝ) :
      Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 1)) * |f y - c|) volume := by
    refine (hf_tail.add (hwt.const_mul |c|)).mono'
      (((continuous_const.add continuous_norm).rpow_const fun y ↦
        Or.inl (show (0 : ℝ) < 1 + ‖y‖ by positivity).ne').aestronglyMeasurable.mul
        (hf.1.aestronglyMeasurable.sub aestronglyMeasurable_const).norm) (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hpos : 0 ≤ (1 + ‖y‖) ^ (-(n + 1)) := Real.rpow_nonneg (by positivity) _
    have htri : |f y - c| ≤ |f y| + |c| := abs_sub _ _
    dsimp only [Pi.add_apply]; nlinarith
  have hint_near : IntegrableOn (fun y : E ↦ |f y - f x| * (‖x - y‖ + t) ^ (-(n + 1)))
      (ball x₀ (2 * r)) volume := by
    have hfi : IntegrableOn (fun y : E ↦ |f y - f x|) (ball x₀ (2 * r)) volume :=
      ((hf.1.integrableOn_isCompact (isCompact_closedBall x₀ (2 * r))).mono_set
        ball_subset_closedBall |>.sub (integrableOn_const measure_ball_lt_top.ne)).norm
    refine (hfi.mul_const (t ^ (-(n + 1)))).mono'
      (((hf.1.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).norm).mul
        ((((continuous_const.sub continuous_id).norm.add continuous_const).measurable.pow_const
          _).aestronglyMeasurable.restrict))
      (ae_restrict_of_forall_mem measurableSet_ball fun y _ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht
      (by linarith [norm_nonneg (x - y)]) (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)]))
      (abs_nonneg _)
  set M : ℝ := (1 + ‖x₀‖ + 2 * r) / (2 * r)
  have hM : 0 < M := by positivity
  have hfar_rpow (y : E) (hy : y ∈ (ball x₀ (2 * r))ᶜ) :
      ‖y - x₀‖ ^ (-(n + 1)) ≤ M ^ (n + 1) * (1 + ‖y‖) ^ (-(n + 1)) := by
    have hy2r : 2 * r ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hy
    have h1y : 1 + ‖y‖ ≤ M * ‖y - x₀‖ := by
      have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_le_norm_sub_add y x₀
      have hM1 : 1 ≤ M := (one_le_div (by positivity)).mpr (by linarith [norm_nonneg x₀])
      have hMr : 1 + ‖x₀‖ + 2 * r = M * (2 * r) := (div_mul_cancel₀ _ (by positivity)).symm
      nlinarith [norm_nonneg (y - x₀)]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) ((inv_mul_le_iff₀ hM).mpr h1y)
      (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hM.le,
      ← Real.rpow_neg hM.le, neg_neg]
  have hint_far1 : IntegrableOn (fun y : E ↦ ‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|)
      (ball x₀ (2 * r))ᶜ volume :=
    (((hf_sub_tail c2B).const_mul (M ^ (n + 1))).integrableOn).mono'
      ((((continuous_id.sub continuous_const).norm.measurable.pow_const
        (-(n + 1))).aestronglyMeasurable.restrict).mul
        ((hf.1.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).norm))
      (ae_restrict_of_forall_mem measurableSet_ball.compl fun y hy ↦ by
        rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hfar_rpow y hy) (abs_nonneg _))
  have hint_far2 : IntegrableOn (fun y : E ↦ ‖y - x₀‖ ^ (-(n + 1))) (ball x₀ (2 * r))ᶜ volume :=
    ((hwt.const_mul (M ^ (n + 1))).integrableOn).mono'
      (((continuous_id.sub continuous_const).norm.measurable.pow_const
        (-(n + 1))).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_ball.compl fun y hy ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hfar_rpow y hy)
  set N₁ : ℝ := C_d * ∫ y in ball x₀ (2 * r), |f y - f x| * (‖x - y‖ + t) ^ (-(n + 1))
  set N₂ : ℝ := C_d * 2 ^ (n + 1) * C_t * C_bmo * r⁻¹ * Q
  set N₃ : ℝ := C_d * 2 ^ (n + 1) * K_ext * r⁻¹ * |f x - c2B|
  have hN_le : ‖∫ y : E, (f y - f x) • fderiv ℝ
      (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)) (WithLp.toLp 2 (x - y, t))‖ ≤
      N₁ + N₂ + N₃ := by
    have hint_norm : Integrable (fun y : E ↦ ‖(f y - f x) • fderiv ℝ
        (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
          (WithLp.toLp 2 (x - y, t))‖) volume := by
      have hcont_d : Continuous fun y : E ↦ fderiv ℝ
          (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
            (WithLp.toLp 2 (x - y, t)) :=
        (contDiffOn_poissonKernel.continuousOn_fderiv_of_isOpen (isOpen_upperHalfSpaceSet E)
          (by simp)).comp_continuous
            ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
              ((continuous_const.sub continuous_id).prodMk continuous_const)) fun _ ↦ ht
      set Kx : ℝ := (1 + (1 + ‖x‖ + t / 2) / (t / 2)) ^ (n + 1)
      refine ((hf_sub_tail (f x)).const_mul (C_d * Kx)).mono'
        (((hf.1.aestronglyMeasurable.sub aestronglyMeasurable_const).smul
          hcont_d.aestronglyMeasurable).norm) (.of_forall fun y ↦ ?_)
      have hloc := local_tail_dom x ht (mem_ball_self (half_pos ht)) y
      rw [norm_norm, norm_smul, Real.norm_eq_abs]
      calc |f y - f x| * ‖fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
              (WithLp.toLp 2 (x - y, t))‖
        _ ≤ |f y - f x| * (C_d * (Kx * (1 + ‖y‖) ^ (-(n + 1)))) :=
            mul_le_mul_of_nonneg_left ((hbd_d (x - y) ht).trans
              (mul_le_mul_of_nonneg_left hloc.2 hC_d.le)) (abs_nonneg _)
        _ = C_d * Kx * ((1 + ‖y‖) ^ (-(n + 1)) * |f y - f x|) := by ring
    have hsplit : ∫ y : E, ‖(f y - f x) • fderiv ℝ
          (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
            (WithLp.toLp 2 (x - y, t))‖ =
        (∫ y in ball x₀ (2 * r), ‖(f y - f x) • fderiv ℝ
          (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
            (WithLp.toLp 2 (x - y, t))‖) +
        (∫ y in (ball x₀ (2 * r))ᶜ, ‖(f y - f x) • fderiv ℝ
          (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
            (WithLp.toLp 2 (x - y, t))‖) :=
      (integral_add_compl measurableSet_ball hint_norm).symm
    have h1_le : ∫ y in ball x₀ (2 * r), ‖(f y - f x) • fderiv ℝ
          (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
            (WithLp.toLp 2 (x - y, t))‖ ≤ N₁ := by
      rw [show N₁ = ∫ y in ball x₀ (2 * r), C_d * (|f y - f x| * (‖x - y‖ + t) ^ (-(n + 1))) by
        rw [integral_const_mul]]
      refine setIntegral_mono_on hint_norm.integrableOn (hint_near.const_mul C_d)
        measurableSet_ball fun y _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      calc |f y - f x| * ‖fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
              (WithLp.toLp 2 (x - y, t))‖
        _ ≤ |f y - f x| * (C_d * (‖x - y‖ + t) ^ (-(n + 1))) :=
            mul_le_mul_of_nonneg_left (hbd_d (x - y) ht) (abs_nonneg _)
        _ = C_d * (|f y - f x| * (‖x - y‖ + t) ^ (-(n + 1))) := by ring
    have h2_le : ∫ y in (ball x₀ (2 * r))ᶜ, ‖(f y - f x) • fderiv ℝ
          (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
            (WithLp.toLp 2 (x - y, t))‖ ≤ N₂ + N₃ := by
      have hdom_far : IntegrableOn (fun y : E ↦
          (C_d * 2 ^ (n + 1)) * (‖y - x₀‖ ^ (-(n + 1)) * |f y - c2B|) +
          (C_d * 2 ^ (n + 1) * |f x - c2B|) * ‖y - x₀‖ ^ (-(n + 1)))
          (ball x₀ (2 * r))ᶜ volume :=
        (hint_far1.const_mul _).add (hint_far2.const_mul _)
      have hmono := setIntegral_mono_on hint_norm.integrableOn hdom_far
        measurableSet_ball.compl fun y hy ↦ ?_
      · rw [integral_add (hint_far1.const_mul _) (hint_far2.const_mul _),
          integral_const_mul, integral_const_mul] at hmono
        have ht1 := mul_le_mul_of_nonneg_left ((hbd_t hf_bmo x₀ hr).trans
          (mul_le_mul_of_nonneg_left hBMO_le (by positivity)))
          (by positivity : 0 ≤ C_d * 2 ^ (n + 1))
        have ht2 := mul_le_mul_of_nonneg_left (hext_int x₀ hr)
          (by positivity : 0 ≤ C_d * 2 ^ (n + 1) * |f x - c2B|)
        have hN2_eq : C_d * 2 ^ (n + 1) * (C_t * r⁻¹ * (C_bmo * Q)) = N₂ := by dsimp [N₂]; ring
        have hN3_eq : C_d * 2 ^ (n + 1) * |f x - c2B| * (K_ext * r⁻¹) = N₃ := by dsimp [N₃]; ring
        linarith
      · have hy2r : 2 * r ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hy
        have hxr : ‖x - x₀‖ < r := mem_ball_iff_norm.mp hx
        have hlow : (1 / 2 : ℝ) * ‖y - x₀‖ ≤ ‖x - y‖ + t := by
          have htri := norm_le_norm_sub_add (y - x₀) (x - x₀)
          rw [show y - x₀ - (x - x₀) = y - x by abel, norm_sub_rev y x] at htri
          linarith
        have hker : ‖fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
            (WithLp.toLp 2 (x - y, t))‖ ≤ C_d * 2 ^ (n + 1) * ‖y - x₀‖ ^ (-(n + 1)) := by
          refine (hbd_d (x - y) ht).trans ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hC_d.le
          have hy_pos : 0 < ‖y - x₀‖ := lt_of_lt_of_le (by positivity) hy2r
          refine (Real.rpow_le_rpow_of_nonpos (by positivity) hlow
            (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])).trans_eq ?_
          rw [Real.mul_rpow (by positivity) (by positivity), one_div, Real.inv_rpow zero_le_two,
            ← Real.rpow_neg zero_le_two, neg_neg]
        have htri_f : |f y - f x| ≤ |f y - c2B| + |f x - c2B| := by
          have := abs_sub_le (f y) c2B (f x); rw [abs_sub_comm c2B (f x)] at this; exact this
        rw [norm_smul, Real.norm_eq_abs]
        calc |f y - f x| * ‖fderiv ℝ (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
                (WithLp.toLp 2 (x - y, t))‖
          _ ≤ (|f y - c2B| + |f x - c2B|) * (C_d * 2 ^ (n + 1) * ‖y - x₀‖ ^ (-(n + 1))) :=
              mul_le_mul htri_f hker (norm_nonneg _) (by positivity)
          _ = _ := by ring
    exact (norm_integral_le_integral_norm _).trans (by rw [hsplit]; linarith)
  have hN1_sq : ENNReal.ofReal (N₁ ^ 2) ≤
      ENNReal.ofReal (C_d ^ 2 * (I_β + 1) * t ^ (-(1 - β))) *
        ∫⁻ y in ball x₀ (2 * r),
          ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β))) := by
    have hcs_lint : (∫⁻ y in ball x₀ (2 * r),
          ENNReal.ofReal (|f y - f x| * (‖x - y‖ + t) ^ (-(n + 1)))) ^ 2 ≤
        (∫⁻ y in ball x₀ (2 * r), ENNReal.ofReal ((‖x - y‖ + t) ^ (-(n + 1 - β)))) *
        (∫⁻ y in ball x₀ (2 * r),
          ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β)))) := by
      set u : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((‖x - y‖ + t) ^ (-(n + 1 - β) / 2))
      set v : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (|f x - f y| *
        (‖x - y‖ + t) ^ (-(n + 1 + β) / 2))
      have hu_m : AEMeasurable u (volume.restrict (ball x₀ (2 * r))) :=
        ((((continuous_const.sub continuous_id).norm.add continuous_const).measurable.pow_const
          _).ennreal_ofReal).aemeasurable
      have hv_m : AEMeasurable v (volume.restrict (ball x₀ (2 * r))) :=
        (((aestronglyMeasurable_const.sub hf.1.aestronglyMeasurable.restrict).norm.aemeasurable
          ).mul ((((continuous_const.sub continuous_id).norm.add
            continuous_const).measurable.pow_const _).aemeasurable)).ennreal_ofReal
      have hprod_eq (y : E) : ENNReal.ofReal (|f y - f x| * (‖x - y‖ + t) ^ (-(n + 1))) =
          u y * v y := by
        dsimp only [u, v]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
        congr 1
        rw [abs_sub_comm (f y) (f x), mul_left_comm, ← Real.rpow_add (by positivity)]
        congr 2; ring
      have hu_sq (y : E) : u y ^ 2 = ENNReal.ofReal ((‖x - y‖ + t) ^ (-(n + 1 - β))) := by
        dsimp only [u]
        rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) _)]
        congr 1
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      have hv_sq (y : E) : v y ^ 2 =
          ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β))) := by
        dsimp only [v]
        rw [← ENNReal.ofReal_pow (by positivity)]
        congr 1
        rw [mul_pow, ← Real.rpow_natCast ((‖x - y‖ + t) ^ (-(n + 1 + β) / 2)) 2,
          ← Real.rpow_mul (by positivity)]
        congr 2; push_cast; ring
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball x₀ (2 * r)))
        Real.HolderConjugate.two_two hu_m hv_m
      have hsq := pow_le_pow_left hholder 2
      rw [mul_pow, ennrpow_half_sq_qu, ennrpow_half_sq_qu] at hsq
      simp_rw [ENNReal.rpow_two] at hsq
      simp_rw [hprod_eq, ← hu_sq, ← hv_sq]
      exact hsq
    have hwt_le : ∫⁻ y in ball x₀ (2 * r), ENNReal.ofReal ((‖x - y‖ + t) ^ (-(n + 1 - β))) ≤
        ENNReal.ofReal ((I_β + 1) * t ^ (-(1 - β))) := by
      have hint_t : Integrable (fun w : E ↦ (‖w‖ + t) ^ (-(n + 1 - β))) volume := by
        have hrew : (fun w : E ↦ (‖w‖ + t) ^ (-(n + 1 - β))) =
            fun w ↦ t ^ (-(n + 1 - β)) * (‖t⁻¹ • w‖ + 1) ^ (-(n + 1 - β)) := by
          ext w
          rw [show ‖w‖ + t = t * (‖t⁻¹ • w‖ + 1) by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]; field_simp,
            Real.mul_rpow ht.le (by positivity)]
        rw [hrew]; exact (hint_Sβ.comp_smul (inv_ne_zero ht.ne')).const_mul _
      calc ∫⁻ y in ball x₀ (2 * r), ENNReal.ofReal ((‖x - y‖ + t) ^ (-(n + 1 - β)))
        _ ≤ ∫⁻ y : E, ENNReal.ofReal ((‖x - y‖ + t) ^ (-(n + 1 - β))) :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ w : E, ENNReal.ofReal ((‖w‖ + t) ^ (-(n + 1 - β))) :=
            lintegral_sub_left_eq_self
              (fun w : E ↦ ENNReal.ofReal ((‖w‖ + t) ^ (-(n + 1 - β)))) x
        _ = ENNReal.ofReal (∫ w : E, (‖w‖ + t) ^ (-(n + 1 - β))) :=
            (ofReal_integral_eq_lintegral_ofReal hint_t (.of_forall fun _ ↦
              Real.rpow_nonneg (by positivity) _)).symm
        _ = ENNReal.ofReal (t ^ (-(1 - β)) * I_β) := by rw [hscale_β]
        _ ≤ ENNReal.ofReal ((I_β + 1) * t ^ (-(1 - β))) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [Real.rpow_nonneg ht.le (-(1 - β))])
    rw [show ENNReal.ofReal (N₁ ^ 2) = ENNReal.ofReal (C_d ^ 2) *
        (∫⁻ y in ball x₀ (2 * r), ENNReal.ofReal (|f y - f x| * (‖x - y‖ + t) ^ (-(n + 1)))) ^ 2 by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_near (.of_forall fun _ ↦ by positivity),
        ← ENNReal.ofReal_pow (setIntegral_nonneg measurableSet_ball fun _ _ ↦ by positivity),
        ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]]
    calc ENNReal.ofReal (C_d ^ 2) *
          (∫⁻ y in ball x₀ (2 * r),
            ENNReal.ofReal (|f y - f x| * (‖x - y‖ + t) ^ (-(n + 1)))) ^ 2
      _ ≤ ENNReal.ofReal (C_d ^ 2) *
            (ENNReal.ofReal ((I_β + 1) * t ^ (-(1 - β))) *
              ∫⁻ y in ball x₀ (2 * r),
                ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β)))) :=
          mul_le_mul_right (hcs_lint.trans (mul_le_mul_left hwt_le _)) _
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg C_d)]; congr 2; ring
  have hsq3 : ‖∫ y : E, (f y - f x) • fderiv ℝ
      (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
        (WithLp.toLp 2 (x - y, t))‖ ^ 2 ≤ 3 * N₁ ^ 2 + 3 * N₂ ^ 2 + 3 * N₃ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hN_le 2
    nlinarith [sq_nonneg (N₁ - N₂), sq_nonneg (N₂ - N₃), sq_nonneg (N₃ - N₁)]
  calc ENNReal.ofReal (‖∫ y : E, (f y - f x) • fderiv ℝ
        (toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w))
          (WithLp.toLp 2 (x - y, t))‖ ^ 2)
    _ ≤ ENNReal.ofReal (3 * N₁ ^ 2 + 3 * N₂ ^ 2 + 3 * N₃ ^ 2) := ENNReal.ofReal_le_ofReal hsq3
    _ = ENNReal.ofReal 3 * ENNReal.ofReal (N₁ ^ 2) + ENNReal.ofReal (3 * N₂ ^ 2) +
          ENNReal.ofReal (3 * N₃ ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num)]
    _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (C_d ^ 2 * (I_β + 1) * t ^ (-(1 - β))) *
          ∫⁻ y in ball x₀ (2 * r),
            ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β)))) +
          ENNReal.ofReal (3 * N₂ ^ 2) + ENNReal.ofReal (3 * N₃ ^ 2) := by
        gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        · congr 1
          congr 1
          congr 1; ring
        · congr 1; dsimp [N₃]; rw [mul_pow, sq_abs]; ring

/-- **Forward Gagliardo–Poisson Carleson bound for `Q_β`**
( (i)): for `[Nontrivial E]` and `β ∈ (0, 1)`, there exists
`C > 0` depending only on `E` and `β` such that every `f ∈ Q_β(E)` satisfies
`scaledHarmonicCarlesonSeminorm (-β) (poissonExtension f) ≤ ENNReal.ofReal C * qSpaceSeminorm β f`.
-/
theorem scaledHarmonicCarlesonSeminorm_poissonExtension_le_qSpaceSeminorm [Nontrivial E]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E → ℝ}, MemQSpace β f →
      scaledHarmonicCarlesonSeminorm (-β) (poissonExtension f) ≤
        ENNReal.ofReal C * qSpaceSeminorm β f := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set om : ℝ := volume.real (ball (0 : E) 1)
  have hom : 0 < om := ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne'
    measure_ball_lt_top.ne
  have h2β : 0 < 2 - 2 * β := by linarith
  obtain ⟨C_d, hC_d, hbd_d⟩ := exists_norm_fderiv_poissonKernel_le (E := E)
  obtain ⟨C_t, hC_t, hbd_t⟩ := setIntegral_exterior_bmo_tail (E := E)
  obtain ⟨K_ext, hK_ext, hext_int⟩ := setIntegral_exterior_rpow_neg (E := E)
  obtain ⟨K_t, hK_t, htime_int⟩ := lintegral_time_kernel_split hβ0 hβ1
    (Nat.cast_nonneg (α := ℝ) (finrank ℝ E))
  have hint_Sβ : Integrable (fun w : E ↦ (‖w‖ + 1) ^ (-(n + 1 - β))) volume := by
    have hjp : Integrable (fun w : E ↦ (1 + ‖w‖ ^ 2) ^ (-(n + 1 - β) / 2)) volume := by
      simpa only [one_pow] using TauCeti.integrable_rpow_neg_sq_add_norm_sq (volume : Measure E)
        one_ne_zero (show n < n + 1 - β by linarith)
    refine hjp.mono' ((continuous_norm.add continuous_const).rpow_const fun w ↦
      Or.inl (show (0 : ℝ) < ‖w‖ + 1 by positivity).ne').aestronglyMeasurable
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      show (‖w‖ + 1) ^ (-(n + 1 - β)) = ((‖w‖ + 1) ^ 2) ^ (-(n + 1 - β) / 2) by
        rw [← Real.rpow_natCast (‖w‖ + 1) 2, ← Real.rpow_mul (by positivity)]; congr 1; ring]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [norm_nonneg w])
      (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])
  set I_β : ℝ := ∫ w : E, (‖w‖ + 1) ^ (-(n + 1 - β))
  have hI_β : 0 ≤ I_β := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  set C_bmo : ℝ := Real.sqrt ((2 : ℝ) ^ (n + 2 * β) / (2 * om))
  have hC_bmo : 0 ≤ C_bmo := Real.sqrt_nonneg _
  set C_near : ℝ := 3 * C_d ^ 2 * (I_β + 1) * K_t * 2 ^ (n - 2 * β)
  have hC_near : 0 ≤ C_near := by positivity
  set C_far1 : ℝ := 3 * om / (2 - 2 * β) * (C_d * 2 ^ (n + 1) * C_t * C_bmo) ^ 2
  have hC_far1 : 0 ≤ C_far1 := by positivity
  set C_far2 : ℝ := 3 / (2 - 2 * β) * (C_d * 2 ^ (n + 1) * K_ext) ^ 2 * 2 ^ n * C_bmo ^ 2
  have hC_far2 : 0 ≤ C_far2 := by positivity
  set C_sq : ℝ := C_near + C_far1 + C_far2 + 1
  have hC_sq : 0 < C_sq := by positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_pos.mpr hC_sq, fun {f} hf ↦ ?_⟩
  have hf_bmo : MemSquareCampanato 0 f := hf.memSquareCampanato_zero hβ0.le
  have hf_tail := integrable_one_add_norm_rpow_mul_abs_of_memSquareCampanato zero_lt_one hf_bmo
  set Q : ℝ := (qSpaceSeminorm β f).toReal
  have hQ_eq : qSpaceSeminorm β f = ENNReal.ofReal Q := (ENNReal.ofReal_toReal hf.2.ne).symm
  have hBMO_le : (squareCampanatoSeminorm 0 f).toReal ≤ C_bmo * Q := by
    have h1 := squareCampanatoSeminorm_zero_le_qSpaceSeminorm hβ0.le hf.1
    rw [hQ_eq, ← ENNReal.ofReal_mul hC_bmo, ← ENNReal.ofReal_toReal hf_bmo.2.ne] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  suffices hsq : scaledHarmonicCarlesonSeminorm (-β) (poissonExtension f) ^ 2 ≤
      ENNReal.ofReal C_sq * qSpaceSeminorm β f ^ 2 by
    have h := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
    rwa [ennrpow_sq_half_qu, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ennrpow_sq_half_qu,
      ofReal_rpow_half_eq_sqrt_qu hC_sq.le] at h
  rw [scaledHarmonicCarlesonSeminorm_sq_le_iff]
  intro x₀ r hr
  set c2B : ℝ := ⨍ z in ball x₀ (2 * r), f z
  have h2B_sq : ∫⁻ x in ball x₀ (2 * r), ENNReal.ofReal ((f x - c2B) ^ 2) ≤
      ENNReal.ofReal ((2 * r) ^ n * (C_bmo * Q) ^ 2) := by
    have hle := le_squareCampanatoSeminorm_sq_ball (α := 0) (f := f) x₀ (by positivity : 0 < 2 * r)
    have hinv : ENNReal.ofReal ((2 * r) ^ n) *
        ENNReal.ofReal ((2 * r) ^ (-(n + 2 * (0 : ℝ)))) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_add (by positivity), show n + -(n + 2 * (0 : ℝ)) = 0 by ring,
        Real.rpow_zero, ENNReal.ofReal_one]
    have henorm : ∀ y : E, ENNReal.ofReal ((f y - c2B) ^ 2) = ‖f y - c2B‖ₑ ^ (2 : ℝ) := fun y ↦ by
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    calc ∫⁻ x in ball x₀ (2 * r), ENNReal.ofReal ((f x - c2B) ^ 2)
      _ = ENNReal.ofReal ((2 * r) ^ n) *
            (ENNReal.ofReal ((2 * r) ^ (-(n + 2 * (0 : ℝ)))) *
              ∫⁻ y in ball x₀ (2 * r), ‖f y - c2B‖ₑ ^ (2 : ℝ)) := by
          simp_rw [← henorm]; rw [← mul_assoc, hinv, one_mul]
      _ ≤ ENNReal.ofReal ((2 * r) ^ n) * squareCampanatoSeminorm 0 f ^ 2 :=
          mul_le_mul_right hle _
      _ ≤ ENNReal.ofReal ((2 * r) ^ n * (C_bmo * Q) ^ 2) := by
          rw [← ENNReal.ofReal_toReal hf_bmo.2.ne, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ ENNReal.toReal_nonneg hBMO_le 2)
            (Real.rpow_nonneg (by positivity) _))
  have hpt_grad (x : E) (hx : x ∈ ball x₀ r) {t : ℝ} (ht : 0 < t) :
      ENNReal.ofReal (totalGradNormSq (poissonExtension f) x t) ≤
        ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * t ^ (-(1 - β))) *
          (∫⁻ y in ball x₀ (2 * r),
            ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β)))) +
        ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * C_t * C_bmo * r⁻¹ * Q) ^ 2) +
        ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * K_ext * r⁻¹) ^ 2 * (f x - c2B) ^ 2) :=
    grad_sq_pointwise_bound_of_memQSpace hC_d hC_t hbd_d hbd_t hext_int
      hint_Sβ rfl hf hf_bmo hf_tail hBMO_le x₀ hr hx ht
  -- Step 2: Multiply by `t^{1 - 2β}` and integrate over `x ∈ ball x₀ r`, `t ∈ Ioo 0 r`.
  have ht_int_12 : ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (1 - 2 * β)) =
      ENNReal.ofReal (r ^ (2 - 2 * β) / (2 - 2 * β)) := by
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ (1 - 2 * β)) (Ioo 0 r) volume := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.rpow_nonneg ht.1.le _),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith : 1 - 2 * β + 1 ≠ 0), sub_zero]
    congr 1; ring_nf
  have hvol_B : volume (ball x₀ r) = ENNReal.ofReal (r ^ n * om) := by
    rw [Measure.addHaar_ball_of_pos volume x₀ hr, ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_natCast r]
    congr 1
    dsimp only [om]
    rw [measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hpiece1 : ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * t ^ (-β)) *
          (∫⁻ y in ball x₀ (2 * r),
            ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β)))) ≤
      ENNReal.ofReal (C_near * r ^ (n - 2 * β)) * qSpaceSeminorm β f ^ 2 := by
    have hinner_x (x : E) : ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * t ^ (-β)) *
            (∫⁻ y in ball x₀ (2 * r),
              ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β)))) ≤
        ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * K_t) *
          ∫⁻ y in ball x₀ (2 * r), ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β))) := by
      have hmeas_ty : AEMeasurable (fun p : ℝ × E ↦
          ENNReal.ofReal (p.1 ^ (-β) *
            (|f x - f p.2| ^ 2 * (‖x - p.2‖ + p.1) ^ (-(n + 1 + β)))))
          ((volume.restrict (Ioo (0 : ℝ) r)).prod (volume.restrict (ball x₀ (2 * r)))) := by
        have hm1 : AEMeasurable (fun p : ℝ × E ↦ p.1 ^ (-β))
            ((volume.restrict (Ioo (0 : ℝ) r)).prod (volume.restrict (ball x₀ (2 * r)))) :=
          (measurable_fst.pow_const (-β)).aemeasurable
        have hm2 : AEMeasurable (fun p : ℝ × E ↦ |f x - f p.2| ^ 2)
            ((volume.restrict (Ioo (0 : ℝ) r)).prod (volume.restrict (ball x₀ (2 * r)))) :=
          ((aestronglyMeasurable_const.sub hf.1.aestronglyMeasurable.restrict).norm.pow 2
            |>.comp_snd).aemeasurable
        have hm3 : AEMeasurable (fun p : ℝ × E ↦ (‖x - p.2‖ + p.1) ^ (-(n + 1 + β)))
            ((volume.restrict (Ioo (0 : ℝ) r)).prod (volume.restrict (ball x₀ (2 * r)))) :=
          ((((continuous_const.sub continuous_snd).norm.add continuous_fst).measurable).pow_const
            _).aemeasurable
        exact (hm1.mul (hm2.mul hm3)).ennreal_ofReal
      have hfactor : ∫⁻ t in Ioo (0 : ℝ) r,
            ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * t ^ (-β)) *
              (∫⁻ y in ball x₀ (2 * r),
                ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β)))) =
          ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1)) *
            ∫⁻ t in Ioo (0 : ℝ) r, ∫⁻ y in ball x₀ (2 * r),
              ENNReal.ofReal (t ^ (-β) * (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β)))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
        congr 1
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
      rw [hfactor, lintegral_lintegral_swap hmeas_ty,
        show ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * K_t) =
            ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1)) * ENNReal.ofReal K_t by
          rw [ENNReal.ofReal_mul (by positivity)],
        mul_assoc (ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1)))]
      refine mul_le_mul_right ?_ _
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_ball fun y _ ↦ ?_
      by_cases hyx : y = x
      · simp [hyx]
      · have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
        have hswap : ∫⁻ t in Ioo (0 : ℝ) r,
              ENNReal.ofReal (t ^ (-β) * (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β)))) ≤
            ENNReal.ofReal (|f x - f y| ^ 2) *
              ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-β) * (‖x - y‖ + t) ^ (-(n + 1 + β))) := by
          calc ∫⁻ t in Ioo (0 : ℝ) r,
                ENNReal.ofReal (t ^ (-β) * (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β))))
            _ = ENNReal.ofReal (|f x - f y| ^ 2) *
                  ∫⁻ t in Ioo (0 : ℝ) r,
                    ENNReal.ofReal (t ^ (-β) * (‖x - y‖ + t) ^ (-(n + 1 + β))) := by
                rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
                rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
            _ ≤ _ := mul_le_mul_right (lintegral_mono_set Ioo_subset_Ioi_self) _
        refine hswap.trans ((mul_le_mul_right (htime_int hd) _).trans_eq ?_)
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hK_t.le]
        congr 1; ring
    calc ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
            ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * t ^ (-β)) *
              (∫⁻ y in ball x₀ (2 * r),
                ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β))))
      _ ≤ ∫⁻ x in ball x₀ r, ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * K_t) *
            ∫⁻ y in ball x₀ (2 * r),
              ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β))) :=
          setLIntegral_mono' measurableSet_ball fun x _ ↦ hinner_x x
      _ = ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * K_t) *
            ∫⁻ x in ball x₀ r, ∫⁻ y in ball x₀ (2 * r),
              ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * K_t) *
            ∫⁻ x in ball x₀ (2 * r), ∫⁻ y in ball x₀ (2 * r),
              ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β))) :=
          mul_le_mul_right (lintegral_mono_set (ball_subset_ball (by linarith))) _
      _ ≤ ENNReal.ofReal (C_near * r ^ (n - 2 * β)) * qSpaceSeminorm β f ^ 2 := by
          have h2r_inv : ENNReal.ofReal ((2 * r) ^ (n - 2 * β)) *
              ENNReal.ofReal ((2 * r) ^ (2 * β - n)) = 1 := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
              ← Real.rpow_add (by positivity), show n - 2 * β + (2 * β - n) = 0 by ring,
              Real.rpow_zero, ENNReal.ofReal_one]
          calc ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * K_t) *
                ∫⁻ x in ball x₀ (2 * r), ∫⁻ y in ball x₀ (2 * r),
                  ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β)))
            _ = ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * K_t) *
                  ENNReal.ofReal ((2 * r) ^ (n - 2 * β)) *
                  (ENNReal.ofReal ((2 * r) ^ (2 * β - n)) *
                    ∫⁻ x in ball x₀ (2 * r), ∫⁻ y in ball x₀ (2 * r),
                      ENNReal.ofReal (|f x - f y| ^ 2 * ‖x - y‖ ^ (-(n + 2 * β)))) := by
                symm
                rw [mul_assoc (ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * K_t)),
                  ← mul_assoc (ENNReal.ofReal ((2 * r) ^ (n - 2 * β))), h2r_inv, one_mul]
            _ ≤ ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * K_t) *
                  ENNReal.ofReal ((2 * r) ^ (n - 2 * β)) * qSpaceSeminorm β f ^ 2 :=
                mul_le_mul_right (le_qSpaceSeminorm_sq x₀ (by positivity)) _
            _ = _ := by
                rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow zero_le_two hr.le]
                congr 2; dsimp [C_near]; ring
  have hpiece2 : ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * C_t * C_bmo * r⁻¹ * Q) ^ 2 * t ^ (1 - 2 * β)) =
      ENNReal.ofReal (C_far1 * r ^ (n - 2 * β)) * qSpaceSeminorm β f ^ 2 := by
    have hinner : ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * C_t * C_bmo * r⁻¹ * Q) ^ 2 * t ^ (1 - 2 * β)) =
        ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * C_t * C_bmo * r⁻¹ * Q) ^ 2 *
          (r ^ (2 - 2 * β) / (2 - 2 * β))) := by
      simp_rw [ENNReal.ofReal_mul
        (by positivity : 0 ≤ 3 * (C_d * 2 ^ (n + 1) * C_t * C_bmo * r⁻¹ * Q) ^ 2)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ht_int_12,
        ← ENNReal.ofReal_mul (by positivity)]
    simp_rw [hinner]
    rw [setLIntegral_const, hvol_B, ← ENNReal.ofReal_mul (by positivity),
      hQ_eq, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hrp : r⁻¹ ^ 2 * r ^ (2 - 2 * β) * r ^ n = r ^ (n - 2 * β) := by
      rw [inv_pow, ← Real.rpow_natCast r 2, ← Real.rpow_neg hr.le, ← Real.rpow_add hr,
        ← Real.rpow_add hr]
      congr 1; push_cast; ring
    calc 3 * (C_d * 2 ^ (n + 1) * C_t * C_bmo * r⁻¹ * Q) ^ 2 * (r ^ (2 - 2 * β) / (2 - 2 * β)) *
          (r ^ n * om)
      _ = (3 * om / (2 - 2 * β) * (C_d * 2 ^ (n + 1) * C_t * C_bmo) ^ 2) *
            (r⁻¹ ^ 2 * r ^ (2 - 2 * β) * r ^ n) * Q ^ 2 := by ring
      _ = C_far1 * r ^ (n - 2 * β) * Q ^ 2 := by rw [hrp]
  have hpiece3 : ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * K_ext * r⁻¹) ^ 2 * (f x - c2B) ^ 2 *
          t ^ (1 - 2 * β)) ≤
      ENNReal.ofReal (C_far2 * r ^ (n - 2 * β)) * qSpaceSeminorm β f ^ 2 := by
    have hinner (x : E) : ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * K_ext * r⁻¹) ^ 2 * (f x - c2B) ^ 2 *
            t ^ (1 - 2 * β)) =
        ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * K_ext * r⁻¹) ^ 2 *
            (r ^ (2 - 2 * β) / (2 - 2 * β))) * ENNReal.ofReal ((f x - c2B) ^ 2) := by
      have hrew : (fun t : ℝ ↦ ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * K_ext * r⁻¹) ^ 2 *
            (f x - c2B) ^ 2 * t ^ (1 - 2 * β))) =
          fun t ↦ ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * K_ext * r⁻¹) ^ 2) *
            ENNReal.ofReal ((f x - c2B) ^ 2) * ENNReal.ofReal (t ^ (1 - 2 * β)) := by
        ext t
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      rw [hrew,
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
        ht_int_12, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hmono := (lintegral_mono_set (ball_subset_ball (by linarith : r ≤ 2 * r))).trans h2B_sq
    refine (mul_le_mul_right hmono _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), hQ_eq, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow zero_le_two hr.le]
    congr 1
    have hrp : r⁻¹ ^ 2 * r ^ (2 - 2 * β) * r ^ n = r ^ (n - 2 * β) := by
      rw [inv_pow, ← Real.rpow_natCast r 2, ← Real.rpow_neg hr.le, ← Real.rpow_add hr,
        ← Real.rpow_add hr]
      congr 1; push_cast; ring
    calc 3 * (C_d * 2 ^ (n + 1) * K_ext * r⁻¹) ^ 2 * (r ^ (2 - 2 * β) / (2 - 2 * β)) *
          (2 ^ n * r ^ n * (C_bmo * Q) ^ 2)
      _ = (3 / (2 - 2 * β) * (C_d * 2 ^ (n + 1) * K_ext) ^ 2 * 2 ^ n * C_bmo ^ 2) *
            (r⁻¹ ^ 2 * r ^ (2 - 2 * β) * r ^ n) * Q ^ 2 := by ring
      _ = C_far2 * r ^ (n - 2 * β) * Q ^ 2 := by rw [hrp]
  have hmeas_g1 (x : E) : AEMeasurable (fun t : ℝ ↦
      ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * t ^ (-β)) *
        ∫⁻ y in ball x₀ (2 * r),
          ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β))))
      (volume.restrict (Ioo (0 : ℝ) r)) := by
    have hm_t : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * t ^ (-β)))
        (volume.restrict (Ioo (0 : ℝ) r)) :=
      (measurable_const.mul (measurable_id.pow_const (-β))).ennreal_ofReal.aemeasurable
    have hm_ty : AEMeasurable (fun p : ℝ × E ↦
        ENNReal.ofReal (|f x - f p.2| ^ 2 * (‖x - p.2‖ + p.1) ^ (-(n + 1 + β))))
        ((volume.restrict (Ioo (0 : ℝ) r)).prod (volume.restrict (ball x₀ (2 * r)))) := by
      have hm2 : AEMeasurable (fun p : ℝ × E ↦ |f x - f p.2| ^ 2)
          ((volume.restrict (Ioo (0 : ℝ) r)).prod (volume.restrict (ball x₀ (2 * r)))) :=
        ((aestronglyMeasurable_const.sub hf.1.aestronglyMeasurable.restrict).norm.pow 2
          |>.comp_snd).aemeasurable
      have hm3 : AEMeasurable (fun p : ℝ × E ↦ (‖x - p.2‖ + p.1) ^ (-(n + 1 + β)))
          ((volume.restrict (Ioo (0 : ℝ) r)).prod (volume.restrict (ball x₀ (2 * r)))) :=
        ((((continuous_const.sub continuous_snd).norm.add continuous_fst).measurable).pow_const
          _).aemeasurable
      exact (hm2.mul hm3).ennreal_ofReal
    exact hm_t.mul hm_ty.lintegral_prod_right'
  have hmeas_g2 : AEMeasurable (fun t : ℝ ↦
      ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * C_t * C_bmo * r⁻¹ * Q) ^ 2 * t ^ (1 - 2 * β)))
      (volume.restrict (Ioo (0 : ℝ) r)) :=
    (measurable_const.mul (measurable_id.pow_const (1 - 2 * β))).ennreal_ofReal.aemeasurable
  have hmeas_x1 : AEMeasurable (fun x : E ↦ ∫⁻ t in Ioo (0 : ℝ) r,
      ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * t ^ (-β)) *
        ∫⁻ y in ball x₀ (2 * r),
          ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β))))
      (volume.restrict (ball x₀ r)) := by
    have hm_all : AEMeasurable (fun q : (E × ℝ) × E ↦
        ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * q.1.2 ^ (-β)) *
          ENNReal.ofReal (|f q.1.1 - f q.2| ^ 2 * (‖q.1.1 - q.2‖ + q.1.2) ^ (-(n + 1 + β))))
        (((volume.restrict (ball x₀ r)).prod (volume.restrict (Ioo (0 : ℝ) r))).prod
          (volume.restrict (ball x₀ (2 * r)))) := by
      have hm_t : AEMeasurable (fun q : (E × ℝ) × E ↦
            3 * C_d ^ 2 * (I_β + 1) * q.1.2 ^ (-β))
          (((volume.restrict (ball x₀ r)).prod (volume.restrict (Ioo (0 : ℝ) r))).prod
            (volume.restrict (ball x₀ (2 * r)))) :=
        (measurable_const.mul ((measurable_snd.comp measurable_fst).pow_const (-β))).aemeasurable
      have hm_fx : AEStronglyMeasurable (fun q : (E × ℝ) × E ↦ f q.1.1)
          (((volume.restrict (ball x₀ r)).prod (volume.restrict (Ioo (0 : ℝ) r))).prod
            (volume.restrict (ball x₀ (2 * r)))) :=
        hf.1.aestronglyMeasurable.restrict.comp_fst.comp_fst
      have hm_fy : AEStronglyMeasurable (fun q : (E × ℝ) × E ↦ f q.2)
          (((volume.restrict (ball x₀ r)).prod (volume.restrict (Ioo (0 : ℝ) r))).prod
            (volume.restrict (ball x₀ (2 * r)))) :=
        hf.1.aestronglyMeasurable.restrict.comp_snd
      have hm_ker : AEMeasurable (fun q : (E × ℝ) × E ↦
            (‖q.1.1 - q.2‖ + q.1.2) ^ (-(n + 1 + β)))
          (((volume.restrict (ball x₀ r)).prod (volume.restrict (Ioo (0 : ℝ) r))).prod
            (volume.restrict (ball x₀ (2 * r)))) :=
        ((((((continuous_fst.comp continuous_fst).sub continuous_snd).norm.add
          (continuous_snd.comp continuous_fst)).measurable).pow_const _)).aemeasurable
      exact hm_t.ennreal_ofReal.mul
        ((((hm_fx.sub hm_fy).norm.pow 2).aemeasurable).mul hm_ker).ennreal_ofReal
    have hm_int : AEMeasurable (fun p : E × ℝ ↦
        ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * p.2 ^ (-β)) *
          ∫⁻ y in ball x₀ (2 * r),
            ENNReal.ofReal (|f p.1 - f y| ^ 2 * (‖p.1 - y‖ + p.2) ^ (-(n + 1 + β))))
        ((volume.restrict (ball x₀ r)).prod (volume.restrict (Ioo (0 : ℝ) r))) :=
      hm_all.lintegral_prod_right'.congr (.of_forall fun p ↦ by
        dsimp only
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    exact hm_int.lintegral_prod_right'
  have hmeas_x2 : AEMeasurable (fun _ : E ↦ ∫⁻ t in Ioo (0 : ℝ) r,
      ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * C_t * C_bmo * r⁻¹ * Q) ^ 2 * t ^ (1 - 2 * β)))
      (volume.restrict (ball x₀ r)) := aemeasurable_const
  have hbox_le : ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (totalGradNormSq (poissonExtension f) x t * t ^ (1 + 2 * (-β))) ≤
      ENNReal.ofReal (C_sq * r ^ (n - 2 * β)) * qSpaceSeminorm β f ^ 2 := by
    have hstep_x (x : E) (hx : x ∈ ball x₀ r) :
        ∫⁻ t in Ioo (0 : ℝ) r,
            ENNReal.ofReal (totalGradNormSq (poissonExtension f) x t * t ^ (1 + 2 * (-β))) ≤
          (∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * t ^ (-β)) *
            ∫⁻ y in ball x₀ (2 * r),
              ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β)))) +
          (∫⁻ t in Ioo (0 : ℝ) r,
            ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * C_t * C_bmo * r⁻¹ * Q) ^ 2 *
              t ^ (1 - 2 * β))) +
          (∫⁻ t in Ioo (0 : ℝ) r,
            ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * K_ext * r⁻¹) ^ 2 * (f x - c2B) ^ 2 *
              t ^ (1 - 2 * β))) := by
      have hpt_t (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) r) :
          ENNReal.ofReal (totalGradNormSq (poissonExtension f) x t * t ^ (1 + 2 * (-β))) ≤
            ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * t ^ (-β)) *
              (∫⁻ y in ball x₀ (2 * r),
                ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β)))) +
            ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * C_t * C_bmo * r⁻¹ * Q) ^ 2 *
              t ^ (1 - 2 * β)) +
            ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * K_ext * r⁻¹) ^ 2 * (f x - c2B) ^ 2 *
              t ^ (1 - 2 * β)) := by
        rw [show 1 + 2 * (-β) = 1 - 2 * β by ring,
          ENNReal.ofReal_mul (totalGradNormSq_nonneg _ _ _)]
        refine (mul_le_mul_left (hpt_grad x hx ht.1) _).trans_eq ?_
        have ht_nn : 0 ≤ t ^ (-(1 - β)) := Real.rpow_nonneg ht.1.le _
        rw [add_mul, add_mul, mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 4
        have htp : t ^ (-(1 - β)) * t ^ (1 - 2 * β) = t ^ (-β) := by
          rw [← Real.rpow_add ht.1]; congr 1; ring
        calc 3 * C_d ^ 2 * (I_β + 1) * t ^ (-(1 - β)) * t ^ (1 - 2 * β)
          _ = 3 * C_d ^ 2 * (I_β + 1) * (t ^ (-(1 - β)) * t ^ (1 - 2 * β)) := by ring
          _ = _ := by rw [htp]
      calc ∫⁻ t in Ioo (0 : ℝ) r,
              ENNReal.ofReal (totalGradNormSq (poissonExtension f) x t * t ^ (1 + 2 * (-β)))
        _ ≤ ∫⁻ t in Ioo (0 : ℝ) r,
              (ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * t ^ (-β)) *
                (∫⁻ y in ball x₀ (2 * r),
                  ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β)))) +
              ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * C_t * C_bmo * r⁻¹ * Q) ^ 2 *
                t ^ (1 - 2 * β)) +
              ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * K_ext * r⁻¹) ^ 2 * (f x - c2B) ^ 2 *
                t ^ (1 - 2 * β))) := setLIntegral_mono' measurableSet_Ioo hpt_t
        _ = _ := by
            rw [lintegral_add_left' (f := fun t ↦
              ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * t ^ (-β)) *
                (∫⁻ y in ball x₀ (2 * r),
                  ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β)))) +
              ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * C_t * C_bmo * r⁻¹ * Q) ^ 2 *
                t ^ (1 - 2 * β))) ((hmeas_g1 x).add hmeas_g2),
              lintegral_add_left' (hmeas_g1 x)]
    calc ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
            ENNReal.ofReal (totalGradNormSq (poissonExtension f) x t * t ^ (1 + 2 * (-β)))
      _ ≤ ∫⁻ x in ball x₀ r,
            ((∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * t ^ (-β)) *
              ∫⁻ y in ball x₀ (2 * r),
                ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β)))) +
            (∫⁻ t in Ioo (0 : ℝ) r,
              ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * C_t * C_bmo * r⁻¹ * Q) ^ 2 *
                t ^ (1 - 2 * β))) +
            (∫⁻ t in Ioo (0 : ℝ) r,
              ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * K_ext * r⁻¹) ^ 2 * (f x - c2B) ^ 2 *
                t ^ (1 - 2 * β)))) := setLIntegral_mono' measurableSet_ball hstep_x
      _ = (∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
            ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * t ^ (-β)) *
              ∫⁻ y in ball x₀ (2 * r),
                ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β)))) +
          (∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
            ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * C_t * C_bmo * r⁻¹ * Q) ^ 2 *
              t ^ (1 - 2 * β))) +
          (∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
            ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * K_ext * r⁻¹) ^ 2 * (f x - c2B) ^ 2 *
              t ^ (1 - 2 * β))) := by
          rw [lintegral_add_left' (f := fun x ↦
            (∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (3 * C_d ^ 2 * (I_β + 1) * t ^ (-β)) *
              ∫⁻ y in ball x₀ (2 * r),
                ENNReal.ofReal (|f x - f y| ^ 2 * (‖x - y‖ + t) ^ (-(n + 1 + β)))) +
            (∫⁻ t in Ioo (0 : ℝ) r,
              ENNReal.ofReal (3 * (C_d * 2 ^ (n + 1) * C_t * C_bmo * r⁻¹ * Q) ^ 2 *
                t ^ (1 - 2 * β)))) (hmeas_x1.add hmeas_x2),
            lintegral_add_left' hmeas_x1]
      _ ≤ ENNReal.ofReal (C_near * r ^ (n - 2 * β)) * qSpaceSeminorm β f ^ 2 +
          ENNReal.ofReal (C_far1 * r ^ (n - 2 * β)) * qSpaceSeminorm β f ^ 2 +
          ENNReal.ofReal (C_far2 * r ^ (n - 2 * β)) * qSpaceSeminorm β f ^ 2 := by
          rw [hpiece2]; exact add_le_add (add_le_add hpiece1 le_rfl) hpiece3
      _ ≤ ENNReal.ofReal (C_sq * r ^ (n - 2 * β)) * qSpaceSeminorm β f ^ 2 := by
          have hr_nn : 0 ≤ r ^ (n - 2 * β) := Real.rpow_nonneg hr.le _
          rw [← add_mul, ← add_mul,
            ← ENNReal.ofReal_add (mul_nonneg hC_near hr_nn) (mul_nonneg hC_far1 hr_nn),
            ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hC_near hr_nn) (mul_nonneg hC_far1 hr_nn))
              (mul_nonneg hC_far2 hr_nn)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          dsimp [C_sq]; nlinarith
  calc ENNReal.ofReal (r ^ (-(2 * (-β) + n))) *
        ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (totalGradNormSq (poissonExtension f) x t * t ^ (1 + 2 * (-β)))
    _ ≤ ENNReal.ofReal (r ^ (-(2 * (-β) + n))) *
          (ENNReal.ofReal (C_sq * r ^ (n - 2 * β)) * qSpaceSeminorm β f ^ 2) :=
        mul_le_mul_right hbox_le _
    _ = ENNReal.ofReal C_sq * qSpaceSeminorm β f ^ 2 := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
        congr 2
        have hrp : r ^ (-(2 * (-β) + n)) * r ^ (n - 2 * β) = 1 := by
          rw [← Real.rpow_add hr, show -(2 * (-β) + n) + (n - 2 * β) = 0 by ring, Real.rpow_zero]
        calc r ^ (-(2 * (-β) + n)) * (C_sq * r ^ (n - 2 * β))
          _ = C_sq * (r ^ (-(2 * (-β) + n)) * r ^ (n - 2 * β)) := by ring
          _ = C_sq := by rw [hrp, mul_one]

end ForwardQSpaceCarleson

end MeasureTheory
