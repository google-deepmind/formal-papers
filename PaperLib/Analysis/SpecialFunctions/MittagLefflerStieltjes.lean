module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import PaperLib.Analysis.LaplaceTransform.Quadrant.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Monotonicity and Stieltjes Spectral Representation of Real Mittag-Leffler Functions

Establishes monotonicity and the positive-axis Stieltjes spectral integral representation for real
Mittag-Leffler functions on $[0, \infty)$:

1. **Monotonicity on $[0, \infty)$** (`Real.mittagLeffler_strictMonoOn`, `Real.mittagLeffler_mono`,
   `Real.mittagLefflerOne_strictMonoOn`, `Real.mittagLefflerOne_mono`): strict monotonicity and
   monotonicity of `Real.mittagLeffler α β` and `Real.mittagLefflerOne α` for $\alpha, \beta > 0$.
2. **Stieltjes spectral kernel** (`Real.mittagLefflerSpectralKernel`): nonnegativity, measurability,
   global $L^1(0, \infty)$ integrability, and exponential-damped integrability for
   $\beta \in (0, 1)$.
3. **Stieltjes spectral representation and derivative formula**
   (`Real.mittagLefflerOne_rpow_eq_exp_sub_integral`, `Real.deriv_mittagLefflerOne_rpow_stieltjes`):
   for $\beta \in (0, 1)$ and $t \ge 0$,
   $$E_{\beta, 1}(t^\beta) = \frac{1}{\beta} e^t -
     \int_0^\infty e^{-t r} K_\beta^+(r)\,dr,$$
   proved via log-polar Cauchy--Goursat integration, Fubini's theorem, and Lerch's Laplace
   uniqueness theorem, together with parametric differentiation of $E_{\beta, 1}(\mu z^\beta)$ for
   $\mu, z > 0$.

## Main declarations

- `Real.mittagLeffler_strictMonoOn`, `Real.mittagLeffler_mono`,
  `Real.mittagLefflerOne_strictMonoOn`, `Real.mittagLefflerOne_mono`.
- `Real.mittagLefflerSpectralKernel`, `Real.mittagLefflerSpectralKernel_def`,
  `Real.mittagLefflerSpectralKernel_nonneg`, `Real.measurable_mittagLefflerSpectralKernel`,
  `Real.integrableOn_mittagLefflerSpectralKernel`,
  `Real.integrableOn_exp_neg_mul_mittagLefflerSpectralKernel`.
- `Real.mittagLefflerOne_rpow_eq_exp_sub_integral`,
  `Real.deriv_mittagLefflerOne_rpow_stieltjes`, `Real.mittagLefflerStieltjes_half_witness`.

## Formalization Notes

None.

## References

* Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo Wang, *Some new numerical schemes for delay
  sub-diffusion equations via the idea of symmetry*, arXiv:2609.33406 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Real

/-! ### 1. Monotonicity of Real Mittag-Leffler Functions on `[0, ∞)` -/

/-- Strict monotonicity of `Real.mittagLeffler α β` on `[0, ∞)` for `0 < α` and `0 < β`. -/
theorem mittagLeffler_strictMonoOn {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (mittagLeffler α β) (Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := mem_Ici.mp hx
  have hx_sum := hasSum_mittagLeffler hα β x
  have hy_sum := hasSum_mittagLeffler hα β y
  rw [← hx_sum.tsum_eq, ← hy_sum.tsum_eq]
  refine hx_sum.summable.tsum_lt_tsum (i := 1) (fun n ↦ ?_) ?_ hy_sum.summable
  · have hG : 0 < Real.Gamma (α * (n : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hxy.le n) hG.le
  · have hG : 0 < Real.Gamma (α * ((1 : ℕ) : ℝ) + β) := Real.Gamma_pos_of_pos (by positivity)
    simpa only [pow_one] using div_lt_div_of_pos_right hxy hG

/-- Monotonicity of `Real.mittagLeffler α β` on `[0, ∞)` for `0 < α` and `0 < β`. -/
theorem mittagLeffler_mono {α β x y : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 ≤ x) (hxy : x ≤ y) :
    mittagLeffler α β x ≤ mittagLeffler α β y :=
  (mittagLeffler_strictMonoOn hα hβ).monotoneOn (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hxy)) hxy

/-- Strict monotonicity of `Real.mittagLefflerOne α` on `[0, ∞)` for `0 < α`. -/
theorem mittagLefflerOne_strictMonoOn {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (mittagLefflerOne α) (Ici 0) :=
  mittagLeffler_strictMonoOn hα zero_lt_one

/-- Monotonicity of `Real.mittagLefflerOne α` on `[0, ∞)` for `0 < α`. -/
theorem mittagLefflerOne_mono {α x y : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (hxy : x ≤ y) :
    mittagLefflerOne α x ≤ mittagLefflerOne α y :=
  mittagLeffler_mono hα zero_lt_one hx hxy

/-! ### 2. Stieltjes Spectral Kernel and Positive-Axis Representation for `E_{β,1}(t^β)` -/

section PositiveStieltjes

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(a * u))) (Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine (((integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_exp_neg_Ioi 0)).comp_mul_left' ha.ne').congr (ae_of_all _ fun u ↦ ?_)
  by_cases hu : 0 < u
  · simp [hu, mul_pos ha hu]
  · have hau : ¬ 0 < a * u := fun h ↦ hu ((mul_pos_iff_of_pos_left ha).mp h)
    simp [hu, hau]

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(a * u)) = a⁻¹ := by
  have h := MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x)) 0 ha
  simpa only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] using h

private lemma eq_of_continuousOn_Ioi_of_ae_eq {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (hae : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g) {t : ℝ} (ht : 0 < t) :
    f t = g t := by
  by_contra hne
  have hopen : IsOpen (Ioi (0 : ℝ) ∩ {x : ℝ | f x ≠ g x}) := by
    have hsub : {x : ℝ | f x ≠ g x} = (fun x ↦ f x - g x) ⁻¹' {0}ᶜ := by
      ext x; simp [sub_eq_zero]
    rw [hsub]
    exact (hf.sub hg).isOpen_inter_preimage isOpen_Ioi isClosed_singleton.isOpen_compl
  have hpos : 0 < volume (Ioi (0 : ℝ) ∩ {x : ℝ | f x ≠ g x}) :=
    hopen.measure_pos volume ⟨t, ht, hne⟩
  have hnull : volume (Ioi (0 : ℝ) ∩ {x : ℝ | f x ≠ g x}) = 0 := by
    rw [inter_comm, ← Measure.restrict_apply' measurableSet_Ioi]; exact ae_iff.mp hae
  exact hpos.ne' hnull

private lemma one_sub_cos_pi_mul_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < 1 - Real.cos (π * β) := by
  have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩ (by positivity : (0 : ℝ) < π * β)
  rw [Real.cos_zero] at hlt; linarith

private lemma sin_pi_mul_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) : 0 < Real.sin (π * β) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

private lemma posBranchDenom_ge_rpow {β r : ℝ} (hr : 0 < r) :
    (1 - Real.cos (π * β)) / 2 * (r ^ β + 1) ^ 2 ≤
      r ^ (2 * β) - 2 * r ^ β * Real.cos (π * β) + 1 := by
  have hsq : 0 ≤ (1 + Real.cos (π * β)) / 2 * (r ^ β - 1) ^ 2 :=
    mul_nonneg (div_nonneg (by linarith [Real.neg_one_le_cos (π * β)]) zero_le_two) (sq_nonneg _)
  have h2 : r ^ (2 * β) = (r ^ β) ^ 2 := by
    rw [← Real.rpow_natCast (r ^ β), ← Real.rpow_mul hr.le]; congr 1; ring
  linarith [show r ^ (2 * β) - 2 * r ^ β * Real.cos (π * β) + 1 =
      (1 - Real.cos (π * β)) / 2 * (r ^ β + 1) ^ 2 +
        (1 + Real.cos (π * β)) / 2 * (r ^ β - 1) ^ 2 by rw [h2]; ring]

private lemma posBranchDenom_pos {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr : 0 < r) :
    0 < r ^ (2 * β) - 2 * r ^ β * Real.cos (π * β) + 1 := by
  have hc := one_sub_cos_pi_mul_pos hβ0 hβ1
  have hpos : 0 < (1 - Real.cos (π * β)) / 2 * (r ^ β + 1) ^ 2 := by
    have := Real.rpow_pos_of_pos hr β; positivity
  linarith [posBranchDenom_ge_rpow (β := β) hr]

/-- Positive-axis Stieltjes spectral kernel $K_\beta^+(r)$ appearing in the decomposition of
$E_{\beta, 1}(t^\beta)$ for $\beta \in (0, 1)$:
$$K_\beta^+(r) = \frac{\sin(\pi\beta)}{\pi}
  \frac{r^{\beta - 1}}{r^{2\beta} - 2 r^\beta \cos(\pi\beta) + 1}.$$ -/
@[expose] noncomputable def mittagLefflerSpectralKernel (β r : ℝ) : ℝ :=
  (Real.sin (π * β) / π) *
    (r ^ (β - 1) / (r ^ (2 * β) - 2 * r ^ β * Real.cos (π * β) + 1))

/-- Definitional unfolding of `Real.mittagLefflerSpectralKernel`. -/
lemma mittagLefflerSpectralKernel_def (β r : ℝ) :
    mittagLefflerSpectralKernel β r = (Real.sin (π * β) / π) *
      (r ^ (β - 1) / (r ^ (2 * β) - 2 * r ^ β * Real.cos (π * β) + 1)) := rfl

/-- Nonnegativity of `Real.mittagLefflerSpectralKernel β r` for `0 < β < 1` and `0 < r`. -/
theorem mittagLefflerSpectralKernel_nonneg {β r : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr : 0 < r) :
    0 ≤ mittagLefflerSpectralKernel β r := by
  have hsin := sin_pi_mul_pos hβ0 hβ1
  have hden := posBranchDenom_pos hβ0 hβ1 hr
  rw [mittagLefflerSpectralKernel_def]; positivity

/-- Measurability of `Real.mittagLefflerSpectralKernel β`. -/
theorem measurable_mittagLefflerSpectralKernel (β : ℝ) :
    Measurable (mittagLefflerSpectralKernel β) :=
  measurable_const.mul ((measurable_id.pow_const (β - 1)).div
    (((measurable_id.pow_const (2 * β)).sub
      ((measurable_const.mul (measurable_id.pow_const β)).mul measurable_const)).add
      measurable_const))

/-- Integrability of `Real.mittagLefflerSpectralKernel β` on `(0, ∞)` for `0 < β < 1`. -/
theorem integrableOn_mittagLefflerSpectralKernel {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IntegrableOn (mittagLefflerSpectralKernel β) (Ioi 0) := by
  have hsin := sin_pi_mul_pos hβ0 hβ1; have hc := one_sub_cos_pi_mul_pos hβ0 hβ1
  set C : ℝ := (Real.sin (π * β) / π) * (2 / (1 - Real.cos (π * β)))
  have hmeas : AEStronglyMeasurable (mittagLefflerSpectralKernel β) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    change ContinuousOn (fun r ↦ mittagLefflerSpectralKernel β r) (Ioi 0)
    simp only [mittagLefflerSpectralKernel_def]
    refine continuousOn_const.mul ((ContinuousOn.rpow_const continuousOn_id
      fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne').div ?_ fun r hr ↦
        (posBranchDenom_pos hβ0 hβ1 (mem_Ioi.mp hr)).ne')
    exact ((ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne').sub
      ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne')).mul continuousOn_const)).add continuousOn_const
  have h1 : IntegrableOn (mittagLefflerSpectralKernel β) (Ioc 0 1) := by
    refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < β - 1))).const_mul C).mono'
      (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (mittagLefflerSpectralKernel_nonneg hβ0 hβ1 hr.1)]
    have hge1 : (1 - Real.cos (π * β)) / 2 ≤ r ^ (2 * β) - 2 * r ^ β * Real.cos (π * β) + 1 := by
      have : (1 : ℝ) ≤ (r ^ β + 1) ^ 2 := by have := Real.rpow_nonneg hr.1.le β; nlinarith
      nlinarith [posBranchDenom_ge_rpow (β := β) hr.1]
    rw [mittagLefflerSpectralKernel_def]; dsimp only [C]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.rpow_nonneg hr.1.le _)
      (by positivity) hge1) (by positivity)).trans_eq (by field_simp [hc.ne', Real.pi_ne_zero])
  have h2 : IntegrableOn (mittagLefflerSpectralKernel β) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -β - 1 < -1) zero_lt_one).const_mul C).mono'
      (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    rw [Real.norm_of_nonneg (mittagLefflerSpectralKernel_nonneg hβ0 hβ1 hr0)]
    have hge : (1 - Real.cos (π * β)) / 2 * (r ^ β) ^ 2 ≤
        r ^ (2 * β) - 2 * r ^ β * Real.cos (π * β) + 1 := by
      have : (r ^ β) ^ 2 ≤ (r ^ β + 1) ^ 2 := by have := Real.rpow_nonneg hr0.le β; nlinarith
      nlinarith [posBranchDenom_ge_rpow (β := β) hr0]
    have h2pow : r ^ (β - 1) / (r ^ β) ^ 2 = r ^ (-β - 1) := by
      rw [← Real.rpow_natCast (r ^ β), ← Real.rpow_mul hr0.le, ← Real.rpow_sub hr0]; congr 1; ring
    rw [mittagLefflerSpectralKernel_def]; dsimp only [C]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.rpow_nonneg hr0.le _)
      (by positivity) hge) (by positivity)).trans_eq
      (by rw [← h2pow]; field_simp [hc.ne', Real.pi_ne_zero])
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact h1.union h2

/-- Integrability of `r ↦ exp (-a * r) * mittagLefflerSpectralKernel β r` on `(0, ∞)` for
`0 < β < 1` and `0 ≤ a`. -/
theorem integrableOn_exp_neg_mul_mittagLefflerSpectralKernel {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : 0 ≤ a) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-a * r) * mittagLefflerSpectralKernel β r) (Ioi 0) := by
  have hK := integrableOn_mittagLefflerSpectralKernel hβ0 hβ1
  refine hK.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hK.1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hKnn := mittagLefflerSpectralKernel_nonneg hβ0 hβ1 (mem_Ioi.mp hr)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hKnn)]
  exact mul_le_of_le_one_left hKnn
    (Real.exp_le_one_iff.mpr (by nlinarith [ha, (mem_Ioi.mp hr).le]))

private lemma integrableOn_mittagLefflerSpectralKernel_div_add {β s : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hs : 0 < s) :
    IntegrableOn (fun r : ℝ ↦ mittagLefflerSpectralKernel β r / (s + r)) (Ioi 0) := by
  have hK := integrableOn_mittagLefflerSpectralKernel hβ0 hβ1
  refine (hK.const_mul s⁻¹).mono'
    (hK.1.mul (measurable_const.add measurable_id).inv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := mem_Ioi.mp hr
  rw [Real.norm_of_nonneg
      (div_nonneg (mittagLefflerSpectralKernel_nonneg hβ0 hβ1 hr0) (by linarith)),
    div_eq_mul_inv, mul_comm s⁻¹]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hs (by linarith))
    (mittagLefflerSpectralKernel_nonneg hβ0 hβ1 hr0)

private lemma cexp_sub_one_ne_zero_of_abs_im_lt {w : ℂ} (hw : |w.im| < 2 * π) (hw0 : w ≠ 0) :
    Complex.exp w - 1 ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
  have him : w.im = (k : ℝ) * (2 * π) := by
    have h0 := congrArg Complex.im hk
    simpa [Complex.mul_im, Complex.re_ofReal_mul] using h0
  have h2pi : 0 < 2 * π := by positivity
  have habs : |(k : ℝ)| * (2 * π) < 2 * π := by
    simpa only [him, abs_mul, abs_of_pos h2pi] using hw
  have hk0 : k = 0 := by
    have hki : |k| < 1 := by exact_mod_cast (by nlinarith : |(k : ℝ)| < 1)
    have h2 : (-1 : ℤ) < k ∧ k < 1 := abs_lt.mp hki
    omega
  subst hk0; simp only [Int.cast_zero, zero_mul] at hk; exact hw0 hk

private lemma cexp_mul_sub_one_ne_zero_of_abs_im_le_pi {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {w : ℂ} (hw : |w.im| ≤ π) (hw0 : w ≠ 0) :
    Complex.exp ((β : ℂ) * w) - 1 ≠ 0 := by
  refine cexp_sub_one_ne_zero_of_abs_im_lt ?_ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hβ0.ne') hw0)
  rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos hβ0]
  have := mul_le_mul_of_nonneg_left hw hβ0.le
  nlinarith [Real.pi_pos]

private lemma cexp_sub_ofReal_ne_zero_of_abs_im_le_pi {s : ℝ} (hs : 0 < s)
    {w : ℂ} (hw : |w.im| ≤ π) (hne : w ≠ (Real.log s : ℂ)) :
    Complex.exp w - (s : ℂ) ≠ 0 := by
  intro h
  have h1 : Complex.exp (w - (Real.log s : ℂ)) - 1 = 0 := by
    rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hs, sub_eq_zero.mp h,
      div_self (Complex.ofReal_ne_zero.mpr hs.ne'), sub_self]
  exact cexp_sub_one_ne_zero_of_abs_im_lt (by simpa using hw.trans_lt (by linarith [Real.pi_pos]))
    (sub_ne_zero.mpr hne) h1

private lemma tendsto_cexp_div_sub_one_sub_inv :
    Tendsto (fun z : ℂ ↦ Complex.exp z / (Complex.exp z - 1) - 1 / z) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_
    (by simpa using (tendsto_norm_zero.mono_left nhdsWithin_le_nhds).const_mul (5 : ℝ))
  filter_upwards [inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)))]
    with z ⟨hz0, hzb⟩
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hnorm_half : ‖z‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hzb
  have hnorm_one : ‖z‖ ≤ 1 := hnorm_half.trans (by norm_num)
  have hR2 : ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hnorm_one
  have hR3 : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 := by
    have hb := Complex.exp_bound hnorm_one (by decide : 0 < 3)
    rw [show ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ) = 1 + z + z ^ 2 / 2 by
      simp [Finset.sum_range_succ, Nat.factorial]] at hb
    exact hb.trans (mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial]))
  have hexp_lb : ‖z‖ / 2 ≤ ‖Complex.exp z - 1‖ := by
    have htri := norm_sub_norm_le z (-(Complex.exp z - 1 - z))
    rw [norm_neg, sub_neg_eq_add, add_sub_cancel] at htri; nlinarith
  have hexp_ne : Complex.exp z - 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hexp_lb)
  have hz_ne : z ≠ 0 := hz0
  have hid : Complex.exp z / (Complex.exp z - 1) - 1 / z - 1 / 2 =
      (z ^ 3 / 2 + (z - 1) * (Complex.exp z - (1 + z + z ^ 2 / 2)) -
        (z / 2) * (Complex.exp z - 1 - z)) / (z * (Complex.exp z - 1)) := by
    rw [one_div]; field_simp [hz_ne, hexp_ne]; ring
  rw [hid, norm_div, norm_mul]
  have hnum : ‖z ^ 3 / 2 + (z - 1) * (Complex.exp z - (1 + z + z ^ 2 / 2)) -
      (z / 2) * (Complex.exp z - 1 - z)‖ ≤ 5 / 2 * ‖z‖ ^ 3 := by
    have h1 : ‖z ^ 3 / 2‖ ≤ 1 / 2 * ‖z‖ ^ 3 := by
      rw [norm_div, norm_pow, Complex.norm_ofNat]; exact le_of_eq (by ring)
    have h2 : ‖(z - 1) * (Complex.exp z - (1 + z + z ^ 2 / 2))‖ ≤ 3 / 2 * ‖z‖ ^ 3 := by
      rw [norm_mul]
      have hz1 : ‖z - 1‖ ≤ 3 / 2 := (norm_sub_le z 1).trans (by rw [norm_one]; linarith)
      exact (mul_le_mul hz1 hR3 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h3 : ‖(z / 2) * (Complex.exp z - 1 - z)‖ ≤ 1 / 2 * ‖z‖ ^ 3 := by
      rw [norm_mul, norm_div, Complex.norm_ofNat]
      exact (mul_le_mul_of_nonneg_left hR2 (by positivity)).trans_eq (by ring)
    exact (norm_sub_le _ _).trans
      ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3).trans_eq (by ring))
  have hden : ‖z‖ ^ 2 / 2 ≤ ‖z‖ * ‖Complex.exp z - 1‖ := by
    calc ‖z‖ ^ 2 / 2 = ‖z‖ * (‖z‖ / 2) := by ring
      _ ≤ ‖z‖ * ‖Complex.exp z - 1‖ := mul_le_mul_of_nonneg_left hexp_lb hnorm_pos.le
  exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
    (by field_simp [hnorm_pos.ne'])

private noncomputable def mlPosPhi (β : ℝ) (w : ℂ) : ℂ :=
  if w = 0 then (((1 / β - 1) / 2 : ℝ) : ℂ)
  else (1 / (β : ℂ)) * (Complex.exp w / (Complex.exp w - 1)) -
    Complex.exp ((β : ℂ) * w) / (Complex.exp ((β : ℂ) * w) - 1)

private lemma mlPosPhi_eq_of_ne {β : ℝ} {w : ℂ} (hw : w ≠ 0) :
    mlPosPhi β w = (1 / (β : ℂ)) * (Complex.exp w / (Complex.exp w - 1)) -
      Complex.exp ((β : ℂ) * w) / (Complex.exp ((β : ℂ) * w) - 1) := by
  dsimp only [mlPosPhi]; rw [ite_eq_right hw]

private lemma mlPosPhi_continuousAt_zero {β : ℝ} (hβ0 : 0 < β) :
    ContinuousAt (mlPosPhi β) 0 := by
  rw [continuousAt_iff_punctured_nhds]
  have hmul : Tendsto (fun w : ℂ ↦ (β : ℂ) * w) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (by fun_prop : ContinuousAt (fun w : ℂ ↦ (β : ℂ) * w) 0).tendsto.mono_left
        nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with w hw
         exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hβ0.ne') hw⟩
  have hlim : (1 / (β : ℂ)) * (1 / 2) - 1 / 2 = mlPosPhi β 0 := by
    simp only [mlPosPhi, ↓reduceIte]; push_cast; ring
  rw [← hlim]
  refine ((tendsto_cexp_div_sub_one_sub_inv.const_mul (1 / (β : ℂ))).sub
    (tendsto_cexp_div_sub_one_sub_inv.comp hmul)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  dsimp only [mlPosPhi, Function.comp_apply]; rw [ite_eq_right (Set.mem_compl_singleton_iff.mp hw)]
  have h1w : (1 / (β : ℂ)) * (1 / w) = 1 / ((β : ℂ) * w) := by ring
  rw [mul_sub, h1w]; ring

private noncomputable def mlPosLogKernel (β s : ℝ) (w : ℂ) : ℂ :=
  if w = (Real.log s : ℂ) then
    ((-(1 / (β : ℂ)) * (s : ℂ) / ((s : ℂ) - 1) ^ 2 +
      (β : ℂ) * ((s ^ β : ℝ) : ℂ) / (((s ^ β : ℝ) : ℂ) - 1) ^ 2) / (s : ℂ))
  else (mlPosPhi β w - mlPosPhi β (Real.log s : ℂ)) / (Complex.exp w - (s : ℂ))

private lemma mlPosLogKernel_continuousAt_zero {β s : ℝ} (hβ0 : 0 < β) (hs : 1 < s) :
    ContinuousAt (mlPosLogKernel β s) 0 := by
  have hlog : (0 : ℂ) ≠ (Real.log s : ℂ) := fun h ↦ by
    have hr := congrArg Complex.re h
    rw [Complex.zero_re, Complex.ofReal_re] at hr; linarith [Real.log_pos hs]
  have hden0 : Complex.exp 0 - (s : ℂ) ≠ 0 := by
    rw [Complex.exp_zero, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  refine (((mlPosPhi_continuousAt_zero hβ0).sub
      (continuousAt_const (y := mlPosPhi β (Real.log s : ℂ)))).div
    (Complex.continuous_exp.continuousAt.sub continuousAt_const) hden0).congr ?_
  filter_upwards [isOpen_ne.mem_nhds hlog] with w hw
  simp only [Pi.div_apply, Pi.sub_apply, mlPosLogKernel, ite_eq_right hw]

private lemma mlPosLogKernel_continuousAt_log {β s : ℝ} (hβ0 : 0 < β) (hs : 1 < s) :
    ContinuousAt (mlPosLogKernel β s) (Real.log s : ℂ) := by
  set w₀ : ℂ := (Real.log s : ℂ); have hs0 : 0 < s := lt_trans zero_lt_one hs
  have hw₀_ne : w₀ ≠ 0 := fun h ↦ by
    have hr := congrArg Complex.re h
    rw [Complex.ofReal_re, Complex.zero_re] at hr; linarith [Real.log_pos hs]
  have hew₀ : Complex.exp w₀ = (s : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log hs0]
  have heβw₀ : Complex.exp ((β : ℂ) * w₀) = ((s ^ β : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hs0, mul_comm]
  have hs1 : (s : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hsβ1 : ((s ^ β : ℝ) : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Real.one_lt_rpow hs hβ0).ne')
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp w / (Complex.exp w - 1))
      (-(s : ℂ) / ((s : ℂ) - 1) ^ 2) w₀ :=
    ((Complex.hasDerivAt_exp w₀).div ((Complex.hasDerivAt_exp w₀).sub_const 1)
      (by rwa [hew₀])).congr_deriv (by rw [hew₀]; field_simp [hs1]; ring)
  have h2 : HasDerivAt (fun w : ℂ ↦ Complex.exp ((β : ℂ) * w) / (Complex.exp ((β : ℂ) * w) - 1))
      (-((β : ℂ) * ((s ^ β : ℝ) : ℂ) / (((s ^ β : ℝ) : ℂ) - 1) ^ 2)) w₀ := by
    have hmul : HasDerivAt (fun w : ℂ ↦ Complex.exp ((β : ℂ) * w))
        (Complex.exp ((β : ℂ) * w₀) * (β : ℂ)) w₀ :=
      (Complex.hasDerivAt_exp _).comp w₀ (by simpa using (hasDerivAt_id w₀).const_mul (β : ℂ))
    exact (hmul.div (hmul.sub_const 1) (by rwa [heβw₀])).congr_deriv
      (by rw [heβw₀]; field_simp [hsβ1]; ring)
  have hPhi_hd : HasDerivAt (mlPosPhi β)
      (-(1 / (β : ℂ)) * (s : ℂ) / ((s : ℂ) - 1) ^ 2 +
        (β : ℂ) * ((s ^ β : ℝ) : ℂ) / (((s ^ β : ℝ) : ℂ) - 1) ^ 2) w₀ :=
    (((h1.const_mul (1 / (β : ℂ))).sub h2).congr_of_eventuallyEq (by
      filter_upwards [isOpen_ne.mem_nhds hw₀_ne] with w hw
      dsimp only [mlPosPhi, Pi.sub_apply]; rw [ite_eq_right hw])).congr_deriv (by ring)
  have hdD : HasDerivAt (fun w : ℂ ↦ Complex.exp w - (s : ℂ)) (s : ℂ) w₀ := by
    have h := (Complex.hasDerivAt_exp w₀).sub_const (s : ℂ); rwa [hew₀] at h
  have hN_sl : Tendsto (fun w : ℂ ↦ (w - w₀)⁻¹ * (mlPosPhi β w - mlPosPhi β w₀)) (𝓝[≠] w₀) _ :=
    (hasDerivAt_iff_tendsto_slope.mp hPhi_hd).congr fun w ↦ by rw [slope_def_field, div_eq_inv_mul]
  have hD_sl : Tendsto (fun w : ℂ ↦ (w - w₀)⁻¹ * (Complex.exp w - (s : ℂ))) (𝓝[≠] w₀) (𝓝 (s : ℂ)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdD).congr fun w ↦ by
      rw [slope_def_field, hew₀, sub_self, sub_zero, div_eq_inv_mul]
  refine continuousAt_iff_punctured_nhds.mpr ?_
  rw [show mlPosLogKernel β s w₀ = ((-(1 / (β : ℂ)) * (s : ℂ) / ((s : ℂ) - 1) ^ 2 +
      (β : ℂ) * ((s ^ β : ℝ) : ℂ) / (((s ^ β : ℝ) : ℂ) - 1) ^ 2) / (s : ℂ)) by
    simp [mlPosLogKernel, w₀]]
  refine (hN_sl.div hD_sl (Complex.ofReal_ne_zero.mpr hs0.ne')).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hne : w ≠ w₀ := Set.mem_compl_singleton_iff.mp hw
  dsimp only [mlPosLogKernel, Pi.div_apply]; rw [ite_eq_right hne]
  rw [mul_div_mul_left _ _ (inv_ne_zero (sub_ne_zero.mpr hne))]

private lemma mlPosLogKernel_differentiableAt {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 1 < s)
    {w : ℂ} (hw : |w.im| ≤ π) (hw0 : w ≠ 0) (hne : w ≠ (Real.log s : ℂ)) :
    DifferentiableAt ℂ (mlPosLogKernel β s) w := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp z / (Complex.exp z - 1)) w :=
    Complex.differentiable_exp.differentiableAt.div
      (Complex.differentiable_exp.differentiableAt.sub_const 1)
      (cexp_sub_one_ne_zero_of_abs_im_lt (hw.trans_lt (by linarith [Real.pi_pos])) hw0)
  have hβ_exp : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp ((β : ℂ) * z)) w :=
    Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_id.const_mul (β : ℂ))
  have h2 : DifferentiableAt ℂ
      (fun z : ℂ ↦ Complex.exp ((β : ℂ) * z) / (Complex.exp ((β : ℂ) * z) - 1)) w :=
    hβ_exp.div (hβ_exp.sub_const 1) (cexp_mul_sub_one_ne_zero_of_abs_im_le_pi hβ0 hβ1 hw hw0)
  have hPhi : DifferentiableAt ℂ (mlPosPhi β) w :=
    ((h1.const_mul (1 / (β : ℂ))).sub h2).congr_of_eventuallyEq (by
      filter_upwards [isOpen_ne.mem_nhds hw0] with z hz
      dsimp only [mlPosPhi, Pi.sub_apply]; rw [ite_eq_right hz])
  refine ((hPhi.sub_const (mlPosPhi β (Real.log s : ℂ))).div
    (Complex.differentiable_exp.differentiableAt.sub_const (s : ℂ))
    (cexp_sub_ofReal_ne_zero_of_abs_im_le_pi hs0 hw hne)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hne] with z hz
  dsimp only [mlPosLogKernel, Pi.div_apply, Pi.sub_apply]; rw [ite_eq_right hz]

private lemma mlPosLogKernel_horiz_diff {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (x : ℝ) :
    mlPosLogKernel β s ((x : ℂ) + (-π : ℝ) * Complex.I) -
        mlPosLogKernel β s ((x : ℂ) + (π : ℝ) * Complex.I) =
      2 * Complex.I * (Real.sin (π * β) : ℂ) *
        ((Real.exp (β * x) / ((Real.exp x + s) *
          (Real.exp (2 * β * x) - 2 * Real.exp (β * x) * Real.cos (π * β) + 1)) : ℝ) : ℂ) := by
  have him_ne : ∀ c : ℝ, c ≠ 0 → (x : ℂ) + (c : ℝ) * Complex.I ≠ 0 ∧
      (x : ℂ) + (c : ℝ) * Complex.I ≠ (Real.log s : ℂ) := fun c hc ↦
    ⟨fun h ↦ by have := congrArg Complex.im h; simp [hc] at this,
     fun h ↦ by have := congrArg Complex.im h; simp [hc] at this⟩
  obtain ⟨hne01, hne1⟩ := him_ne (-π) (neg_ne_zero.mpr Real.pi_ne_zero)
  obtain ⟨hne02, hne2⟩ := him_ne π Real.pi_ne_zero
  set a : ℂ := (Real.exp (β * x) : ℂ)
  set e : ℂ := Complex.exp (((π * β : ℝ) : ℂ) * Complex.I)
  set e' : ℂ := Complex.exp (-(((π * β : ℝ) : ℂ) * Complex.I))
  have hex1 : Complex.exp ((x : ℂ) + (-π : ℝ) * Complex.I) = -(Real.exp x : ℂ) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg, mul_one]
  have hex2 : Complex.exp ((x : ℂ) + (π : ℝ) * Complex.I) = -(Real.exp x : ℂ) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_pi_mul_I, mul_neg, mul_one]
  have hβx1 : Complex.exp ((β : ℂ) * ((x : ℂ) + (-π : ℝ) * Complex.I)) = a * e' := by
    dsimp only [a, e']; rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 2; push_cast; ring
  have hβx2 : Complex.exp ((β : ℂ) * ((x : ℂ) + (π : ℝ) * Complex.I)) = a * e := by
    dsimp only [a, e]; rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 2; push_cast; ring
  have hE1 : a * e' - 1 ≠ 0 := hβx1 ▸ cexp_mul_sub_one_ne_zero_of_abs_im_le_pi hβ0 hβ1
    (by simp [abs_of_pos Real.pi_pos]) hne01
  have hE2 : a * e - 1 ≠ 0 := hβx2 ▸ cexp_mul_sub_one_ne_zero_of_abs_im_le_pi hβ0 hβ1
    (by simp [abs_of_pos Real.pi_pos]) hne02
  have hprod : (a * e' - 1) * (a * e - 1) =
      ((Real.exp (2 * β * x) - 2 * Real.exp (β * x) * Real.cos (π * β) + 1 : ℝ) : ℂ) := by
    have he_inv : e' * e = 1 := by
      dsimp only [e, e']; rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hcos : e + e' = 2 * (Real.cos (π * β) : ℂ) := by
      dsimp only [e, e']; rw [Complex.ofReal_cos, Complex.cos, ← neg_mul]; ring
    have hsq : a * a = (Real.exp (2 * β * x) : ℂ) := by
      dsimp only [a]; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    change (a * e' - 1) * (a * e - 1) =
      (Real.exp (2 * β * x) : ℂ) - 2 * a * (Real.cos (π * β) : ℂ) + 1
    linear_combination a * a * he_inv - a * hcos + hsq
  have hsin : e - e' = 2 * Complex.I * (Real.sin (π * β) : ℂ) := by
    dsimp only [e, e']; rw [Complex.ofReal_sin, Complex.sin, ← neg_mul]
    linear_combination -(Complex.exp (-((π * β : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((π * β : ℝ) : ℂ) * Complex.I)) * Complex.I_sq
  have hrhs : ((Real.exp (β * x) / ((Real.exp x + s) *
      (Real.exp (2 * β * x) - 2 * Real.exp (β * x) * Real.cos (π * β) + 1)) : ℝ) : ℂ) =
      a / (((Real.exp x : ℂ) + (s : ℂ)) * ((a * e' - 1) * (a * e - 1))) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, ← hprod]
  set c₀ := mlPosPhi β (Real.log s : ℂ)
  dsimp only [mlPosLogKernel]
  rw [ite_eq_right hne1, ite_eq_right hne2, mlPosPhi_eq_of_ne hne01, mlPosPhi_eq_of_ne hne02,
    hex1, hex2, hβx1, hβx2, hrhs]
  set u := (1 / (β : ℂ)) * (-(Real.exp x : ℂ) / (-(Real.exp x : ℂ) - 1))
  set d := (Real.exp x : ℂ) + (s : ℂ)
  rw [show -(Real.exp x : ℂ) - (s : ℂ) = -d by dsimp only [d]; ring,
    show (u - a * e' / (a * e' - 1) - c₀) / (-d) - (u - a * e / (a * e - 1) - c₀) / (-d) =
      (a * e' / (a * e' - 1) - a * e / (a * e - 1)) / d by simp only [div_neg]; ring,
    show a * e' / (a * e' - 1) - a * e / (a * e - 1) =
      (a * (e - e')) / ((a * e' - 1) * (a * e - 1)) by field_simp [hE1, hE2]; ring,
    hsin, div_div, mul_comm ((a * e' - 1) * (a * e - 1)) d]; ring

private lemma tendsto_mlPosLogKernel_edges {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hs : 1 < s) :
    Tendsto (fun M : ℝ ↦
        Complex.I • ∫ y : ℝ in (-π)..π, mlPosLogKernel β s ((M : ℂ) + y * Complex.I))
        atTop (𝓝 0) ∧
    Tendsto (fun M : ℝ ↦
        Complex.I • ∫ y : ℝ in (-π)..π, mlPosLogKernel β s ((-M : ℝ) + y * Complex.I))
        atTop (𝓝 (2 * (π : ℂ) * Complex.I * (mlPosPhi β (Real.log s : ℂ) / (s : ℂ)))) := by
  set c₀ : ℂ := mlPosPhi β (Real.log s : ℂ); have hs0 : 0 < s := lt_trans zero_lt_one hs
  constructor
  · rw [show (0 : ℂ) = Complex.I • (0 : ℂ) by simp]
    refine tendsto_const_nhds.smul (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' ?_
      (by simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
        (2 * (2 / β + 2 + ‖c₀‖))).mul_const (2 * π))))
    filter_upwards [eventually_ge_atTop (max (max (|Real.log s| + 1) (Real.log (2 * s)))
      (max (Real.log 2) (Real.log 2 / β)))] with M hM
    have hM1 : |Real.log s| + 1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
    have heM2s : 2 * s ≤ Real.exp M := by
      rw [← Real.exp_log (by positivity : 0 < 2 * s)]
      exact Real.exp_le_exp.mpr (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM)
    have heM2 : 2 ≤ Real.exp M := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM)
    have heβM : 2 ≤ Real.exp (β * M) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
      exact Real.exp_le_exp.mpr ((div_le_iff₀ hβ0).mp
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM))
    rw [norm_norm]
    simpa [abs_of_pos (by linarith [Real.pi_pos] : 0 < π - -π),
      show π - -π = 2 * π by ring] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ ↦ mlPosLogKernel β s ((M : ℂ) + (y : ℂ) * Complex.I))
      (a := -π) (b := π) (C := 2 * (2 / β + 2 + ‖c₀‖) * Real.exp (-M)) fun y _ ↦ by
      set z : ℂ := (M : ℂ) + (y : ℂ) * Complex.I
      have hne0 : z ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp [z] at this; linarith [abs_nonneg (Real.log s)]
      have hne : z ≠ (Real.log s : ℂ) := fun h ↦ by
        have := congrArg Complex.re h; simp [z] at this; linarith [le_abs_self (Real.log s)]
      dsimp only [mlPosLogKernel, mlPosPhi]; rw [ite_eq_right hne, ite_eq_right hne0, norm_div]
      have hD : Real.exp M / 2 ≤ ‖Complex.exp z - (s : ℂ)‖ := by
        have := norm_sub_norm_le (Complex.exp z) (s : ℂ)
        rw [Complex.norm_exp, show z.re = M by simp [z], Complex.norm_real,
          Real.norm_of_nonneg hs0.le] at this; linarith
      have hE1 : Real.exp M / 2 ≤ ‖Complex.exp z - 1‖ := by
        have := norm_sub_norm_le (Complex.exp z) (1 : ℂ)
        rw [Complex.norm_exp, show z.re = M by simp [z], norm_one] at this; linarith
      have hEβ : Real.exp (β * M) / 2 ≤ ‖Complex.exp ((β : ℂ) * z) - 1‖ := by
        have := norm_sub_norm_le (Complex.exp ((β : ℂ) * z)) (1 : ℂ)
        rw [Complex.norm_exp, show ((β : ℂ) * z).re = β * M by simp [z], norm_one] at this; linarith
      have h1_bd : ‖Complex.exp z / (Complex.exp z - 1)‖ ≤ 2 := by
        rw [norm_div, Complex.norm_exp, show z.re = M by simp [z],
          div_le_iff₀ (lt_of_lt_of_le (by positivity) hE1)]; linarith
      have hβ_bd : ‖Complex.exp ((β : ℂ) * z) / (Complex.exp ((β : ℂ) * z) - 1)‖ ≤ 2 := by
        rw [norm_div, Complex.norm_exp, show ((β : ℂ) * z).re = β * M by simp [z],
          div_le_iff₀ (lt_of_lt_of_le (by positivity) hEβ)]; linarith
      have hN : ‖(1 / (β : ℂ)) * (Complex.exp z / (Complex.exp z - 1)) -
          Complex.exp ((β : ℂ) * z) / (Complex.exp ((β : ℂ) * z) - 1) - c₀‖ ≤ 2 / β + 2 + ‖c₀‖ := by
        have h1' : ‖(1 / (β : ℂ)) * (Complex.exp z / (Complex.exp z - 1))‖ ≤ 2 / β := by
          rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hβ0.le]
          exact (mul_le_mul_of_nonneg_left h1_bd (by positivity)).trans_eq (by ring)
        exact (norm_sub_le _ c₀).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1' hβ_bd))
          le_rfl)
      exact (div_le_div₀ (by positivity) hN (by positivity) hD).trans_eq
        (by rw [Real.exp_neg]; field_simp)
  · rw [show 2 * (π : ℂ) * Complex.I * (c₀ / (s : ℂ)) =
        Complex.I • ∫ _y : ℝ in (-π)..π, (c₀ / (s : ℂ)) by
      simp only [intervalIntegral.integral_const, Complex.real_smul, smul_eq_mul]; push_cast; ring]
    refine tendsto_const_nhds.smul ?_
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_ (by
      have h1 := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
        (4 / (β * s) + 2 * ‖c₀‖ / s ^ 2)
      have h2 := (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hβ0))).const_mul (4 / s)
      simpa using (h1.add h2).mul_const (2 * π))
    filter_upwards [eventually_ge_atTop (max (max (|Real.log s| + 1) (Real.log (2 / s)))
      (max (Real.log 2) (Real.log 2 / β)))] with M hM
    have hM1 : |Real.log s| + 1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
    have heM : Real.exp (-M) ≤ s / 2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos M)]
      have hle : 2 / s ≤ Real.exp M := by
        rw [← Real.exp_log (by positivity : 0 < 2 / s)]
        exact Real.exp_le_exp.mpr (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM)
      have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ s / 2)
      rwa [show s / 2 * (2 / s) = 1 by field_simp [hs0.ne']] at this
    have heM2 : Real.exp (-M) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos M)]
      have hle : 2 ≤ Real.exp M := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM)
      linarith
    have heβM : Real.exp (-(β * M)) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have hle : 2 ≤ Real.exp (β * M) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
        exact Real.exp_le_exp.mpr ((div_le_iff₀ hβ0).mp
          (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM))
      linarith
    have hint_q : IntervalIntegrable
        (fun y : ℝ ↦ mlPosLogKernel β s ((-M : ℝ) + (y : ℂ) * Complex.I)) volume (-π) π := by
      have hline : Continuous (fun y : ℝ ↦ ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
      refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
      rw [uIcc_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at hy
      have hne0 : ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith [abs_nonneg (Real.log s)]
      have hne : ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I ≠ (Real.log s : ℂ) := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith [neg_le_abs (Real.log s)]
      exact (ContinuousAt.comp (g := mlPosLogKernel β s)
        (f := fun y : ℝ ↦ ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        (mlPosLogKernel_differentiableAt hβ0 hβ1 hs
          (by simpa using abs_le.mpr hy) hne0 hne).continuousAt
        hline.continuousAt).continuousWithinAt
    rw [norm_norm, ← intervalIntegral.integral_sub hint_q intervalIntegrable_const]
    simpa [abs_of_pos (by linarith [Real.pi_pos] : 0 < π - -π),
      show π - -π = 2 * π by ring] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ ↦ mlPosLogKernel β s ((-M : ℝ) + (y : ℂ) * Complex.I) - c₀ / (s : ℂ))
      (a := -π) (b := π)
      (C := (4 / (β * s) + 2 * ‖c₀‖ / s ^ 2) * Real.exp (-M) + (4 / s) * Real.exp (-(β * M)))
      fun y _ ↦ by
      set z : ℂ := ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I
      have hne0 : z ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp [z] at this; linarith [abs_nonneg (Real.log s)]
      have hne : z ≠ (Real.log s : ℂ) := fun h ↦ by
        have := congrArg Complex.re h; simp [z] at this; linarith [neg_le_abs (Real.log s)]
      have hz_re : z.re = -M := by simp [z]
      have hβz_re : ((β : ℂ) * z).re = -(β * M) := by simp [z, mul_neg]
      have hD : s / 2 ≤ ‖Complex.exp z - (s : ℂ)‖ := by
        have := norm_sub_norm_le (s : ℂ) (Complex.exp z)
        rw [norm_sub_rev, Complex.norm_exp, hz_re, Complex.norm_real,
          Real.norm_of_nonneg hs0.le] at this; linarith
      have hE1 : 1 / 2 ≤ ‖Complex.exp z - 1‖ := by
        have := norm_sub_norm_le (1 : ℂ) (Complex.exp z)
        rw [norm_sub_rev, norm_one, Complex.norm_exp, hz_re] at this; linarith
      have hEβ : 1 / 2 ≤ ‖Complex.exp ((β : ℂ) * z) - 1‖ := by
        have := norm_sub_norm_le (1 : ℂ) (Complex.exp ((β : ℂ) * z))
        rw [norm_sub_rev, norm_one, Complex.norm_exp, hβz_re] at this; linarith
      have hDne : Complex.exp z - (s : ℂ) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hD)
      have hPhi_norm : ‖mlPosPhi β z‖ ≤ (2 / β) * Real.exp (-M) + 2 * Real.exp (-(β * M)) := by
        dsimp only [mlPosPhi]; rw [ite_eq_right hne0]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hβ0.le,
            norm_div, Complex.norm_exp, hz_re]
          exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos _).le
            (by positivity) hE1) (by positivity)).trans_eq (by ring)
        · rw [norm_div, Complex.norm_exp, hβz_re]
          exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hEβ).trans_eq
            (by ring)
      rw [show mlPosLogKernel β s z - c₀ / (s : ℂ) = (mlPosPhi β z / (Complex.exp z - (s : ℂ))) -
          (c₀ * Complex.exp z / ((s : ℂ) * (Complex.exp z - (s : ℂ)))) by
        dsimp only [mlPosLogKernel]; rw [ite_eq_right hne]
        field_simp [hDne, Complex.ofReal_ne_zero.mpr hs0.ne']; ring]
      have h1 : ‖mlPosPhi β z / (Complex.exp z - (s : ℂ))‖ ≤
          (4 / (β * s)) * Real.exp (-M) + (4 / s) * Real.exp (-(β * M)) := by
        rw [norm_div]; exact (div_le_div₀ (by positivity) hPhi_norm (by positivity) hD).trans_eq
          (by field_simp [hβ0.ne', hs0.ne']; ring)
      have h2 : ‖c₀ * Complex.exp z / ((s : ℂ) * (Complex.exp z - (s : ℂ)))‖ ≤
          (2 * ‖c₀‖ / s ^ 2) * Real.exp (-M) := by
        rw [norm_div, norm_mul, norm_mul, Complex.norm_exp, hz_re,
          show ‖(s : ℂ)‖ = s by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]]
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hD hs0.le)).trans_eq (by ring)
      exact (norm_sub_le _ _).trans (by linarith)

private lemma integral_mittagLefflerSpectralKernel_div_add {β s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hs : 1 < s) :
    (∫ r in Ioi (0 : ℝ), mittagLefflerSpectralKernel β r / (s + r)) =
      (β * (s - 1))⁻¹ - s ^ (β - 1) / (s ^ β - 1) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs
  let h : ℝ → ℝ := fun x ↦ Real.exp (β * x) / ((Real.exp x + s) *
    (Real.exp (2 * β * x) - 2 * Real.exp (β * x) * Real.cos (π * β) + 1))
  have himg : Real.exp '' univ = Ioi (0 : ℝ) := by
    ext r; simp only [mem_image, mem_univ, true_and, mem_Ioi]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ Real.exp_pos x, fun hr ↦ ⟨Real.log r, Real.exp_log hr⟩⟩
  have hcov_eq : ∀ x : ℝ,
      |Real.exp x| • (mittagLefflerSpectralKernel β (Real.exp x) / (s + Real.exp x)) =
        (Real.sin (π * β) / π) * h x := fun x ↦ by
    have hexp := Real.exp_pos x
    have h1 : Real.exp x ^ (β - 1) = Real.exp (β * x) / Real.exp x := by
      rw [Real.rpow_def_of_pos hexp, Real.log_exp, mul_sub, mul_one, Real.exp_sub, mul_comm x β]
    have h2 : Real.exp x ^ β = Real.exp (β * x) := by
      rw [Real.rpow_def_of_pos hexp, Real.log_exp, mul_comm]
    have h3 : Real.exp x ^ (2 * β) = Real.exp (2 * β * x) := by
      rw [Real.rpow_def_of_pos hexp, Real.log_exp, mul_comm]
    rw [mittagLefflerSpectralKernel_def]; dsimp only [h]
    rw [smul_eq_mul, abs_of_pos hexp, h1, h2, h3]
    field_simp [hexp.ne']; ring
  have hh_int : Integrable h volume := by
    have hcov := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
      (fun r : ℝ ↦ mittagLefflerSpectralKernel β r / (s + r))).mp
      (by rw [himg]; exact integrableOn_mittagLefflerSpectralKernel_div_add hβ0 hβ1 hs0)
    rw [integrableOn_univ] at hcov
    refine (hcov.const_mul (π / Real.sin (π * β))).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [hcov_eq x]; field_simp [(sin_pi_mul_pos hβ0 hβ1).ne', Real.pi_ne_zero]
  have hrect : ∀ M : ℝ,
      (∫ x : ℝ in (-M)..M, mlPosLogKernel β s ((x : ℂ) + (-π : ℝ) * Complex.I)) -
      (∫ x : ℝ in (-M)..M, mlPosLogKernel β s ((x : ℂ) + (π : ℝ) * Complex.I)) +
      Complex.I • (∫ y : ℝ in (-π)..π, mlPosLogKernel β s ((M : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y : ℝ in (-π)..π, mlPosLogKernel β s ((-M : ℝ) + (y : ℂ) * Complex.I)) = 0 :=
    fun M ↦ by
      have hpi : -π ≤ π := by linarith [Real.pi_pos]
      exact Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
        (mlPosLogKernel β s) ⟨-M, -π⟩ ⟨M, π⟩ {(0 : ℂ), (Real.log s : ℂ)}
        ((countable_singleton _).insert _)
        (fun w hw ↦ by
          rw [Complex.mem_reProdIm, uIcc_of_le hpi] at hw
          by_cases hw0 : w = 0
          · subst hw0; exact (mlPosLogKernel_continuousAt_zero hβ0 hs).continuousWithinAt
          · by_cases hlog : w = (Real.log s : ℂ)
            · subst hlog; exact (mlPosLogKernel_continuousAt_log hβ0 hs).continuousWithinAt
            · exact (mlPosLogKernel_differentiableAt hβ0 hβ1 hs (abs_le.mpr hw.2)
                hw0 hlog).continuousAt.continuousWithinAt)
        (fun w hw ↦ by
          have h2 := hw.1.2; rw [min_eq_left hpi, max_eq_right hpi] at h2
          exact mlPosLogKernel_differentiableAt hβ0 hβ1 hs (abs_le.mpr ⟨h2.1.le, h2.2.le⟩)
            (fun h0 ↦ hw.2 (by simp [h0])) (fun h0 ↦ hw.2 (by simp [h0])))
  have hhoriz : Tendsto (fun M : ℝ ↦
        (∫ x : ℝ in (-M)..M, mlPosLogKernel β s ((x : ℂ) + (-π : ℝ) * Complex.I)) -
        (∫ x : ℝ in (-M)..M, mlPosLogKernel β s ((x : ℂ) + (π : ℝ) * Complex.I)))
      atTop (𝓝 (2 * Complex.I * (Real.sin (π * β) : ℂ) * ((∫ x : ℝ, h x : ℝ) : ℂ))) := by
    refine ((tendsto_const_nhds (x := 2 * Complex.I * (Real.sin (π * β) : ℂ))).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (intervalIntegral_tendsto_integral hh_int tendsto_neg_atTop_atBot tendsto_id))).congr
      fun M ↦ ?_
    have hc_edge : ∀ c : ℝ, c ≠ 0 → |c| ≤ π →
        IntervalIntegrable (fun x : ℝ ↦ mlPosLogKernel β s ((x : ℂ) + (c : ℂ) * Complex.I))
          volume (-M) M := fun c hc hcpi ↦ by
      have hline : Continuous (fun x : ℝ ↦ (x : ℂ) + (c : ℂ) * Complex.I) := by fun_prop
      refine ContinuousOn.intervalIntegrable fun x _ ↦ ?_
      have hne0 : (x : ℂ) + (c : ℂ) * Complex.I ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp [hc] at this
      have hne : (x : ℂ) + (c : ℂ) * Complex.I ≠ (Real.log s : ℂ) := fun h ↦ by
        have := congrArg Complex.im h; simp [hc] at this
      exact (ContinuousAt.comp (g := mlPosLogKernel β s)
        (f := fun x : ℝ ↦ (x : ℂ) + (c : ℂ) * Complex.I)
        (mlPosLogKernel_differentiableAt hβ0 hβ1 hs (by simpa using hcpi) hne0 hne).continuousAt
        hline.continuousAt).continuousWithinAt
    rw [← intervalIntegral.integral_sub (hc_edge (-π) (neg_ne_zero.mpr Real.pi_ne_zero)
        (by simp [abs_of_pos Real.pi_pos]))
      (hc_edge π Real.pi_ne_zero (by simp [abs_of_pos Real.pi_pos]))]
    simp_rw [mlPosLogKernel_horiz_diff hβ0 hβ1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]; rfl
  obtain ⟨hright, hleft⟩ := tendsto_mlPosLogKernel_edges hβ0 hβ1 hs
  have heq_c : 2 * Complex.I * (Real.sin (π * β) : ℂ) * ((∫ x : ℝ, h x : ℝ) : ℂ) =
      2 * (π : ℂ) * Complex.I * (mlPosPhi β (Real.log s : ℂ) / (s : ℂ)) := sub_eq_zero.mp (by
    simpa only [add_zero] using tendsto_nhds_unique ((hhoriz.add hright).sub hleft)
      (tendsto_const_nhds.congr fun M ↦ (hrect M).symm))
  have hphi_val : mlPosPhi β (Real.log s : ℂ) / (s : ℂ) =
      (((β * (s - 1))⁻¹ - s ^ (β - 1) / (s ^ β - 1) : ℝ) : ℂ) := by
    have hw0 : (Real.log s : ℂ) ≠ 0 := fun hlog ↦ by
      have hr := congrArg Complex.re hlog
      rw [Complex.ofReal_re, Complex.zero_re] at hr; linarith [Real.log_pos hs]
    have hew : Complex.exp (Real.log s : ℂ) = (s : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hs0]
    have heβw : Complex.exp ((β : ℂ) * (Real.log s : ℂ)) = ((s ^ β : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hs0, mul_comm]
    have hpow : s ^ β / s = s ^ (β - 1) := by rw [Real.rpow_sub hs0, Real.rpow_one]
    have hr_eq : ((1 / β) * (s / (s - 1)) - s ^ β / (s ^ β - 1)) / s =
        (β * (s - 1))⁻¹ - s ^ (β - 1) / (s ^ β - 1) := by
      rw [← hpow]
      field_simp [hβ0.ne', hs0.ne', (show s - 1 ≠ 0 by linarith),
        sub_ne_zero.mpr (Real.one_lt_rpow hs hβ0).ne']
    dsimp only [mlPosPhi]; rw [ite_eq_right hw0, hew, heβw]
    simpa only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_one] using congrArg ((↑) : ℝ → ℂ) hr_eq
  rw [hphi_val] at heq_c
  have hc_cancel : (Real.sin (π * β) : ℂ) * ((∫ x : ℝ, h x : ℝ) : ℂ) =
      (π : ℂ) * (((β * (s - 1))⁻¹ - s ^ (β - 1) / (s ^ β - 1) : ℝ) : ℂ) :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by linear_combination heq_c)
  have hr := congrArg Complex.re hc_cancel
  rw [← Complex.ofReal_mul, Complex.ofReal_re, ← Complex.ofReal_mul, Complex.ofReal_re] at hr
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    setIntegral_univ, integral_congr_ae (ae_of_all _ hcov_eq), integral_const_mul]
  calc (Real.sin (π * β) / π) * ∫ x : ℝ, h x
      = (Real.sin (π * β) * ∫ x : ℝ, h x) / π := by ring
    _ = (π * ((β * (s - 1))⁻¹ - s ^ (β - 1) / (s ^ β - 1))) / π := by rw [hr]
    _ = (β * (s - 1))⁻¹ - s ^ (β - 1) / (s ^ β - 1) := by field_simp [Real.pi_ne_zero]

/-- Positive-axis Stieltjes spectral representation for `Real.mittagLefflerOne β (t ^ β)`:
for `0 < β < 1` and `0 ≤ t`,
$$E_{\beta, 1}(t^\beta) = \frac{1}{\beta} e^t -
  \int_0^\infty e^{-t r} K_\beta^+(r)\,dr.$$ -/
theorem mittagLefflerOne_rpow_eq_exp_sub_integral {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 ≤ t) :
    mittagLefflerOne β (t ^ β) =
      β⁻¹ * Real.exp t -
        ∫ r in Ioi (0 : ℝ), Real.exp (-t * r) * mittagLefflerSpectralKernel β r := by
  let hI : ℝ → ℝ := fun u ↦
    ∫ r in Ioi (0 : ℝ), Real.exp (-u * r) * mittagLefflerSpectralKernel β r
  let g : ℝ → ℝ := fun u ↦ β⁻¹ * Real.exp u - hI u
  have hK_int := integrableOn_mittagLefflerSpectralKernel hβ0 hβ1
  have hK_meas : Measurable (mittagLefflerSpectralKernel β) :=
    measurable_mittagLefflerSpectralKernel β
  have hhI_cont : ContinuousOn hI (Ici 0) := continuousOn_of_dominated
    (fun _ _ ↦ (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hK_int.1)
    (fun u hu ↦ (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr ↦ by
      have hKnn := mittagLefflerSpectralKernel_nonneg hβ0 hβ1 (mem_Ioi.mp hr)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hKnn)]
      exact mul_le_of_le_one_left hKnn
        (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp hu, (mem_Ioi.mp hr).le]))))
    hK_int (ae_of_all _ fun _ ↦
      ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul
        continuous_const).continuousOn)
  have hg_cont : ContinuousOn g (Ici 0) :=
    (continuousOn_const.mul Real.continuous_exp.continuousOn).sub hhI_cont
  have hg_lap : ∀ s : ℝ, 1 < s →
      IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * g u) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * g u) = s ^ (β - 1) / (s ^ β - 1) := by
    intro s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs; have hs1 : 0 < s - 1 := sub_pos.mpr hs
    have hint_h : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * hI u) (Ioi 0) := by
      refine ((integrableOn_exp_neg_mul_Ioi hs0).mul_const
        (∫ r in Ioi (0 : ℝ), mittagLefflerSpectralKernel β r)).mono'
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
          ((hhI_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hnn : 0 ≤ hI u := setIntegral_nonneg measurableSet_Ioi fun r hr ↦
        mul_nonneg (Real.exp_pos _).le (mittagLefflerSpectralKernel_nonneg hβ0 hβ1 (mem_Ioi.mp hr))
      have hle : hI u ≤ ∫ r in Ioi (0 : ℝ), mittagLefflerSpectralKernel β r :=
        setIntegral_mono_on
          (integrableOn_exp_neg_mul_mittagLefflerSpectralKernel hβ0 hβ1 (mem_Ioi.mp hu).le)
          hK_int measurableSet_Ioi fun r hr ↦ mul_le_of_le_one_left
            (mittagLefflerSpectralKernel_nonneg hβ0 hβ1 (mem_Ioi.mp hr))
            (Real.exp_le_one_iff.mpr (by nlinarith [(mem_Ioi.mp hu).le, (mem_Ioi.mp hr).le]))
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn), neg_mul]
      exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    let F : ℝ → ℝ → ℝ := fun u r ↦ Real.exp (-(s + r) * u) * mittagLefflerSpectralKernel β r
    have hprod_int : Integrable (Function.uncurry F)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hm : Measurable (Function.uncurry F) :=
        (Real.measurable_exp.comp
          ((measurable_const.add measurable_snd).neg.mul measurable_fst)).mul
          (hK_meas.comp measurable_snd)
      rw [integrable_prod_iff' hm.aestronglyMeasurable]
      refine ⟨(ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr ↦
          IntegrableOn.congr_fun
            ((integrableOn_exp_neg_mul_Ioi (by linarith [mem_Ioi.mp hr] : 0 < s + r)).mul_const _)
            (fun _ _ ↦ by dsimp only [Function.uncurry_apply_pair, F]; rw [neg_mul])
            measurableSet_Ioi),
        (integrableOn_mittagLefflerSpectralKernel_div_add hβ0 hβ1 hs0).congr
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr ↦ by
            dsimp only
            have hc : (∫ u in Ioi (0 : ℝ), ‖Function.uncurry F (u, r)‖) =
                (∫ u in Ioi (0 : ℝ), Real.exp (-((s + r) * u))) *
                  mittagLefflerSpectralKernel β r := by
              rw [← integral_mul_const]
              refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
              dsimp only [Function.uncurry_apply_pair, F]
              rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
                (mittagLefflerSpectralKernel_nonneg hβ0 hβ1 (mem_Ioi.mp hr))), neg_mul]
            rw [hc, integral_exp_neg_mul_Ioi (by linarith [mem_Ioi.mp hr] : 0 < s + r),
              inv_mul_eq_div]))⟩
    have hhI_val : (∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * hI u) =
        (β * (s - 1))⁻¹ - s ^ (β - 1) / (s ^ β - 1) := by
      have hlhs : (∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * hI u) =
          ∫ u in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), F u r :=
        setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
          dsimp only [hI, F]; rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hlhs, integral_integral_swap hprod_int,
        ← integral_mittagLefflerSpectralKernel_div_add hβ0 hβ1 hs]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      dsimp only [F]; rw [integral_mul_const, show (∫ u in Ioi (0 : ℝ), Real.exp (-(s + r) * u)) =
        (s + r)⁻¹ by simpa only [neg_mul] using
          integral_exp_neg_mul_Ioi (by linarith [mem_Ioi.mp hr] : 0 < s + r), inv_mul_eq_div]
    have hexp_eq : (fun u : ℝ ↦ Real.exp (-s * u) * (β⁻¹ * Real.exp u)) =
        fun u : ℝ ↦ β⁻¹ * Real.exp (-((s - 1) * u)) := by
      ext u; rw [← mul_assoc, mul_comm (Real.exp (-s * u)) β⁻¹, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hexp_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * (β⁻¹ * Real.exp u)) (Ioi 0) :=
      hexp_eq ▸ (integrableOn_exp_neg_mul_Ioi hs1).const_mul β⁻¹
    rw [show (fun u : ℝ ↦ Real.exp (-s * u) * g u) =
        fun u ↦ Real.exp (-s * u) * (β⁻¹ * Real.exp u) - Real.exp (-s * u) * hI u from
      funext fun _ ↦ by dsimp only [g]; ring]
    refine ⟨hexp_int.sub hint_h, ?_⟩
    rw [integral_sub hexp_int hint_h, hhI_val, hexp_eq, integral_const_mul,
      integral_exp_neg_mul_Ioi hs1, ← mul_inv, mul_comm β]; ring
  have hbound : ∀ n : ℕ, |(1 : ℝ)| < ((2 : ℝ) + n) ^ β := fun n ↦ by
    rw [abs_one]; exact Real.one_lt_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hβ0
  have h1_base : IntegrableOn (fun u : ℝ ↦
      Real.exp (-(2 : ℝ) * u) * mittagLefflerOne β (u ^ β)) (Ioi 0) := by
    simpa only [one_mul] using
      integrableOn_exp_neg_mul_mittagLefflerOne (w := 1) hβ0 (by norm_num : (0 : ℝ) < 2)
        (by simpa using hbound 0)
  have hdiff_int : IntegrableOn (fun u : ℝ ↦
      Real.exp (-((2 : ℝ) * u)) • (mittagLefflerOne β (u ^ β) - g u)) (Ioi 0) :=
    IntegrableOn.congr_fun (h1_base.sub (hg_lap 2 one_lt_two).1)
      (fun _ _ ↦ by simp only [Pi.sub_apply, smul_eq_mul, neg_mul]; ring) measurableSet_Ioi
  have hdiff_lap : ∀ n : ℕ, (∫ u in Ioi (0 : ℝ), Real.exp (-(((2 : ℝ) + n) * u)) •
      (mittagLefflerOne β (u ^ β) - g u)) = 0 := fun n ↦ by
    have hs : 1 < (2 : ℝ) + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs0 : 0 < (2 : ℝ) + n := lt_trans zero_lt_one hs
    have h1_int : IntegrableOn (fun u : ℝ ↦
        Real.exp (-((2 : ℝ) + n) * u) * mittagLefflerOne β (u ^ β)) (Ioi 0) := by
      simpa only [one_mul] using
        integrableOn_exp_neg_mul_mittagLefflerOne (w := 1) hβ0 hs0 (hbound n)
    have h1_val : (∫ u in Ioi (0 : ℝ), Real.exp (-((2 : ℝ) + n) * u) *
        mittagLefflerOne β (u ^ β)) = ((2 : ℝ) + n) ^ (β - 1) / (((2 : ℝ) + n) ^ β - 1) := by
      simpa only [one_mul] using integral_exp_neg_mul_mittagLefflerOne (w := 1) hβ0 hs0 (hbound n)
    have hcongr : (∫ u in Ioi (0 : ℝ), Real.exp (-(((2 : ℝ) + n) * u)) •
          (mittagLefflerOne β (u ^ β) - g u)) =
        ∫ u in Ioi (0 : ℝ), (Real.exp (-((2 : ℝ) + n) * u) * mittagLefflerOne β (u ^ β) -
          Real.exp (-((2 : ℝ) + n) * u) * g u) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp only [smul_eq_mul, neg_mul]; ring
    rw [hcongr, integral_sub h1_int (hg_lap _ hs).1, h1_val, (hg_lap _ hs).2, sub_self]
  have hae : (fun u : ℝ ↦ mittagLefflerOne β (u ^ β)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] g :=
    (ae_eq_zero_of_laplace_eq_zero_nat hdiff_int hdiff_lap).mono fun _ hu ↦ sub_eq_zero.mp hu
  have hL_cont : ContinuousOn (fun u : ℝ ↦ mittagLefflerOne β (u ^ β)) (Ici 0) :=
    (contDiff_mittagLefflerOne hβ0).continuous.comp_continuousOn
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hβ0.le)
  have hIoi : ∀ u > 0, mittagLefflerOne β (u ^ β) = g u := fun u hu ↦
    eq_of_continuousOn_Ioi_of_ae_eq (hL_cont.mono Ioi_subset_Ici_self)
      (hg_cont.mono Ioi_subset_Ici_self) hae hu
  rcases ht.eq_or_lt with rfl | htpos
  · exact tendsto_nhds_unique
      ((hL_cont.continuousWithinAt (mem_Ici.mpr le_rfl)).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      (((hg_cont.continuousWithinAt (mem_Ici.mpr le_rfl)).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr'
        (eventually_nhdsWithin_of_forall fun u hu ↦ (hIoi u hu).symm))
  · exact hIoi t htpos

/-- Positive-axis Stieltjes representation and integrability for the derivative
$\frac{d}{dz} E_{\beta, 1}(\mu z^\beta) = \mu z^{\beta - 1} E_{\beta, \beta}(\mu z^\beta)$
when `0 < β < 1`, `0 < μ`, and `0 < z`. -/
theorem deriv_mittagLefflerOne_rpow_stieltjes {β μ z : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hμ : 0 < μ) (hz : 0 < z) :
    let c : ℝ := μ ^ (1 / β)
    μ * z ^ (β - 1) * mittagLeffler β β (μ * z ^ β) =
      (c / β) * Real.exp (c * z) +
        ∫ r in Ioi (0 : ℝ),
          c * r * Real.exp (-c * z * r) * mittagLefflerSpectralKernel β r ∧
    IntegrableOn
      (fun r ↦ c * r * Real.exp (-c * z * r) * mittagLefflerSpectralKernel β r) (Ioi 0) := by
  intro c
  have hc : 0 < c := Real.rpow_pos_of_pos hμ _
  have hcβ : c ^ β = μ := by
    dsimp only [c]; rw [← Real.rpow_mul hμ.le, one_div_mul_cancel hβ0.ne', Real.rpow_one]
  have hK_int := integrableOn_mittagLefflerSpectralKernel hβ0 hβ1
  let F : ℝ → ℝ → ℝ := fun x r ↦ Real.exp (-c * x * r) * mittagLefflerSpectralKernel β r
  let F' : ℝ → ℝ → ℝ := fun x r ↦ -c * r * Real.exp (-c * x * r) * mittagLefflerSpectralKernel β r
  have hF_meas : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun _ ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul hK_int.1
  have hF_int : Integrable (F z) (volume.restrict (Ioi 0)) :=
    IntegrableOn.congr_fun (integrableOn_exp_neg_mul_mittagLefflerSpectralKernel hβ0 hβ1
      (mul_nonneg hc.le hz.le)) (fun _ _ ↦ by dsimp only [F]; ring_nf) measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hK_int.1
  have h_bound : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ x ∈ Metric.ball z (z / 2), ‖F' x r‖ ≤ (2 / z) * mittagLefflerSpectralKernel β r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr x hx
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hxz : z / 2 < x := by rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hx; linarith
    have hrexp : c * r * Real.exp (-c * x * r) ≤ 2 / z := by
      have h1 : c * (z / 2) * r ≤ Real.exp (c * (z / 2) * r) := by
        linarith [Real.add_one_le_exp (c * (z / 2) * r)]
      have h2 : c * r * Real.exp (-c * (z / 2) * r) ≤ 2 / z := by
        rw [show -c * (z / 2) * r = -(c * (z / 2) * r) by ring, Real.exp_neg,
          ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        exact (show c * r = (2 / z) * (c * (z / 2) * r) by field_simp [hz.ne']).symm ▸
          mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : Real.exp (-c * x * r) ≤ Real.exp (-c * (z / 2) * r) := Real.exp_le_exp.mpr
        (by rw [neg_mul, neg_mul, neg_mul, neg_mul, neg_le_neg_iff]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxz.le hc.le) hr0.le)
      exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h2
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hc, abs_of_pos hr0,
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (mittagLefflerSpectralKernel_nonneg hβ0 hβ1 hr0)]
    exact mul_le_mul_of_nonneg_right hrexp (mittagLefflerSpectralKernel_nonneg hβ0 hβ1 hr0)
  have h_diff : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ x ∈ Metric.ball z (z / 2), HasDerivAt (fun w ↦ F w r) (F' x r) x := by
    filter_upwards with r x _
    have hm : HasDerivAt (fun w : ℝ ↦ -c * w * r) (-c * r) x := by
      simpa [mul_assoc] using ((hasDerivAt_id x).const_mul (-c)).mul_const r
    exact (((Real.hasDerivAt_exp _).comp x hm).mul_const
      (mittagLefflerSpectralKernel β r)).congr_deriv (by dsimp only [F']; ring)
  obtain ⟨_, hd_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z (half_pos hz)) hF_meas hF_int hF'_meas h_bound
    (hK_int.const_mul (2 / z)) h_diff
  have hd_exp : HasDerivAt (fun x : ℝ ↦ β⁻¹ * Real.exp (c * x)) ((c / β) * Real.exp (c * z)) z := by
    have hm : HasDerivAt (fun x : ℝ ↦ c * x) c z := by simpa using (hasDerivAt_id z).const_mul c
    exact (((Real.hasDerivAt_exp _).comp z hm).const_mul β⁻¹).congr_deriv (by ring)
  have hev : (fun x : ℝ ↦ mittagLefflerOne β (μ * x ^ β)) =ᶠ[𝓝 z]
      fun x : ℝ ↦ β⁻¹ * Real.exp (c * x) -
        ∫ r in Ioi (0 : ℝ), Real.exp (-c * x * r) * mittagLefflerSpectralKernel β r := by
    filter_upwards [Ioi_mem_nhds hz] with x hx
    rw [← show (c * x) ^ β = μ * x ^ β by rw [Real.mul_rpow hc.le (mem_Ioi.mp hx).le, hcβ],
      mittagLefflerOne_rpow_eq_exp_sub_integral hβ0 hβ1 (mul_nonneg hc.le (mem_Ioi.mp hx).le)]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_; ring_nf
  have huniq := (Real.hasDerivAt_mittagLefflerOne_mul_rpow hβ0 μ hz).unique
    ((hd_exp.sub hd_int).congr_of_eventuallyEq hev)
  have hneg : -(∫ r in Ioi (0 : ℝ), F' z r) =
      ∫ r in Ioi (0 : ℝ), c * r * Real.exp (-c * z * r) * mittagLefflerSpectralKernel β r := by
    rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      dsimp only [F']; ring
  refine ⟨by linarith, ?_⟩
  exact IntegrableOn.congr_fun
    ((hK_int.const_mul (2 / z)).mono' hF'_meas (by
      filter_upwards [h_bound] with r hr; exact hr z (Metric.mem_ball_self (half_pos hz)))).neg
    (fun _ _ ↦ by dsimp only [F', Pi.neg_apply]; ring) measurableSet_Ioi

end PositiveStieltjes

/-! ### 3. Concrete Witness -/

/-- Concrete half-order witness verifying `mittagLefflerSpectralKernel (1 / 2) 1 = (2 * π)⁻¹`,
strict monotonicity of `mittagLefflerOne (1 / 2)`, and the Stieltjes representation at `t = 0`. -/
theorem mittagLefflerStieltjes_half_witness :
    mittagLefflerSpectralKernel (1 / 2) 1 = (2 * π)⁻¹ ∧
      mittagLefflerOne (1 / 2) 0 < mittagLefflerOne (1 / 2) 1 ∧
      ∫ r in Ioi (0 : ℝ), mittagLefflerSpectralKernel (1 / 2) r = 1 := by
  have h12 : mittagLefflerSpectralKernel (1 / 2) 1 = (2 * π)⁻¹ := by
    rw [mittagLefflerSpectralKernel_def, show π * (1 / 2 : ℝ) = π / 2 by ring,
      Real.sin_pi_div_two, Real.cos_pi_div_two, Real.one_rpow, Real.one_rpow, Real.one_rpow]
    ring
  have hmono := mittagLefflerOne_strictMonoOn (α := 1 / 2) (by norm_num)
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one
  have hint0 := mittagLefflerOne_rpow_eq_exp_sub_integral (β := 1 / 2) (t := 0)
    (by norm_num) (by norm_num) le_rfl
  rw [Real.zero_rpow (by norm_num), mittagLefflerOne_zero, Real.exp_zero] at hint0
  have hint_eq : (∫ r in Ioi (0 : ℝ), mittagLefflerSpectralKernel (1 / 2) r) = 1 := by
    have hcongr : (∫ r in Ioi (0 : ℝ), Real.exp (-(0 : ℝ) * r) *
          mittagLefflerSpectralKernel (1 / 2) r) =
        ∫ r in Ioi (0 : ℝ), mittagLefflerSpectralKernel (1 / 2) r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_; simp
    rw [hcongr] at hint0
    linarith [show ((1 / 2 : ℝ)⁻¹ : ℝ) * 1 = 2 by norm_num]
  exact ⟨h12, hmono, hint_eq⟩

end Real
