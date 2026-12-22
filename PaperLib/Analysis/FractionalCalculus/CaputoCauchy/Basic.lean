module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial

/-!
# Mittag-Leffler Calculus, Caputo Eigenfunctions, and Negative-Axis Bounds

Develops fractional calculus identities and negative-axis bounds for Mittag-Leffler kernels
supporting Caputo Cauchy problems, building on
`PaperLib.Analysis.SpecialFunctions.MittagLeffler`,
`PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay`,
`PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial`, and
`PaperLib.Analysis.SpecialFunctions.RiemannLiouville`:

1. **Power-kernel differentiation and Riemann-Liouville action**: for $\alpha, \beta > 0$,
   $w \in \mathbb{R}$, and $t > 0$,
   $$\frac{\mathrm{d}}{\mathrm{d}t}\bigl(t^\alpha E_{\alpha, \alpha + 1}(w t^\alpha)\bigr) =
     t^{\alpha - 1} E_{\alpha, \alpha}(w t^\alpha), \qquad
     I_{0^+}^\beta \bigl(s \mapsto s^{\alpha - 1} E_{\alpha, \alpha}(w s^\alpha)\bigr)(t) =
     t^{\alpha + \beta - 1} E_{\alpha, \alpha + \beta}(w t^\alpha),$$
   together with the $\beta = 1$ integration formula on $[0, \infty)$.
2. **Caputo fractional eigenfunctions**: for $0 < \rho < 1$, $w \in \mathbb{R}$, and $t > 0$,
   $${}^C D_{0^+}^\rho \bigl(s \mapsto E_\rho(w s^\rho)\bigr)(t) = w E_\rho(w t^\rho), \qquad
     {}^C D_{0^+}^\rho \bigl(s \mapsto s^\rho E_{\rho, \rho + 1}(w s^\rho)\bigr)(t) =
     E_\rho(w t^\rho).$$
3. **Negative-axis bounds**: for $0 < \rho \le 1$, two-sided $O((1 + t)^{-1})$ comparability
   $c / (1 + t) \le E_{\rho, \rho + 1}(-t) \le C / (1 + t)$ and uniform boundedness of
   $t E_{\rho, \rho}(-t)$ on $[0, \infty)$, together with concrete $\rho = 1$, $w = 0$, and
   critical-threshold sharpness witnesses.

## Main declarations

- `PaperLib.Real.hasDerivAt_rpow_mul_mittagLeffler_add_one`: differentiation of
  $t \mapsto t^\alpha E_{\alpha, \alpha + 1}(w t^\alpha)$ on $(0, \infty)$.
- `PaperLib.Real.riemannLiouvilleIntegrable_rpow_mul_mittagLeffler_self`,
  `PaperLib.Real.riemannLiouvilleIntegral_rpow_mul_mittagLeffler_self`,
  `PaperLib.Real.riemannLiouvilleIntegral_rpow_mul_mittagLeffler_self_of_nonneg`,
  `PaperLib.Real.integrableOn_rpow_mul_mittagLeffler_self`,
  `PaperLib.Real.integral_rpow_mul_mittagLeffler_self`: Riemann-Liouville and Lebesgue
  integrability, exact evaluation for $t > 0$ (and $t \ge 0$ when $\alpha + \beta \ne 1$), and
  $\beta = 1$ integral specialization.
- `PaperLib.Real.caputoDeriv_mittagLefflerOne_mul_rpow`,
  `PaperLib.Real.caputoDeriv_rpow_mul_mittagLeffler_add_one`: Caputo fractional derivative
  evaluations for $E_\rho(w t^\rho)$ and $t^\rho E_{\rho, \rho + 1}(w t^\rho)$.
- `PaperLib.Real.exists_two_sided_mittagLeffler_add_one_neg_bound`,
  `PaperLib.Real.exists_abs_mul_mittagLeffler_self_neg_le`: two-sided $O((1 + t)^{-1})$ bounds
  for $E_{\rho, \rho + 1}(-t)$ and uniform bound for $|t E_{\rho, \rho}(-t)|$ on $[0, \infty)$.
- `PaperLib.Real.integral_exp_mul_eq_rpow_mul_mittagLeffler_one_two`,
  `PaperLib.Real.caputoDeriv_rpow_mul_mittagLeffler_add_one_zero`,
  `PaperLib.Real.caputoDeriv_one_mittagLefflerOne_ne`,
  `PaperLib.Real.not_riemannLiouvilleIntegral_rpow_mul_mittagLeffler_self_zero`,
  `PaperLib.Real.not_exists_two_sided_mittagLeffler_add_one_neg_bound_two`,
  `PaperLib.Real.not_exists_abs_mul_mittagLeffler_self_neg_le_two`: concrete positive and
  sharpness witnesses.

## References

* O. T. Muhiddinova, *Inverse problem for a subdiffusion equation with the Caputo derivative*,
  arXiv:2204.00355 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set _root_.Real
open scoped Real

namespace PaperLib.Real

/-! ### Power-Kernel Differentiation and Riemann-Liouville Action -/

/-- Differentiation of the shifted Mittag-Leffler power kernel on $(0, \infty)$: for $\alpha > 0$,
$w \in \mathbb{R}$, and $t > 0$,
$\frac{\mathrm{d}}{\mathrm{d}t}\bigl(t^\alpha E_{\alpha, \alpha + 1}(w t^\alpha)\bigr) =
t^{\alpha - 1} E_{\alpha, \alpha}(w t^\alpha)$. -/
theorem hasDerivAt_rpow_mul_mittagLeffler_add_one {α t : ℝ} (hα : 0 < α) (w : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s ^ α * mittagLeffler α (α + 1) (w * s ^ α))
      (t ^ (α - 1) * mittagLeffler α α (w * t ^ α)) t := by
  have hd := hasDerivAt_rpow_mul_prabhakar hα (α + 1) 1 w ht
  have hfun : (fun s : ℝ ↦ s ^ ((α + 1) - 1) * prabhakar α (α + 1) 1 (w * s ^ α)) =
      fun s : ℝ ↦ s ^ α * mittagLeffler α (α + 1) (w * s ^ α) := by
    ext s
    rw [add_sub_cancel_right, prabhakar_one_gamma]
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  rw [show α + 1 - 2 = α - 1 by ring, add_sub_cancel_right, prabhakar_one_gamma]

private lemma integrableOn_sub_rpow_mul_rpow_Ioo {β γ t : ℝ}
    (hβ : 0 < β) (hγ : -1 < γ) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (β - 1) / Real.Gamma β) * s ^ γ) (Ioo 0 t) := by
  let m : ℝ := t / 2
  have hm0 : 0 < m := half_pos ht
  have hmt : m < t := half_lt_self ht
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ ((t - s) ^ (β - 1) / Real.Gamma β) * s ^ γ) (volume.restrict (Ioo 0 t)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).div_const _).mul
      (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (mem_Ioo.mp hs).1.ne')
  have h1 : IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (β - 1) / Real.Gamma β) * s ^ γ)
      (Ioc 0 m) := by
    have hpow : IntegrableOn (fun s : ℝ ↦ s ^ γ) (Ioo 0 m) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hm0.le).mp
        (intervalIntegral.intervalIntegrable_rpow' hγ)
    have hcont : ContinuousOn (fun s : ℝ ↦ |(t - s) ^ (β - 1) / Real.Gamma β|) (Icc 0 m) :=
      ((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (show t - s ≠ 0 by linarith [(mem_Icc.mp hs).2, hmt])).div_const _).abs
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hIoo : IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (β - 1) / Real.Gamma β) * s ^ γ)
        (Ioo 0 m) := by
      refine (hpow.const_mul (max M 0)).mono' (hmeas.mono_set (Ioo_subset_Ioo_right hmt.le)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs0 : 0 < s := (mem_Ioo.mp hs).1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
      have hbd := hM s (Ioo_subset_Icc_self hs)
      rw [Real.norm_eq_abs, abs_abs] at hbd
      exact mul_le_mul_of_nonneg_right (hbd.trans (le_max_left _ _))
        (Real.rpow_nonneg hs0.le _)
    exact hIoo.congr_set_ae Ioo_ae_eq_Ioc.symm
  have h2 : IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (β - 1) / Real.Gamma β) * s ^ γ)
      (Ioo m t) := by
    have hsub_int : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (β - 1)) volume m t := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β - 1)) volume 0 (t - m) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      simpa [sub_self] using (h0.comp_sub_left t).symm
    have hpow : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (β - 1) / Real.Gamma β) (Ioo m t) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hmt.le).mp hsub_int).div_const _
    have hcont : ContinuousOn (fun s : ℝ ↦ |s ^ γ|) (Icc m t) :=
      (ContinuousOn.rpow_const continuousOn_id
        fun s hs ↦ Or.inl (show s ≠ 0 by linarith [(mem_Icc.mp hs).1, hm0])).abs
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine (hpow.const_mul (max M 0)).mono' (hmeas.mono_set (Ioo_subset_Ioo_left hm0.le)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr (mem_Ioo.mp hs).2
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (div_pos (Real.rpow_pos_of_pos hts _) hG)]
    have hbd := hM s (Ioo_subset_Icc_self hs)
    rw [Real.norm_eq_abs, abs_abs] at hbd
    calc (t - s) ^ (β - 1) / Real.Gamma β * |s ^ γ|
        ≤ (t - s) ^ (β - 1) / Real.Gamma β * max M 0 :=
          mul_le_mul_of_nonneg_left (hbd.trans (le_max_left _ _)) (by positivity)
      _ = max M 0 * ((t - s) ^ (β - 1) / Real.Gamma β) := mul_comm _ _
  refine (h1.union h2).mono_set fun s hs ↦ ?_
  rcases le_or_gt s m with hsm | hms
  · exact Or.inl ⟨hs.1, hsm⟩
  · exact Or.inr ⟨hms, hs.2⟩

/-- Riemann-Liouville integrability of the Mittag-Leffler power kernel
$s \mapsto s^{\alpha - 1} E_{\alpha, \alpha}(w s^\alpha)$ on $(0, t)$ for all $\alpha, \beta > 0$,
$w \in \mathbb{R}$, and $t \ge 0$. -/
theorem riemannLiouvilleIntegrable_rpow_mul_mittagLeffler_self {α β t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (w : ℝ) (ht : 0 ≤ t) :
    MeasureTheory.RiemannLiouvilleIntegrable β 0
      (fun s : ℝ ↦ s ^ (α - 1) * mittagLeffler α α (w * s ^ α)) t := by
  rcases ht.eq_or_lt with rfl | hpos
  · exact MeasureTheory.riemannLiouvilleIntegrable_of_le le_rfl _
  · rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
    have hcont : ContinuousOn (fun s : ℝ ↦ mittagLeffler α α (w * s ^ α)) (Icc 0 t) :=
      (contDiff_mittagLeffler hα α).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hbase := integrableOn_sub_rpow_mul_rpow_Ioo hβ (by linarith : -1 < α - 1) hpos
    have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ ((t - s) ^ (β - 1) / Real.Gamma β) •
        (s ^ (α - 1) * mittagLeffler α α (w * s ^ α))) (volume.restrict (Ioo 0 t)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).div_const _).smul ?_)
      exact (ContinuousOn.rpow_const continuousOn_id
        fun s hs ↦ Or.inl (mem_Ioo.mp hs).1.ne').mul (hcont.mono Ioo_subset_Icc_self)
    refine (hbase.const_mul (max M 0)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs0 : 0 < s := hs.1
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (div_pos (Real.rpow_pos_of_pos hts _) hG),
      abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    have hbd := (hM s (Ioo_subset_Icc_self hs)).trans (le_max_left M 0)
    rw [Real.norm_eq_abs] at hbd
    calc (t - s) ^ (β - 1) / Real.Gamma β * (s ^ (α - 1) * |mittagLeffler α α (w * s ^ α)|)
        ≤ (t - s) ^ (β - 1) / Real.Gamma β * (s ^ (α - 1) * max M 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hs0.le _))
            (by positivity)
      _ = max M 0 * ((t - s) ^ (β - 1) / Real.Gamma β * s ^ (α - 1)) := by ring

private lemma mlKernelTerm_eq_on {α β w t s : ℝ} (hs : 0 < s) (n : ℕ) :
    ((t - s) ^ (β - 1) / Real.Gamma β) *
        (s ^ (α - 1) * ((w * s ^ α) ^ n / Real.Gamma (α * n + α))) =
      (w ^ n / Real.Gamma (α * n + α)) *
        (((t - s) ^ (β - 1) / Real.Gamma β) * s ^ (α * n + α - 1)) := by
  rw [mul_pow, ← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs.le]
  have hpow : s ^ (α - 1) * s ^ (α * (n : ℝ)) = s ^ (α * (n : ℝ) + α - 1) := by
    rw [← Real.rpow_add hs]; congr 1; ring
  linear_combination ((t - s) ^ (β - 1) / Real.Gamma β) *
    (w ^ n / Real.Gamma (α * n + α)) * hpow

private lemma integral_mlKernelTerm_Ioo {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (w : ℝ)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (∫ s in Ioo (0 : ℝ) t, ((t - s) ^ (β - 1) / Real.Gamma β) *
        (s ^ (α - 1) * ((w * s ^ α) ^ n / Real.Gamma (α * n + α)))) =
      t ^ (α + β - 1) * ((w * t ^ α) ^ n / Real.Gamma (α * n + (α + β))) := by
  have hpos : 0 < α * (n : ℝ) + α := by positivity
  have hG_ne : Real.Gamma (α * (n : ℝ) + α) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ mlKernelTerm_eq_on hs.1 n,
    integral_const_mul]
  have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow hβ
    (by nlinarith [Nat.cast_nonneg (α := ℝ) n] : -1 < α * n + α - 1) ht
  rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
  have hrl' : (∫ s in Ioo (0 : ℝ) t, ((t - s) ^ (β - 1) / Real.Gamma β) * s ^ (α * n + α - 1)) =
      Real.Gamma (α * n + α) / Real.Gamma (α * n + (α + β)) * t ^ (α * n + (α + β - 1)) := by
    simpa only [sub_zero, smul_eq_mul, show α * (n : ℝ) + α - 1 + 1 = α * n + α by ring,
      show β + (α * (n : ℝ) + α - 1) + 1 = α * n + (α + β) by ring,
      show β + (α * (n : ℝ) + α - 1) = α * n + (α + β - 1) by ring,
      show α * (n : ℝ) + (α + β - 1) + 1 = α * n + (α + β) by ring] using hrl
  rw [hrl', mul_pow, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.le,
    show t ^ (α * (n : ℝ) + (α + β - 1)) = t ^ (α + β - 1) * t ^ (α * (n : ℝ)) by
      rw [← Real.rpow_add ht]; congr 1; ring]
  field_simp [hG_ne]

/-- Riemann-Liouville fractional integral of the Mittag-Leffler power kernel on $(0, \infty)$: for
$\alpha, \beta > 0$, $w \in \mathbb{R}$, and $t > 0$,
$I_{0^+}^\beta \bigl(s \mapsto s^{\alpha - 1} E_{\alpha, \alpha}(w s^\alpha)\bigr)(t) =
t^{\alpha + \beta - 1} E_{\alpha, \alpha + \beta}(w t^\alpha)$. -/
theorem riemannLiouvilleIntegral_rpow_mul_mittagLeffler_self {α β t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (w : ℝ) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral β 0
        (fun s : ℝ ↦ s ^ (α - 1) * mittagLeffler α α (w * s ^ α)) t =
      t ^ (α + β - 1) * mittagLeffler α (α + β) (w * t ^ α) := by
  let F : ℕ → ℝ → ℝ := fun n s ↦ ((t - s) ^ (β - 1) / Real.Gamma β) *
    (s ^ (α - 1) * ((w * s ^ α) ^ n / Real.Gamma (α * n + α)))
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioo 0 t) := fun n ↦ by
    have hbase := integrableOn_sub_rpow_mul_rpow_Ioo hβ
      (by nlinarith [Nat.cast_nonneg (α := ℝ) n] : -1 < α * n + α - 1) ht
    exact IntegrableOn.congr_fun (hbase.const_mul (w ^ n / Real.Gamma (α * n + α)))
      (fun s hs ↦ (mlKernelTerm_eq_on hs.1 n).symm) measurableSet_Ioo
  have hsum_norm : Summable fun n : ℕ ↦ ∫ s in Ioo (0 : ℝ) t, ‖F n s‖ := by
    refine ((hasSum_mittagLeffler hα (α + β) (|w| * t ^ α)).summable.mul_left
      (t ^ (α + β - 1))).congr fun n ↦ ?_
    rw [← integral_mlKernelTerm_Ioo hα hβ |w| ht n]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs0 : 0 < s := hs.1
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    have hGα : 0 < Real.Gamma (α * n + α) := Real.Gamma_pos_of_pos (by positivity)
    dsimp only [F]
    symm
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div, abs_pow, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hGβ,
      abs_of_pos (Real.rpow_pos_of_pos hs0 _),
      abs_of_nonneg (Real.rpow_nonneg hs0.le _),
      abs_of_pos hGα]
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hint_eq : MeasureTheory.riemannLiouvilleIntegral β 0
        (fun s : ℝ ↦ s ^ (α - 1) * mittagLeffler α α (w * s ^ α)) t =
      ∫ s in Ioo (0 : ℝ) t, ∑' n : ℕ, F n s := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    dsimp only [F]
    rw [smul_eq_mul, ← (hasSum_mittagLeffler hα α (w * s ^ α)).tsum_eq, ← tsum_mul_left,
      ← tsum_mul_left]
  have hsum_val : HasSum (fun n : ℕ ↦ ∫ s in Ioo (0 : ℝ) t, F n s)
      (t ^ (α + β - 1) * mittagLeffler α (α + β) (w * t ^ α)) := by
    rw [funext (integral_mlKernelTerm_Ioo hα hβ w ht)]
    exact (hasSum_mittagLeffler hα (α + β) (w * t ^ α)).mul_left _
  rw [hint_eq, htsum.unique hsum_val]

/-- Nonnegative-$t$ Riemann-Liouville action of the Mittag-Leffler power kernel when
$\alpha + \beta \ne 1$: for $\alpha, \beta > 0$ with $\alpha + \beta \ne 1$, $w \in \mathbb{R}$,
and $t \ge 0$,
$I_{0^+}^\beta \bigl(s \mapsto s^{\alpha - 1} E_{\alpha, \alpha}(w s^\alpha)\bigr)(t) =
t^{\alpha + \beta - 1} E_{\alpha, \alpha + \beta}(w t^\alpha)$. -/
theorem riemannLiouvilleIntegral_rpow_mul_mittagLeffler_self_of_nonneg {α β t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsum : α + β ≠ 1) (w : ℝ) (ht : 0 ≤ t) :
    MeasureTheory.riemannLiouvilleIntegral β 0
        (fun s : ℝ ↦ s ^ (α - 1) * mittagLeffler α α (w * s ^ α)) t =
      t ^ (α + β - 1) * mittagLeffler α (α + β) (w * t ^ α) := by
  rcases ht.eq_or_lt with rfl | hpos
  · rw [MeasureTheory.riemannLiouvilleIntegral_same,
      Real.zero_rpow (sub_ne_zero.mpr hsum), zero_mul]
  · exact riemannLiouvilleIntegral_rpow_mul_mittagLeffler_self hα hβ w hpos

/-- Open-interval integrability of the Mittag-Leffler power kernel
$\xi \mapsto \xi^{\alpha - 1} E_{\alpha, \alpha}(w \xi^\alpha)$ on $(0, t)$ for $\alpha > 0$,
$w \in \mathbb{R}$, and $t \ge 0$. -/
theorem integrableOn_rpow_mul_mittagLeffler_self {α t : ℝ} (hα : 0 < α) (w : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (fun ξ : ℝ ↦ ξ ^ (α - 1) * mittagLeffler α α (w * ξ ^ α)) (Set.Ioo 0 t) := by
  have h := riemannLiouvilleIntegrable_rpow_mul_mittagLeffler_self hα one_pos w ht
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h
  simpa only [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, one_smul] using h

/-- Antiderivative integral of the Mittag-Leffler power kernel: for $\alpha > 0$,
$w \in \mathbb{R}$, and $t \ge 0$,
$\int_{(0, t)} \xi^{\alpha - 1} E_{\alpha, \alpha}(w \xi^\alpha)\,\mathrm{d}\xi =
t^\alpha E_{\alpha, \alpha + 1}(w t^\alpha)$. -/
theorem integral_rpow_mul_mittagLeffler_self {α t : ℝ} (hα : 0 < α) (w : ℝ) (ht : 0 ≤ t) :
    ∫ ξ in Set.Ioo 0 t, ξ ^ (α - 1) * mittagLeffler α α (w * ξ ^ α) =
      t ^ α * mittagLeffler α (α + 1) (w * t ^ α) := by
  have h := riemannLiouvilleIntegral_rpow_mul_mittagLeffler_self_of_nonneg
    hα one_pos (by linarith : α + 1 ≠ 1) w ht
  simpa only [MeasureTheory.riemannLiouvilleIntegral_one, add_sub_cancel_right] using h

/-! ### Caputo Fractional Derivatives of Mittag-Leffler Kernels -/

/-- Caputo fractional eigenfunction identity for the one-parameter Mittag-Leffler kernel: for
$0 < \rho < 1$, $w \in \mathbb{R}$, and $t > 0$,
${}^C D_{0^+}^\rho \bigl(s \mapsto E_\rho(w s^\rho)\bigr)(t) = w E_\rho(w t^\rho)$. -/
theorem caputoDeriv_mittagLefflerOne_mul_rpow {ρ t : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (w : ℝ) (ht : 0 < t) :
    MeasureTheory.caputoDeriv ρ 0 (fun s : ℝ ↦ mittagLefflerOne ρ (w * s ^ ρ)) t =
      w * mittagLefflerOne ρ (w * t ^ ρ) := by
  rw [MeasureTheory.caputoDeriv_def]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0
        (deriv fun s : ℝ ↦ mittagLefflerOne ρ (w * s ^ ρ)) t =
      MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0
        (w • fun s : ℝ ↦ s ^ (ρ - 1) * mittagLeffler ρ ρ (w * s ^ ρ)) t := by
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    rw [(hasDerivAt_mittagLefflerOne_mul_rpow hρ0 w hs.1).deriv, Pi.smul_apply, smul_eq_mul,
      mul_assoc]
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_rpow_mul_mittagLeffler_self hρ0 (sub_pos.mpr hρ1) w ht,
    show ρ + (1 - ρ) - 1 = 0 by ring, Real.rpow_zero, one_mul,
    show ρ + (1 - ρ) = 1 by ring, ← mittagLefflerOne_def]

/-- Caputo fractional derivative of the Volterra Mittag-Leffler kernel: for $0 < \rho < 1$,
$w \in \mathbb{R}$, and $t > 0$,
${}^C D_{0^+}^\rho \bigl(s \mapsto s^\rho E_{\rho, \rho + 1}(w s^\rho)\bigr)(t) =
E_\rho(w t^\rho)$. -/
theorem caputoDeriv_rpow_mul_mittagLeffler_add_one {ρ t : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (w : ℝ) (ht : 0 < t) :
    MeasureTheory.caputoDeriv ρ 0
        (fun s : ℝ ↦ s ^ ρ * mittagLeffler ρ (ρ + 1) (w * s ^ ρ)) t =
      mittagLefflerOne ρ (w * t ^ ρ) := by
  rw [MeasureTheory.caputoDeriv_def]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0
        (deriv fun s : ℝ ↦ s ^ ρ * mittagLeffler ρ (ρ + 1) (w * s ^ ρ)) t =
      MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0
        (fun s : ℝ ↦ s ^ (ρ - 1) * mittagLeffler ρ ρ (w * s ^ ρ)) t :=
    MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦
      (hasDerivAt_rpow_mul_mittagLeffler_add_one hρ0 w hs.1).deriv
  rw [hcongr, riemannLiouvilleIntegral_rpow_mul_mittagLeffler_self hρ0 (sub_pos.mpr hρ1) w ht,
    show ρ + (1 - ρ) - 1 = 0 by ring, Real.rpow_zero, one_mul,
    show ρ + (1 - ρ) = 1 by ring, ← mittagLefflerOne_def]

/-! ### Negative-Axis Bounds for $E_{\rho, \rho + 1}(-t)$ and $t E_{\rho, \rho}(-t)$ -/

/-- Two-sided algebraic decay bounds for $E_{\rho, \rho + 1}(-t)$ on $[0, \infty)$: for
$0 < \rho \le 1$, there exist $c, C > 0$ such that for all $t \ge 0$,
$c / (1 + t) \le E_{\rho, \rho + 1}(-t) \le C / (1 + t)$. -/
theorem exists_two_sided_mittagLeffler_add_one_neg_bound {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      c / (1 + t) ≤ mittagLeffler ρ (ρ + 1) (-t) ∧
      mittagLeffler ρ (ρ + 1) (-t) ≤ C / (1 + t) := by
  have hρ2 : ρ < 2 := by linarith
  obtain ⟨C, hC, hup⟩ := exists_abs_mittagLeffler_add_one_neg_le_div_one_add hρ0 hρ2
  obtain ⟨M, hM, hML1⟩ := exists_abs_mittagLeffler_neg_le_div_one_add hρ0 hρ2 1
  let T : ℝ := max 1 (2 * M)
  have hT_ge1 : 1 ≤ T := le_max_left 1 (2 * M)
  have hT_ge2M : 2 * M ≤ T := le_max_right 1 (2 * M)
  have hT_nonneg : 0 ≤ T := by linarith
  have hML_T_pos : 0 < mittagLeffler ρ (ρ + 1) (-T) :=
    mittagLeffler_neg_pos hρ0 hρ1 (by linarith : ρ ≤ ρ + 1) hT_nonneg
  let c : ℝ := min (1 / 2) (mittagLeffler ρ (ρ + 1) (-T))
  have hc : 0 < c := lt_min (by positivity) hML_T_pos
  refine ⟨c, hc, C, hC, fun t ht ↦ ⟨?_, (le_abs_self _).trans (hup t ht)⟩⟩
  rcases le_or_gt t T with htT | hTt
  · have hanti : mittagLeffler ρ (ρ + 1) (-T) ≤ mittagLeffler ρ (ρ + 1) (-t) :=
      antitoneOn_mittagLeffler_neg hρ0 hρ1 (by linarith : ρ ≤ ρ + 1)
        (mem_Ici.mpr ht) (mem_Ici.mpr hT_nonneg) htT
    have hc_le : c ≤ mittagLeffler ρ (ρ + 1) (-t) := (min_le_right _ _).trans hanti
    have hdiv_le : c / (1 + t) ≤ c :=
      div_le_self hc.le (by linarith)
    exact hdiv_le.trans hc_le
  · have ht0 : 0 < t := by linarith
    have h1t_pos : 0 < 1 + t := by linarith
    have hML1_le : mittagLeffler ρ 1 (-t) ≤ 1 / 2 := by
      have h1 : mittagLeffler ρ 1 (-t) ≤ M / (1 + t) := (le_abs_self _).trans (hML1 t ht)
      have h2 : M / (1 + t) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ h1t_pos two_pos]
        linarith
      exact h1.trans h2
    have hshift := mul_mittagLeffler_add_left hρ0 1 (-t)
    rw [Real.Gamma_one, inv_one] at hshift
    have hmul_ge : 1 / 2 ≤ t * mittagLeffler ρ (ρ + 1) (-t) := by
      have heq : t * mittagLeffler ρ (ρ + 1) (-t) = 1 - mittagLeffler ρ 1 (-t) := by
        linarith
      linarith
    have hc_le : c ≤ t * mittagLeffler ρ (ρ + 1) (-t) :=
      (min_le_left _ _).trans hmul_ge
    calc c / (1 + t) ≤ c / t :=
          div_le_div_of_nonneg_left hc.le ht0 (by linarith)
      _ ≤ mittagLeffler ρ (ρ + 1) (-t) := (div_le_iff₀ ht0).mpr (by linarith)

/-- Uniform bound for $t E_{\rho, \rho}(-t)$ on $[0, \infty)$: for $0 < \rho \le 1$, there exists
$C > 0$ such that $|t E_{\rho, \rho}(-t)| \le C$ for all $t \ge 0$. -/
theorem exists_abs_mul_mittagLeffler_self_neg_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → |t * mittagLeffler ρ ρ (-t)| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_mittagLeffler_neg_le_div_one_add hρ0 (by linarith : ρ < 2) ρ
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  rw [abs_mul, abs_of_nonneg ht]
  calc t * |mittagLeffler ρ ρ (-t)| ≤ t * (C / (1 + t)) :=
        mul_le_mul_of_nonneg_left (hbd t ht) ht
    _ = C * (t / (1 + t)) := by ring
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith)) hC.le
    _ = C := mul_one C

/-! ### Concrete Positive and Sharpness Witnesses -/

/-- Concrete positive exponential evaluation at $\alpha = 1$: for $w \in \mathbb{R}$ and $t \ge 0$,
$\int_{(0, t)} \mathrm{e}^{w \xi}\,\mathrm{d}\xi = t E_{1, 2}(w t)$ (hence
$w \int_{(0, t)} \mathrm{e}^{w \xi}\,\mathrm{d}\xi = \mathrm{e}^{w t} - 1$). -/
theorem integral_exp_mul_eq_rpow_mul_mittagLeffler_one_two (w : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ξ in Set.Ioo 0 t, Real.exp (w * ξ) = t * mittagLeffler 1 2 (w * t) := by
  simpa only [sub_self, Real.rpow_zero, one_mul, mittagLeffler_one_one, Real.rpow_one,
    one_add_one_eq_two] using integral_rpow_mul_mittagLeffler_self one_pos w ht

/-- Concrete positive witness at $w = 0$: for $0 < \rho < 1$ and $t > 0$,
${}^C D_{0^+}^\rho (s \mapsto s^\rho E_{\rho, \rho + 1}(0))(t) = 1$. -/
theorem caputoDeriv_rpow_mul_mittagLeffler_add_one_zero {ρ t : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : 0 < t) :
    MeasureTheory.caputoDeriv ρ 0
        (fun s : ℝ ↦ s ^ ρ * mittagLeffler ρ (ρ + 1) (0 * s ^ ρ)) t = 1 := by
  simpa only [zero_mul, mittagLefflerOne_zero] using
    caputoDeriv_rpow_mul_mittagLeffler_add_one hρ0 hρ1 0 ht

/-- Sharpness witness for $\rho < 1$ in `caputoDeriv_mittagLefflerOne_mul_rpow`: at $\rho = 1$,
`w = 1`, `t = 1`, `MeasureTheory.caputoDeriv 1 0` vanishes (by `Real.Gamma 0 = 0`), whereas
$1 \cdot E_1(1) = \mathrm{e}^1 \ne 0$. -/
theorem caputoDeriv_one_mittagLefflerOne_ne :
    MeasureTheory.caputoDeriv 1 0 (fun s : ℝ ↦ mittagLefflerOne 1 (1 * s ^ (1 : ℝ))) 1 ≠
      1 * mittagLefflerOne 1 (1 * (1 : ℝ) ^ (1 : ℝ)) := by
  rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def, sub_self,
    Real.Gamma_zero]
  simp [(Real.exp_pos 1).ne]

/-- Sharpness witness for $t > 0$ (or $\alpha + \beta \ne 1$) in
`riemannLiouvilleIntegral_rpow_mul_mittagLeffler_self`: at $\alpha = \beta = 1 / 2$ and $t = 0$, the
Riemann-Liouville integral vanishes while $0^0 E_{1/2, 1}(0) = 1$. -/
theorem not_riemannLiouvilleIntegral_rpow_mul_mittagLeffler_self_zero :
    MeasureTheory.riemannLiouvilleIntegral (1 / 2 : ℝ) 0
        (fun s : ℝ ↦ s ^ ((1 / 2 : ℝ) - 1) *
          mittagLeffler (1 / 2) (1 / 2) (0 * s ^ (1 / 2 : ℝ))) 0 ≠
      (0 : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2 - 1) *
        mittagLeffler (1 / 2) ((1 / 2 : ℝ) + 1 / 2) (0 * (0 : ℝ) ^ (1 / 2 : ℝ)) := by
  rw [MeasureTheory.riemannLiouvilleIntegral_same]
  norm_num [Real.rpow_zero]

/-- Sharpness witness for $\rho \le 1$ in `exists_two_sided_mittagLeffler_add_one_neg_bound`: at
$\rho = 2$, $E_{2, 3}(-(2\pi)^2) = 0$, precluding any positive $c / (1 + t)$ lower bound on
$[0, \infty)$. -/
theorem not_exists_two_sided_mittagLeffler_add_one_neg_bound_two :
    ¬ ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      c / (1 + t) ≤ mittagLeffler 2 (2 + 1) (-t) ∧
      mittagLeffler 2 (2 + 1) (-t) ≤ C / (1 + t) := by
  rintro ⟨c, hc, _, _, hbd⟩
  let t : ℝ := (2 * π) ^ 2
  have ht_pos : 0 < t := by positivity
  have hshift := mul_mittagLeffler_add_left (α := 2) (by norm_num) 1 (-t)
  rw [show (2 : ℝ) + 1 = 3 by norm_num, Real.Gamma_one, inv_one] at hshift
  have hml21 : mittagLeffler 2 1 (-t) = 1 := by
    dsimp only [t]
    rw [mittagLeffler_two_one_neg_sq, Real.cos_two_pi]
  rw [hml21, sub_self] at hshift
  have hzero : mittagLeffler 2 3 (-t) = 0 :=
    (mul_eq_zero.mp hshift).resolve_left (neg_ne_zero.mpr ht_pos.ne')
  have hlow := (hbd t ht_pos.le).1
  rw [show (2 : ℝ) + 1 = 3 by norm_num, hzero] at hlow
  exact absurd hlow (not_le_of_gt (div_pos hc (by linarith)))

/-- Sharpness witness for $\rho \le 1$ in `exists_abs_mul_mittagLeffler_self_neg_le`: at $\rho = 2$,
$t E_{2, 2}(-t)$ is unbounded on $[0, \infty)$ since
$x^2 E_{2, 2}(-x^2) = x \sin x$ at $x = \pi / 2 + 2\pi n$. -/
theorem not_exists_abs_mul_mittagLeffler_self_neg_le_two :
    ¬ ∃ C > 0, ∀ t : ℝ, 0 ≤ t → |t * mittagLeffler 2 2 (-t)| ≤ C := by
  rintro ⟨C, hC, hbd⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  let x : ℝ := π / 2 + 2 * π * n
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hsin : x * mittagLeffler 2 2 (-x ^ 2) = 1 := by
    rw [mul_mittagLeffler_two_two_neg_sq]
    dsimp only [x]
    rw [show π / 2 + 2 * π * (n : ℝ) = π / 2 + (n : ℝ) * (2 * π) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hval : x ^ 2 * mittagLeffler 2 2 (-x ^ 2) = x := by
    calc x ^ 2 * mittagLeffler 2 2 (-x ^ 2) = x * (x * mittagLeffler 2 2 (-x ^ 2)) := by ring
      _ = x * 1 := by rw [hsin]
      _ = x := mul_one x
  have hspec := hbd (x ^ 2) (sq_nonneg x)
  rw [hval, abs_of_pos hx_pos] at hspec
  have hx_ge : (n : ℝ) + 1 ≤ x := by
    dsimp only [x]
    nlinarith [Real.two_le_pi, Nat.cast_nonneg (α := ℝ) n]
  linarith

end PaperLib.Real
