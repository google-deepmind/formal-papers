module

public import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Defs
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Power Convolution Asymptotics and Unified Gamma-Pole Boundary Bridge

This module establishes the power-density convolution asymptotic
$\frac{1}{T^\beta} \int_0^\infty x^\beta \Psi_R(T - x)\,\mathrm{d}x \to 1$ ($\beta > -1$, $R > 0$)
for the rescaled bandlimited Tauberian kernel $\Psi_R$ and proves the unified
$\sigma \downarrow 0^+$
boundary singularity bridge for non-negative densities whose Laplace transform decomposes into a
finite linear combination of Gamma poles $\sum_{k < m} d_k \Gamma(\alpha_k) z^{-\alpha_k}$ plus a
continuous boundary remainder $Q(z)$.

## Main declarations

- `LaplaceTransform.integrableOn_rpow_mul_tauberianKernelScale`: integrability of
  $x \mapsto x^\beta \Psi_R(T - x)$ on $(0, \infty)$ for all $\beta > -1$ and $R, T \in \mathbb{R}$.
- `LaplaceTransform.tendsto_rpow_tauberianKernelScale_div_rpow`: power-density convolution
  asymptotic $\frac{1}{T^\beta} \int_0^\infty x^\beta \Psi_R(T - x)\,\mathrm{d}x \to 1$ as
  $T \to +\infty$ for $\beta > -1$ and $R > 0$.
- `LaplaceTransform.integrableOn_tauberianKernelScale_of_sum_rpow_add_boundary`,
  `LaplaceTransform.tauberianKernelScale_eq_sum_rpow_add_boundary`: unified $\sigma \downarrow 0^+$
  boundary bridge for finite sums of Gamma poles plus a continuous boundary remainder.

## References

* Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori, *Self-exciting negative
  binomial distribution process and critical properties of intensity distribution*,
  arXiv:2301.06726 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section GammaModelAndBoundaryBridge

open Filter MeasureTheory Set
open scoped Topology

namespace LaplaceTransform

/-- For every $\beta > -1$ and $R, T \in \mathbb{R}$, $x \mapsto x^\beta \Psi_R(T - x)$ is
integrable on $(0, \infty)$. -/
lemma integrableOn_rpow_mul_tauberianKernelScale {β : ℝ} (hβ : -1 < β) (R T : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ β * tauberianKernelScale R (T - x)) (Ioi 0) := by
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨B, _, hB⟩ := bounded_tauberianKernelScale R
    have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ β) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' hβ)
    have hcont : Continuous (fun x : ℝ ↦ tauberianKernelScale R (T - x)) :=
      (continuous_tauberianKernelScale R).comp (continuous_const.sub continuous_id)
    refine (hrpow.norm.const_mul B).mono'
      (hrpow.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB (T - x)) (abs_nonneg _)
  · obtain ⟨C, hC_pos, hC⟩ := tauberianKernel_decay (|β| + 2)
    by_cases hR0 : R = 0
    · subst hR0
      simp
    have hbase2 : Integrable (fun x : ℝ ↦ (1 + |x|) ^ (-2 : ℝ)) := by
      simpa only [Real.norm_eq_abs] using integrable_one_add_norm (E := ℝ) (r := 2) (by simp)
    have hdom_base : Integrable (fun x : ℝ ↦ |R| * C *
        (1 + |T|) ^ |β| * (|R|⁻¹ + 1) ^ |β| * (1 + |R * (T - x)|) ^ (-2 : ℝ)) :=
      ((hbase2.comp_mul_left' hR0).comp_sub_left T).const_mul _
    refine (hdom_base.integrableOn (s := Ioi 1)).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (ContinuousOn.rpow_const continuousOn_id
        fun x hx ↦ Or.inl (ne_of_gt (lt_trans zero_lt_one hx))).mul
        (((continuous_tauberianKernelScale R).comp
          (continuous_const.sub continuous_id)).continuousOn)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 < x := hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 β),
        tauberianKernelScale_apply, abs_mul, abs_of_nonneg (tauberianKernel_nonneg _)]
      have hpow_x : x ^ β ≤ (1 + |T|) ^ |β| * (|R|⁻¹ + 1) ^ |β| * (1 + |R * (T - x)|) ^ |β| := by
        have hx_le : x ^ β ≤ x ^ |β| := Real.rpow_le_rpow_of_exponent_le hx1.le (le_abs_self β)
        have htri : x ≤ (1 + |T|) * (|R|⁻¹ + 1) * (1 + |R * (T - x)|) := by
          have hxt : x ≤ |T| + |R|⁻¹ * |R * (T - x)| := by
            have h1 := abs_sub_abs_le_abs_sub x T
            rw [abs_of_pos hx0, abs_sub_comm] at h1
            have h2 : |T - x| = |R|⁻¹ * |R * (T - x)| := by
              rw [abs_mul, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hR0), one_mul]
            linarith
          have ha1 : 0 ≤ |T| := abs_nonneg T
          have hb1 : 0 ≤ |R|⁻¹ := inv_nonneg.mpr (abs_nonneg R)
          have hc1 : 0 ≤ |R * (T - x)| := abs_nonneg _
          nlinarith [mul_nonneg ha1 hb1, mul_nonneg ha1 hc1, mul_nonneg (mul_nonneg ha1 hb1) hc1]
        have hrp := Real.rpow_le_rpow hx0.le htri (abs_nonneg β)
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)] at hrp
        exact hx_le.trans hrp
      calc
        x ^ β * (|R| * tauberianKernel (R * (T - x)))
          ≤ ((1 + |T|) ^ |β| * (|R|⁻¹ + 1) ^ |β| * (1 + |R * (T - x)|) ^ |β|) *
              (|R| * (C * (1 + |R * (T - x)|) ^ (-(|β| + 2)))) :=
            mul_le_mul hpow_x (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg R))
              (mul_nonneg (abs_nonneg R) (tauberianKernel_nonneg _)) (by positivity)
        _ = |R| * C * (1 + |T|) ^ |β| * (|R|⁻¹ + 1) ^ |β| *
              ((1 + |R * (T - x)|) ^ |β| * (1 + |R * (T - x)|) ^ (-(|β| + 2))) := by ring
        _ = |R| * C * (1 + |T|) ^ |β| * (|R|⁻¹ + 1) ^ |β| *
              (1 + |R * (T - x)|) ^ (-2 : ℝ) := by
            congr 1; rw [← Real.rpow_add (by positivity)]; congr 1; ring

/-- Monotone decay bound $(1 + |R y|)^{-E} \le (1 + R B)^{-E}$ when $0 \le B \le y$
and $R, E \ge 0$. -/
lemma rpow_neg_one_add_abs_mul_le {R B y E : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hBy : B ≤ y)
    (hE : 0 ≤ E) :
    (1 + |R * y|) ^ (-E) ≤ (1 + R * B) ^ (-E) := by
  have hy : 0 ≤ y := hB.trans hBy
  have h1 : 1 + R * B ≤ 1 + |R * y| := by
    rw [abs_of_nonneg (mul_nonneg hR hy)]
    linarith [mul_le_mul_of_nonneg_left hBy hR]
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) E)
    (Real.rpow_le_rpow (by positivity) h1 hE)

/-- Tail power bound $(1 + R y)^{-E} \le (2 / R)^E T^{-E}$ when $y \ge T / 2 > 0$, $R > 0$, and
$E \ge 0$. -/
lemma one_add_mul_rpow_neg_le {R T y E : ℝ} (hR : 0 < R) (hT : 0 < T) (hy : T / 2 ≤ y)
    (hE : 0 ≤ E) :
    (1 + R * y) ^ (-E) ≤ (2 / R) ^ E * T ^ (-E) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (half_pos hT) hy
  have hp : (1 + R * y) ^ (-E) ≤ (R * (T / 2)) ^ (-E) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) E)
      (Real.rpow_le_rpow (by positivity)
        (by linarith [mul_le_mul_of_nonneg_left hy hR.le]) hE)
  refine hp.trans_eq ?_
  have hrw : R * (T / 2) = (2 / R)⁻¹ * T := by field_simp [hR.ne']
  rw [hrw, Real.mul_rpow (by positivity) hT.le, Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity), neg_neg]

private lemma tendsto_rpow_tauberianKernelScale_Ioc_half_div_rpow {β R : ℝ}
    (hβ : -1 < β) (hR : 0 < R) :
    Tendsto (fun T : ℝ ↦
      (∫ x in Ioc 0 (T / 2), x ^ β * tauberianKernelScale R (T - x)) / T ^ β) atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hC⟩ := tauberianKernel_decay (|β| + 3)
  have hdom : Tendsto (fun T : ℝ ↦
      R * C / (β + 1) * (2 / R) ^ (|β| + 3) * T ^ (-2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul _
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT2
  have hT : 0 < T := by linarith
  have hβ1 : 0 < β + 1 := by linarith
  rw [Real.norm_of_nonneg (div_nonneg (setIntegral_nonneg measurableSet_Ioc fun x hx ↦
    mul_nonneg (Real.rpow_pos_of_pos hx.1 β).le (tauberianKernelScale_nonneg hR.le _))
    (Real.rpow_pos_of_pos hT β).le)]
  have hint_le : (∫ x in Ioc 0 (T / 2), x ^ β * tauberianKernelScale R (T - x)) ≤
      R * C * (1 + R * (T / 2)) ^ (-(|β| + 3)) * ((T / 2) ^ (β + 1) / (β + 1)) := by
    have hrpow_int : IntegrableOn (fun x : ℝ ↦ x ^ β) (Ioc 0 (T / 2)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos hT).le).mp
        (intervalIntegral.intervalIntegrable_rpow' hβ)
    have hint_val : (∫ a in Ioc 0 (T / 2), a ^ β) = (T / 2) ^ (β + 1) / (β + 1) := by
      simp [← intervalIntegral.integral_of_le (half_pos hT).le, integral_rpow (Or.inl hβ),
        Real.zero_rpow hβ1.ne']
    have hmono := setIntegral_mono_on
      ((integrableOn_rpow_mul_tauberianKernelScale hβ R T).mono_set Ioc_subset_Ioi_self)
      (hrpow_int.const_mul (R * C * (1 + R * (T / 2)) ^ (-(|β| + 3))))
      measurableSet_Ioc fun x hx ↦ ?_
    · rwa [integral_const_mul, hint_val] at hmono
    · rw [mul_comm (R * C * _), tauberianKernelScale_apply]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hx.1 β).le
      have h2 := rpow_neg_one_add_abs_mul_le hR.le (half_pos hT).le
        (by linarith [hx.2] : T / 2 ≤ T - x) (by positivity : 0 ≤ |β| + 3)
      exact (mul_le_mul_of_nonneg_left
        ((hC _).trans (mul_le_mul_of_nonneg_left h2 hC_pos.le)) hR.le).trans_eq (by ring)
  have hk_pow := one_add_mul_rpow_neg_le hR hT le_rfl (by positivity : 0 ≤ |β| + 3)
  have hT_pow : (T / 2) ^ (β + 1) / T ^ β ≤ T :=
    (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (half_pos hT).le (by linarith : T / 2 ≤ T) hβ1.le)
      (Real.rpow_pos_of_pos hT β).le).trans_eq
      (by rw [Real.rpow_add hT, Real.rpow_one,
        mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hT β).ne'])
  have hT_exp : T * T ^ (-(|β| + 3)) ≤ T ^ (-2 : ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one hT.ne']
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [abs_nonneg β])
  calc
    (∫ x in Ioc 0 (T / 2), x ^ β * tauberianKernelScale R (T - x)) / T ^ β ≤
        (R * C / (β + 1)) * (1 + R * (T / 2)) ^ (-(|β| + 3)) *
          ((T / 2) ^ (β + 1) / T ^ β) :=
        (div_le_div_of_nonneg_right hint_le (Real.rpow_pos_of_pos hT β).le).trans_eq (by ring)
    _ ≤ (R * C / (β + 1)) * ((2 / R) ^ (|β| + 3) * T ^ (-(|β| + 3))) * T :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk_pow (by positivity)) hT_pow
          (by positivity) (by positivity)
    _ = R * C / (β + 1) * (2 / R) ^ (|β| + 3) * (T * T ^ (-(|β| + 3))) := by ring
    _ ≤ R * C / (β + 1) * (2 / R) ^ (|β| + 3) * T ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left hT_exp (by positivity)

private lemma tendsto_rpow_tauberianKernelScale_Ioi_half_div_rpow (β : ℝ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun T : ℝ ↦
      (∫ x in Ioi (T / 2), x ^ β * tauberianKernelScale R (T - x)) / T ^ β) atTop (𝓝 1) := by
  let F_T : ℝ → ℝ → ℝ := fun T u ↦
    indicator (Iio (R * T / 2)) (fun u ↦ (1 - u / (R * T)) ^ β * tauberianKernel u) u
  have hdom_int : Integrable (fun u : ℝ ↦
      max 1 (2 ^ (-β)) * (tauberianKernel u * (1 + |u|) ^ max β 0)) :=
    (integrable_tauberianKernel_mul_rpow (max β 0)).const_mul _
  have hdct : Tendsto (fun T : ℝ ↦ ∫ u : ℝ, F_T T u) atTop (𝓝 (∫ u : ℝ, tauberianKernel u)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hdom_int ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      refine (aestronglyMeasurable_indicator_iff measurableSet_Iio).mpr
        (ContinuousOn.aestronglyMeasurable ((ContinuousOn.rpow_const
          (continuousOn_const.sub (continuousOn_id.div_const _)) fun u hu ↦ Or.inl ?_).mul
          continuous_tauberianKernel.continuousOn) measurableSet_Iio)
      have hlt : u / (R * T) < 1 / 2 := by
        rw [div_lt_div_iff₀ (mul_pos hR hT) two_pos]; linarith [mem_Iio.mp hu]
      dsimp only [Pi.sub_apply, id_eq]; linarith
    · filter_upwards [eventually_ge_atTop (max 2 (2 / R))] with T hT
      have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_two ((le_max_left _ _).trans hT)
      have hRT1 : 1 ≤ R * T := by
        have := (div_le_iff₀ hR).mp ((le_max_right 2 (2 / R)).trans hT)
        linarith [mul_comm T R]
      filter_upwards with u
      dsimp only [F_T]
      by_cases hu : u ∈ Iio (R * T / 2)
      · rw [indicator_of_mem hu]
        have hbase_gt : (1 / 2 : ℝ) < 1 - u / (R * T) := by
          linarith [(div_lt_div_iff₀ (by positivity : 0 < R * T) two_pos).mpr
            (by linarith [mem_Iio.mp hu] : u * 2 < 1 * (R * T))]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos (by linarith) β).le
          (tauberianKernel_nonneg u))]
        have hrp_bd : (1 - u / (R * T)) ^ β ≤ max 1 (2 ^ (-β)) * (1 + |u|) ^ max β 0 := by
          rcases le_or_gt 0 β with hβ0 | hβ0
          · rw [max_eq_left hβ0]
            have hub : 1 - u / (R * T) ≤ 1 + |u| := by
              rw [sub_eq_add_neg, ← neg_div]
              linarith [(div_le_iff₀ (by positivity : 0 < R * T)).mpr
                (by nlinarith [neg_le_abs u, abs_nonneg u] : -u ≤ |u| * (R * T))]
            exact (Real.rpow_le_rpow (by linarith) hub hβ0).trans
              (le_mul_of_one_le_left (by positivity) (le_max_left 1 _))
          · rw [max_eq_right hβ0.le, Real.rpow_zero, mul_one]
            have hrp := Real.rpow_le_rpow_of_nonpos (by norm_num) hbase_gt.le hβ0.le
            rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two] at hrp
            exact hrp.trans (le_max_right 1 _)
        exact (mul_le_mul_of_nonneg_right hrp_bd (tauberianKernel_nonneg u)).trans_eq (by ring)
      · rw [indicator_of_notMem hu, norm_zero]
        exact mul_nonneg (by positivity)
          (mul_nonneg (tauberianKernel_nonneg u) (Real.rpow_nonneg (by positivity) _))
    · filter_upwards with u
      have hlim1 : Tendsto (fun T : ℝ ↦ (1 - u / (R * T)) ^ β * tauberianKernel u)
          atTop (𝓝 (tauberianKernel u)) := by
        have hdiv : Tendsto (fun T : ℝ ↦ 1 - u * R⁻¹ * T⁻¹) atTop (𝓝 (1 - u * R⁻¹ * 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
        rw [mul_zero, sub_zero] at hdiv
        have hrp := ((Real.continuousAt_rpow_const 1 β
          (Or.inl one_ne_zero)).tendsto.comp hdiv).mul_const (tauberianKernel u)
        rw [Real.one_rpow, one_mul] at hrp
        exact hrp.congr fun T ↦ by dsimp only [Function.comp_def]; congr 2; ring
      refine hlim1.congr' ?_
      have hRT_top : Tendsto (fun T : ℝ ↦ R * T / 2) atTop atTop :=
        (Filter.Tendsto.const_mul_atTop hR tendsto_id).atTop_div_const two_pos
      filter_upwards [hRT_top.eventually (eventually_gt_atTop u)] with T huT
      dsimp only [F_T]; rw [indicator_of_mem (mem_Iio.mpr huT)]
  rw [integral_tauberianKernel] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hTl_pos : 0 < T ^ β := Real.rpow_pos_of_pos hT β
  have hchg : (∫ u : ℝ, F_T T u) = ∫ x : ℝ, F_T T (R * (T - x)) * R := by
    have h1 := Measure.integral_comp_mul_left (F_T T) R
    have h2 := integral_sub_left_eq_self (fun y ↦ F_T T (R * y)) volume T
    rw [abs_inv, abs_of_pos hR, smul_eq_mul] at h1
    have h3 : (∫ x : ℝ, F_T T (R * (T - x)) * R) = R * ∫ x : ℝ, F_T T (R * (T - x)) := by
      simp_rw [mul_comm _ R]; exact integral_const_mul R _
    rw [h3, h2, h1, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  rw [hchg, ← integral_div, ← integral_indicator measurableSet_Ioi]
  congr 1 with x
  dsimp only [F_T]
  by_cases hx : x ∈ Ioi (T / 2)
  · have hu_mem : R * (T - x) ∈ Iio (R * T / 2) := by
      rw [mem_Iio]; have := mul_lt_mul_of_pos_left (mem_Ioi.mp hx) hR; linarith
    rw [indicator_of_mem hx, indicator_of_mem hu_mem]
    have hx_pos : 0 < x := lt_trans (half_pos hT) hx
    have h1 : 1 - R * (T - x) / (R * T) = x / T := by field_simp [hR.ne', hT.ne']; ring
    rw [h1, Real.div_rpow hx_pos.le hT.le, tauberianKernelScale_apply]
    field_simp [hTl_pos.ne']
  · have hu_not : R * (T - x) ∉ Iio (R * T / 2) := by
      rw [mem_Iio, not_lt]; rw [mem_Ioi, not_lt] at hx
      have := mul_le_mul_of_nonneg_left hx hR.le; linarith
    simp [indicator_of_notMem hx, indicator_of_notMem hu_not]

/-- Convolution asymptotic for power densities: for every $\beta > -1$ and $R > 0$,
$\lim_{T \to +\infty} \frac{1}{T^\beta} \int_0^\infty x^\beta \Psi_R(T - x)\,\mathrm{d}x = 1.$ -/
theorem tendsto_rpow_tauberianKernelScale_div_rpow {β R : ℝ} (hβ : -1 < β) (hR : 0 < R) :
    Tendsto (fun T : ℝ ↦ (∫ x in Ioi 0, x ^ β * tauberianKernelScale R (T - x)) / T ^ β)
      atTop (𝓝 1) := by
  have hleft := tendsto_rpow_tauberianKernelScale_Ioc_half_div_rpow hβ hR
  have hright := tendsto_rpow_tauberianKernelScale_Ioi_half_div_rpow β hR
  simpa only [zero_add] using (hleft.add hright).congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hint := integrableOn_rpow_mul_tauberianKernelScale hβ R T
    rw [← add_div, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi (half_pos hT).le)),
      Ioc_union_Ioi_eq_Ioi (half_pos hT).le])

private lemma tendsto_exp_damped_tauberianKernelScale_of_sum_rpow_add_boundary
    {f : ℝ → ℝ} {δ : ℝ} {m : ℕ} {α : ℕ → ℝ} {d : ℕ → ℂ} {Q : ℂ → ℂ}
    (hδ : 0 < δ)
    (hf_int : ∀ σ ∈ Ioo 0 δ, IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * f x) (Ioi 0))
    (hα : ∀ k < m, 0 < α k)
    (hQ : ContinuousOn Q {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ})
    (heq : ∀ z : ℂ, 0 < z.re → z.re ≤ δ →
      (∫ x : ℝ in Ioi 0, (f x : ℂ) * Complex.exp (-z * x)) =
        (∑ k ∈ Finset.range m, d k * Complex.Gamma (α k) * z ^ (-(α k : ℂ))) + Q z)
    {R : ℝ} (hR : 0 < R) (T : ℝ) :
    Tendsto (fun n : ℕ ↦
      ((∫ x in Ioi 0, Real.exp (-(δ / ((n : ℝ) + 2)) * x) *
        (f x * tauberianKernelScale R (T - x)) : ℝ) : ℂ)) atTop
      (𝓝 ((∑ k ∈ Finset.range m, d k *
        ((∫ x in Ioi 0, x ^ (α k - 1) * tauberianKernelScale R (T - x) : ℝ) : ℂ)) +
        ∫ u in (-R)..R, tauberianSymbol (u / R) *
          Complex.exp (2 * Real.pi * Complex.I * u * T) * Q (2 * Real.pi * Complex.I * u))) := by
  let σ : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have hσ_mem : ∀ n : ℕ, σ n ∈ Ioo 0 δ := fun n ↦
    ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hσ_lim : Tendsto σ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [σ, Function.comp_def, div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
  have hmodel_eq : ∀ (n : ℕ) {k : ℕ}, k < m →
      ((∫ x in Ioi 0, Real.exp (-σ n * x) * x ^ (α k - 1) *
        tauberianKernelScale R (T - x) : ℝ) : ℂ) =
      ∫ u in (-R)..R, tauberianSymbol (u / R) *
        Complex.exp (2 * Real.pi * Complex.I * u * T) *
        (Complex.Gamma (α k) * ((σ n : ℂ) + 2 * Real.pi * Complex.I * u) ^ (-(α k : ℂ))) := by
    intro n k hk
    have hαk := hα k hk
    have hrpow_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-σ n * x) * x ^ (α k - 1)) (Ioi 0) := by
      refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hαk (hσ_mem n).1).congr_fun
        (fun x _ ↦ ?_) measurableSet_Ioi
      rw [neg_mul, mul_comm]
    rw [laplace_tauberianKernelScale_eq_fourierIntegral hrpow_int hR T]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    congr 1
    let z : ℂ := (σ n : ℂ) + 2 * Real.pi * Complex.I * u
    have hz_pos : 0 < z.re := by simp [z, (hσ_mem n).1]
    have hlap := integral_cpow_mul_exp_neg_mul_Ioi_complex (s := (α k : ℂ)) (w := z)
      (by simp [hαk]) hz_pos
    rw [mul_comm (z ^ _)] at hlap
    rw [← hlap]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Complex.ofReal_cpow (le_of_lt hx)]
    push_cast; rfl
  have hdamped : ∀ n : ℕ,
      ((∫ x in Ioi 0, Real.exp (-σ n * x) * (f x * tauberianKernelScale R (T - x)) : ℝ) : ℂ) =
        (∑ k ∈ Finset.range m, d k *
          ((∫ x in Ioi 0, Real.exp (-σ n * x) * x ^ (α k - 1) *
            tauberianKernelScale R (T - x) : ℝ) : ℂ)) +
          ∫ u in (-R)..R, tauberianSymbol (u / R) *
            Complex.exp (2 * Real.pi * Complex.I * u * T) *
            Q ((σ n : ℂ) + 2 * Real.pi * Complex.I * u) := by
    intro n
    have hsn := hσ_mem n
    simp_rw [← mul_assoc]
    rw [laplace_tauberianKernelScale_eq_fourierIntegral (hf_int (σ n) hsn) hR T]
    have hsum_rw : (∑ k ∈ Finset.range m, d k *
        ((∫ x in Ioi 0, Real.exp (-σ n * x) * x ^ (α k - 1) *
          tauberianKernelScale R (T - x) : ℝ) : ℂ)) =
        ∑ k ∈ Finset.range m, ∫ u in (-R)..R, d k * (tauberianSymbol (u / R) *
          Complex.exp (2 * Real.pi * Complex.I * u * T) *
          (Complex.Gamma (α k) *
            ((σ n : ℂ) + 2 * Real.pi * Complex.I * u) ^ (-(α k : ℂ)))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hmodel_eq n (Finset.mem_range.mp hk), intervalIntegral.integral_const_mul]
    have hint_term : ∀ k ∈ Finset.range m, IntervalIntegrable
        (fun u : ℝ ↦ d k * (tauberianSymbol (u / R) *
          Complex.exp (2 * Real.pi * Complex.I * u * T) *
          (Complex.Gamma (α k) *
            ((σ n : ℂ) + 2 * Real.pi * Complex.I * u) ^ (-(α k : ℂ))))) volume (-R) R := by
      intro k _
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul
        (((continuous_tauberianSymbol.comp (continuous_id.div_const R)).continuousOn.mul
          (Continuous.continuousOn (by fun_prop))).mul (continuousOn_const.mul ?_))
      refine ContinuousOn.cpow_const (by fun_prop) fun u _ ↦ Or.inl ?_
      simp [hsn.1]
    have hint_Q : IntervalIntegrable (fun u : ℝ ↦ tauberianSymbol (u / R) *
        Complex.exp (2 * Real.pi * Complex.I * u * T) *
        Q ((σ n : ℂ) + 2 * Real.pi * Complex.I * u)) volume (-R) R := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ((continuous_tauberianSymbol.comp (continuous_id.div_const R)).continuousOn.mul
        (Continuous.continuousOn (by fun_prop))).mul ?_
      exact hQ.comp (by fun_prop) fun u _ ↦ ⟨by simp [hsn.1.le], by simp [hsn.2.le]⟩
    have hint_sum : IntervalIntegrable (fun u : ℝ ↦ ∑ k ∈ Finset.range m, d k *
        (tauberianSymbol (u / R) * Complex.exp (2 * Real.pi * Complex.I * u * T) *
          (Complex.Gamma (α k) *
            ((σ n : ℂ) + 2 * Real.pi * Complex.I * u) ^ (-(α k : ℂ))))) volume (-R) R :=
      (IntervalIntegrable.sum (Finset.range m) hint_term).congr fun u _ ↦ by simp
    rw [hsum_rw, ← intervalIntegral.integral_finsetSum hint_term,
      ← intervalIntegral.integral_add hint_sum hint_Q]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    let z : ℂ := (σ n : ℂ) + 2 * Real.pi * Complex.I * u
    rw [heq z (by simp [z, hsn.1]) (by simp [z, hsn.2.le]), mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [z]; ring
  have hmodel_lim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range m, d k *
      ((∫ x in Ioi 0, Real.exp (-σ n * x) * x ^ (α k - 1) *
        tauberianKernelScale R (T - x) : ℝ) : ℂ)) atTop
      (𝓝 (∑ k ∈ Finset.range m, d k *
        ((∫ x in Ioi 0, x ^ (α k - 1) * tauberianKernelScale R (T - x) : ℝ) : ℂ))) := by
    refine tendsto_finsetSum _ fun k hk ↦ Tendsto.const_mul (d k) ?_
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    have hβk : -1 < α k - 1 := by linarith [hα k (Finset.mem_range.mp hk)]
    have hk_int := integrableOn_rpow_mul_tauberianKernelScale hβk R T
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ x ^ (α k - 1) * tauberianKernelScale R (T - x)) ?_ hk_int ?_ ?_
    · intro n
      simp_rw [mul_assoc]
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hk_int.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hpos : 0 ≤ x ^ (α k - 1) * tauberianKernelScale R (T - x) :=
        mul_nonneg (Real.rpow_pos_of_pos hx _).le (tauberianKernelScale_nonneg hR.le _)
      rw [mul_assoc, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hpos)]
      exact mul_le_of_le_one_left hpos
        (Real.exp_le_one_iff.mpr (by nlinarith [(hσ_mem n).1, mem_Ioi.mp hx]))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      simp_rw [mul_assoc]
      have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-σ n * x)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, neg_mul, zero_mul, neg_zero, Real.exp_zero] using
          Real.continuous_exp.continuousAt.tendsto.comp ((hσ_lim.neg).mul_const x)
      simpa only [one_mul] using hexp.mul_const _
  exact (hmodel_lim.add (tendsto_boundary_strip_integral hδ hR hQ
    (fun n ↦ ⟨(hσ_mem n).1.le, (hσ_mem n).2.le⟩) hσ_lim T)).congr fun n ↦ (hdamped n).symm

/-- Unified boundary singularity integrability: if $f \ge 0$ on $(0, \infty)$ has Laplace transform
equal to a finite linear combination of Gamma poles
$\sum_{k < m} d_k \Gamma(\alpha_k) z^{-\alpha_k}$ ($\alpha_k > 0$) plus a remainder $Q(z)$
continuous on $\{0 \le \mathrm{Re}\,z \le \delta\}$, then
$x \mapsto f(x) \Psi_R(T - x)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_tauberianKernelScale_of_sum_rpow_add_boundary {f : ℝ → ℝ} {δ : ℝ} {m : ℕ}
    {α : ℕ → ℝ} {d : ℕ → ℂ} {Q : ℂ → ℂ}
    (hδ : 0 < δ) (hf_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x)
    (hf_int : ∀ σ ∈ Ioo 0 δ, IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * f x) (Ioi 0))
    (hα : ∀ k < m, 0 < α k)
    (hQ : ContinuousOn Q {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ})
    (heq : ∀ z : ℂ, 0 < z.re → z.re ≤ δ →
      (∫ x : ℝ in Ioi 0, (f x : ℂ) * Complex.exp (-z * x)) =
        (∑ k ∈ Finset.range m, d k * Complex.Gamma (α k) * z ^ (-(α k : ℂ))) + Q z)
    {R : ℝ} (hR : 0 < R) (T : ℝ) :
    IntegrableOn (fun x : ℝ ↦ f x * tauberianKernelScale R (T - x)) (Ioi 0) :=
  integrableOn_of_exp_damped_tendsto hδ
    (fun x hx ↦ mul_nonneg (hf_nonneg x hx) (tauberianKernelScale_nonneg hR.le _))
    (fun s hs ↦ by
      simpa only [← mul_assoc] using
        integrableOn_exp_neg_mul_tauberianKernelScale (hf_int s hs) R T)
    (tendsto_exp_damped_tauberianKernelScale_of_sum_rpow_add_boundary hδ hf_int hα hQ heq hR T)

/-- Unified boundary singularity bridge: if $f \ge 0$ on $(0, \infty)$ has Laplace transform equal
to a finite linear combination of Gamma poles $\sum_{k < m} d_k \Gamma(\alpha_k) z^{-\alpha_k}$
($\alpha_k > 0$) plus a remainder $Q(z)$ continuous on $\{0 \le \mathrm{Re}\,z \le \delta\}$, then
$\int_0^\infty f(x) \Psi_R(T - x)\,\mathrm{d}x$ equals the corresponding linear combination of power
convolutions plus the boundary Fourier integral of $Q$. -/
theorem tauberianKernelScale_eq_sum_rpow_add_boundary {f : ℝ → ℝ} {δ : ℝ} {m : ℕ}
    {α : ℕ → ℝ} {d : ℕ → ℂ} {Q : ℂ → ℂ}
    (hδ : 0 < δ) (hf_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x)
    (hf_int : ∀ σ ∈ Ioo 0 δ, IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * f x) (Ioi 0))
    (hα : ∀ k < m, 0 < α k)
    (hQ : ContinuousOn Q {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ})
    (heq : ∀ z : ℂ, 0 < z.re → z.re ≤ δ →
      (∫ x : ℝ in Ioi 0, (f x : ℂ) * Complex.exp (-z * x)) =
        (∑ k ∈ Finset.range m, d k * Complex.Gamma (α k) * z ^ (-(α k : ℂ))) + Q z)
    {R : ℝ} (hR : 0 < R) (T : ℝ) :
    ((∫ x in Ioi 0, f x * tauberianKernelScale R (T - x) : ℝ) : ℂ) =
      (∑ k ∈ Finset.range m, d k *
        ((∫ x in Ioi 0, x ^ (α k - 1) * tauberianKernelScale R (T - x) : ℝ) : ℂ)) +
        ∫ u in (-R)..R, tauberianSymbol (u / R) *
          Complex.exp (2 * Real.pi * Complex.I * u * T) * Q (2 * Real.pi * Complex.I * u) :=
  integral_eq_of_exp_damped_tendsto hδ
    (fun x hx ↦ mul_nonneg (hf_nonneg x hx) (tauberianKernelScale_nonneg hR.le _))
    (fun s hs ↦ by
      simpa only [← mul_assoc] using
        integrableOn_exp_neg_mul_tauberianKernelScale (hf_int s hs) R T)
    (tendsto_exp_damped_tauberianKernelScale_of_sum_rpow_add_boundary hδ hf_int hα hQ heq hR T)

end LaplaceTransform

end GammaModelAndBoundaryBridge
