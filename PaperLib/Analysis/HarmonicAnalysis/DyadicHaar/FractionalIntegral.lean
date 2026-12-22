module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Expansion
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

/-!
# Fractional Integrals of One-Dimensional Dyadic Haar Wavelets

Develops causal shifted power functions `PaperLib.MeasureTheory.posRpow`, closed-form
Riemann–Liouville fractional integrals of indicator functions and one-dimensional dyadic Haar
wavelets `haar1D` across all four piecewise regions, continuity on $[0, \infty)$, everywhere
differentiability for $\alpha > 1$, the Riemann–Liouville semigroup law on 1D Haar wavelets, and
second-order fractional recovery away from dyadic jump points `haar1DJumps`.

## Main declarations

* `PaperLib.MeasureTheory.posRpow`, `PaperLib.MeasureTheory.posRpow_def`,
  `PaperLib.MeasureTheory.posRpow_of_le`, `PaperLib.MeasureTheory.posRpow_of_ge`,
  `PaperLib.MeasureTheory.posRpow_nonneg`, `PaperLib.MeasureTheory.continuous_posRpow`,
  `PaperLib.MeasureTheory.hasDerivAt_posRpow_of_ne`, `PaperLib.MeasureTheory.hasDerivAt_posRpow`:
  causal shifted powers and their regularity.
* `PaperLib.MeasureTheory.riemannLiouvilleIntegral_indicator_Ico`,
  `PaperLib.MeasureTheory.riemannLiouvilleIntegral_posRpow`,
  `PaperLib.MeasureTheory.riemannLiouvilleIntegral_posRpow_of_pos`,
  `PaperLib.MeasureTheory.riemannLiouvilleIntegral_posRpow_inv_gamma_cancel`,
  `PaperLib.MeasureTheory.riemannLiouvilleIntegrable_haar1D`: Riemann–Liouville integrability and
  closed-form integrals of indicators and shifted powers.
* `PaperLib.MeasureTheory.riemannLiouvilleIntegral_haar1D_zero`,
  `PaperLib.MeasureTheory.riemannLiouvilleIntegral_haar1D_zero_of_mem_Icc`,
  `PaperLib.MeasureTheory.riemannLiouvilleIntegral_haar1D_succ`,
  `PaperLib.MeasureTheory.riemannLiouvilleIntegral_haar1D_succ_of_le_left`,
  `PaperLib.MeasureTheory.riemannLiouvilleIntegral_haar1D_succ_of_mem_left`,
  `PaperLib.MeasureTheory.riemannLiouvilleIntegral_haar1D_succ_of_mem_right`,
  `PaperLib.MeasureTheory.riemannLiouvilleIntegral_haar1D_succ_of_ge_right`,
  `PaperLib.MeasureTheory.continuousOn_riemannLiouvilleIntegral_haar1D`,
  `PaperLib.MeasureTheory.hasDerivAt_riemannLiouvilleIntegral_haar1D`,
  `PaperLib.MeasureTheory.hasDerivWithinAt_riemannLiouvilleIntegral_haar1D_Icc`,
  `PaperLib.MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral_haar1D`,
  `PaperLib.MeasureTheory.haar1DJumps`,
  `PaperLib.MeasureTheory.riemannLiouvilleIntegral_haar1D_second_deriv_recovery`,
  `PaperLib.MeasureTheory.iteratedDeriv_two_riemannLiouvilleIntegral_haar1D`: closed-form formulas,
  four-region evaluations, smoothness, semigroup identity, and second-order recovery.

## References

* Narendra Kumar, Lok Nath Kannaujiya, Amit K. Verma, *Uniform Haar Wavelet Solutions for
  Fractional Regular $\beta$-Singular BVPs Modeling Human Head Heat Conduction under Febrifuge
  Effects*, arXiv:2408.10212 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Causal Shifted Power Function and Indicator Fractional Integrals -/

/-- The causal shifted power function $(t - c)_+^\nu = \max(t - c, 0)^\nu$. -/
noncomputable def posRpow (ν c t : ℝ) : ℝ := (max (t - c) 0) ^ ν

/-- Definitional unfolding of `PaperLib.MeasureTheory.posRpow`. -/
theorem posRpow_def (ν c t : ℝ) : posRpow ν c t = (max (t - c) 0) ^ ν := by
  rw [posRpow]

/-- For $\nu \neq 0$ and $t \le c$, `posRpow ν c t = 0`. -/
@[simp, grind =] theorem posRpow_of_le {ν c t : ℝ} (hν : ν ≠ 0) (ht : t ≤ c) :
    posRpow ν c t = 0 := by
  rw [posRpow_def, max_eq_right (sub_nonpos.mpr ht), Real.zero_rpow hν]

/-- For $c \le t$, `posRpow ν c t = (t - c) ^ ν`. -/
@[simp, grind =] theorem posRpow_of_ge (ν : ℝ) {c t : ℝ} (ht : c ≤ t) :
    posRpow ν c t = (t - c) ^ ν := by
  rw [posRpow_def, max_eq_left (sub_nonneg.mpr ht)]

/-- `posRpow ν c t` is always nonnegative. -/
theorem posRpow_nonneg (ν c t : ℝ) : 0 ≤ posRpow ν c t :=
  Real.rpow_nonneg (le_max_right _ _) _

/-- For $\nu > 0$, `posRpow ν c` is continuous on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_posRpow {ν : ℝ} (hν : 0 < ν) (c : ℝ) :
    Continuous (posRpow ν c) :=
  ((continuous_id.sub continuous_const).max continuous_const).rpow_const fun _ ↦ Or.inr hν.le

/-- Away from $t = c$, `posRpow ν c` ($\nu > 0$) has derivative
$\mathbf{1}_{c < t} \cdot \nu (t - c)^{\nu - 1}$. -/
theorem hasDerivAt_posRpow_of_ne {ν c t : ℝ} (hν : 0 < ν) (ht : t ≠ c) :
    HasDerivAt (posRpow ν c) (if c < t then ν * (t - c) ^ (ν - 1) else 0) t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · simp only [not_lt.mpr hlt.le, ↓reduceIte]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs; exact posRpow_of_le hν.ne' (mem_Iio.mp hs).le
  · simp only [hgt, ↓reduceIte]
    have hd : HasDerivAt (fun s : ℝ ↦ (s - c) ^ ν) (ν * (t - c) ^ (ν - 1)) t := by
      simpa [mul_comm] using
        (((hasDerivAt_id' t).sub_const c).rpow_const (p := ν) (Or.inl (sub_pos.mpr hgt).ne'))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs; exact posRpow_of_ge ν (mem_Ioi.mp hs).le

/-- For $\nu > 1$, `posRpow ν c` is everywhere differentiable on $\mathbb{R}$ with derivative
$\nu \cdot \mathrm{posRpow}(\nu - 1, c, t)$. -/
theorem hasDerivAt_posRpow {ν : ℝ} (hν : 1 < ν) (c t : ℝ) :
    HasDerivAt (posRpow ν c) (ν * posRpow (ν - 1) c t) t := by
  have hν0 : 0 < ν := by linarith
  have hν1 : 0 < ν - 1 := by linarith
  by_cases htc : t = c
  · subst htc
    rw [posRpow_of_le hν1.ne' le_rfl, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun h : ℝ ↦ |h| ^ (ν - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have h0 := (continuous_abs.rpow_const fun _ ↦ Or.inr hν1.le).continuousAt (x := (0 : ℝ))
      simpa [Real.zero_rpow hν1.ne'] using h0.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [Real.norm_eq_abs, posRpow_of_le hν0.ne' le_rfl, sub_zero, smul_eq_mul, abs_mul, abs_inv]
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hh) with hneg | hpos
    · rw [posRpow_of_le hν0.ne' (by linarith), abs_zero, mul_zero]; positivity
    · rw [posRpow_of_ge ν (by linarith), add_sub_cancel_left,
        abs_of_pos (Real.rpow_pos_of_pos hpos _), abs_of_pos hpos]
      exact (by rw [← Real.rpow_neg_one h, ← Real.rpow_add hpos]; congr 1; ring :
        h⁻¹ * h ^ ν = h ^ (ν - 1)).le
  · refine (hasDerivAt_posRpow_of_ne hν0 htc).congr_deriv ?_
    rcases lt_or_gt_of_ne htc with hlt | hgt
    · simp only [not_lt.mpr hlt.le, ↓reduceIte, posRpow_of_le hν1.ne' hlt.le, mul_zero]
    · simp only [hgt, ↓reduceIte, posRpow_of_ge (ν - 1) hgt.le]

private lemma integrableOn_sub_rpow_Ioo_local {ν a t : ℝ} (hν : 0 < ν) (hat : a ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (ν - 1)) (Ioo a t) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hat).mp (by
    simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (by linarith)
      (a := (0 : ℝ)) (b := t - a)).comp_sub_left t).symm)

private lemma riemannLiouvilleIntegrable_of_measurable_abs_le {ν a t C : ℝ} {f : ℝ → ℝ}
    (hν : 0 < ν) (hf : Measurable f) (hC : ∀ s, |f s| ≤ C) :
    RiemannLiouvilleIntegrable ν a f t := by
  rcases le_or_gt t a with hle | hlt
  · exact riemannLiouvilleIntegrable_of_le hle f
  · have hG : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
    refine ((integrableOn_sub_rpow_Ioo_local hν hlt.le).const_mul (C / Real.Gamma ν)).mono'
      ((((measurable_const.sub measurable_id).pow_const (ν - 1)).div_const _).mul
        hf).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hG]
    calc (t - s) ^ (ν - 1) / Real.Gamma ν * |f s|
        ≤ (t - s) ^ (ν - 1) / Real.Gamma ν * C := mul_le_mul_of_nonneg_left (hC s) (by positivity)
      _ = C / Real.Gamma ν * (t - s) ^ (ν - 1) := by ring

private lemma riemannLiouvilleIntegrable_indicator_Ico {ν a b t : ℝ} (hν : 0 < ν) :
    RiemannLiouvilleIntegrable ν 0 ((Ico a b).indicator (1 : ℝ → ℝ)) t :=
  riemannLiouvilleIntegrable_of_measurable_abs_le (C := 1) hν
    (measurable_const.indicator measurableSet_Ico) fun s ↦ by
      by_cases hs : s ∈ Ico a b <;> simp [hs]

/-- For every $\nu > 0$, $s, p \in \mathbb{N}$, and $t \in \mathbb{R}$, the 1D Haar wavelet
`haar1D s p` is Riemann–Liouville integrable of order $\nu$ anchored at $0$ up to $t$. -/
theorem riemannLiouvilleIntegrable_haar1D {ν : ℝ} (hν : 0 < ν) (s p : ℕ) (t : ℝ) :
    RiemannLiouvilleIntegrable ν 0 (haar1D s p) t :=
  riemannLiouvilleIntegrable_of_measurable_abs_le hν (measurable_haar1D s p) (abs_haar1D_le_one s p)

private lemma integrableOn_mul_of_continuousOn_Icc {a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : IntegrableOn g (Ioo a b))
    (hg_nn : ∀ s ∈ Ioo a b, 0 ≤ g s) : IntegrableOn (fun s ↦ f s * g s) (Ioo a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (hg.const_mul M).mono'
    ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo |>.mul
      hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn s hs), ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM s (Ioo_subset_Icc_self hs)) (hg_nn s hs)

private lemma riemannLiouvilleIntegrable_posRpow_sing {μ ν c t : ℝ} (hμ : 0 < μ) (hν : -1 < ν)
    (hc : 0 ≤ c) :
    RiemannLiouvilleIntegrable μ 0 (fun s ↦ if c < s then (s - c) ^ ν else 0) t := by
  rcases le_or_gt t c with hle | hlt
  · exact (integrableOn_zero (μ := volume) (s := Ioo 0 t)).congr_fun
      (fun s hs ↦ by simp [not_lt.mpr (hs.2.le.trans hle)]) measurableSet_Ioo
  · rw [riemannLiouvilleIntegrable_iff, ← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← Ioc_union_Ioc_eq_Ioc hc hlt.le]
    let m : ℝ := (c + t) / 2
    have hcm : c < m := by dsimp only [m]; linarith
    have hmt : m < t := by dsimp only [m]; linarith
    have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
    have h0c : IntegrableOn (fun s ↦ ((t - s) ^ (μ - 1) / Real.Gamma μ) •
        (if c < s then (s - c) ^ ν else 0)) (Ioc 0 c) :=
      (integrableOn_zero (μ := volume) (s := Ioc 0 c)).congr_fun
        (fun s hs ↦ by simp [not_lt.mpr hs.2]) measurableSet_Ioc
    have hleft : IntegrableOn (fun s ↦ ((t - s) ^ (μ - 1) / Real.Gamma μ) •
        (if c < s then (s - c) ^ ν else 0)) (Ioc c m) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      have hpow : IntegrableOn (fun s : ℝ ↦ (s - c) ^ ν) (Ioo c m) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hcm.le).mp (by
          simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow' hν
            (a := (0 : ℝ)) (b := m - c)).comp_sub_right c)
      have hcontL : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (μ - 1) / Real.Gamma μ) (Icc c m) :=
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun s hs ↦ Or.inl (by dsimp only [Pi.sub_apply, id]; linarith [hs.2])).div_const _
      refine (integrableOn_mul_of_continuousOn_Icc hcontL hpow
        fun s hs ↦ Real.rpow_nonneg (sub_pos.mpr hs.1).le _).congr_fun
        (fun s hs ↦ by simp [hs.1]) measurableSet_Ioo
    have hright : IntegrableOn (fun s ↦ ((t - s) ^ (μ - 1) / Real.Gamma μ) •
        (if c < s then (s - c) ^ ν else 0)) (Ioc m t) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      have hcontR : ContinuousOn (fun s : ℝ ↦ (s - c) ^ ν) (Icc m t) :=
        ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const)
          fun s hs ↦ Or.inl (by linarith [hs.1])
      refine (integrableOn_mul_of_continuousOn_Icc hcontR
        ((integrableOn_sub_rpow_Ioo_local hμ hmt.le).div_const (Real.Gamma μ))
        fun s hs ↦ div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hG.le).congr_fun
        (fun s hs ↦ by simp only [smul_eq_mul, hcm.trans hs.1, ↓reduceIte]; ring) measurableSet_Ioo
    exact h0c.union ((Ioc_union_Ioc_eq_Ioc hcm.le hmt.le) ▸ hleft.union hright)

private lemma riemannLiouvilleIntegral_ite_Ioi_eq {μ c t : ℝ} {f : ℝ → ℝ} (hc : 0 ≤ c) :
    riemannLiouvilleIntegral μ 0 (fun s ↦ if c < s then f s else 0) t =
      riemannLiouvilleIntegral μ c f t := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
    setIntegral_congr_fun measurableSet_Ioo
      (g := (Ioi c).indicator fun s ↦ ((t - s) ^ (μ - 1) / Real.Gamma μ) • f s)
      fun s _ ↦ by by_cases hs : c < s <;> simp [hs],
    setIntegral_indicator measurableSet_Ioi]
  rw [show Ioo 0 t ∩ Ioi c = Ioo c t by
    ext s; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
    exact ⟨fun ⟨⟨_, hst⟩, hcs⟩ ↦ ⟨hcs, hst⟩, fun ⟨hcs, hst⟩ ↦ ⟨⟨hc.trans_lt hcs, hst⟩, hcs⟩⟩]

private lemma riemannLiouvilleIntegral_indicator_Ico_all {ν a b : ℝ} (hν : 0 < ν)
    (ha : 0 ≤ a) (hab : a ≤ b) (t : ℝ) :
    riemannLiouvilleIntegral ν 0 ((Ico a b).indicator (1 : ℝ → ℝ)) t =
      (posRpow ν a t - posRpow ν b t) / Real.Gamma (ν + 1) := by
  rcases le_or_gt t a with hta | hat
  · rw [posRpow_of_le hν.ne' hta, posRpow_of_le hν.ne' (hta.trans hab), sub_self, zero_div,
      riemannLiouvilleIntegral_def]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      simp [indicator_of_notMem (show s ∉ Ico a b from fun h ↦ by linarith [hs.2, h.1])]
  · let u : ℝ := min b t
    have hpull : riemannLiouvilleIntegral ν 0 ((Ico a b).indicator (1 : ℝ → ℝ)) t =
        (∫ s in Ioo a u, (t - s) ^ (ν - 1)) / Real.Gamma ν := by
      rw [riemannLiouvilleIntegral_def, ← integral_div,
        setIntegral_congr_fun measurableSet_Ioo
          (g := (Ico a b).indicator fun s ↦ (t - s) ^ (ν - 1) / Real.Gamma ν)
          fun s _ ↦ by by_cases hs : s ∈ Ico a b <;> simp [hs],
        setIntegral_indicator measurableSet_Ico]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [show Ioo 0 t ∩ Ico 0 b = Ioo 0 u by
          ext s; simp only [mem_inter_iff, mem_Ioo, mem_Ico, u, lt_min_iff]
          exact ⟨fun ⟨⟨h0, ht⟩, _, hb⟩ ↦ ⟨h0, hb, ht⟩,
            fun ⟨h0, hb, ht⟩ ↦ ⟨⟨h0, ht⟩, h0.le, hb⟩⟩]
      · rw [show Ioo 0 t ∩ Ico a b = Ico a u by
          ext s; simp only [mem_inter_iff, mem_Ioo, mem_Ico, u, lt_min_iff]
          exact ⟨fun ⟨⟨_, ht⟩, has, hb⟩ ↦ ⟨has, hb, ht⟩,
            fun ⟨has, hb, ht⟩ ↦ ⟨⟨ha_pos.trans_le has, ht⟩, has, hb⟩⟩,
          integral_Ico_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
    rw [hpull, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (le_min hab hat.le),
      intervalIntegral.integral_comp_sub_left (fun v ↦ v ^ (ν - 1)) t,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, div_div, ← Real.Gamma_add_one hν.ne',
      posRpow_of_ge ν hat.le, posRpow_def,
      show t - u = max (t - b) 0 by
        dsimp only [u]; rcases le_total b t with hbt | htb
        · rw [min_eq_left hbt, max_eq_left (sub_nonneg.mpr hbt)]
        · rw [min_eq_right htb, sub_self, max_eq_right (sub_nonpos.mpr htb)]]

/-- Left-sided Riemann–Liouville fractional integral of $\mathbf{1}_{[a, b)}$ ($0 \le a \le b$):
$(I_{0^+}^\nu \mathbf{1}_{[a, b)})(t) = ((t - a)_+^\nu - (t - b)_+^\nu) / \Gamma(\nu + 1)$. -/
theorem riemannLiouvilleIntegral_indicator_Ico {ν a b : ℝ} (hν : 0 < ν) (ha : 0 ≤ a)
    (hab : a ≤ b) (t : ℝ) :
    riemannLiouvilleIntegral ν 0 ((Ico a b).indicator (1 : ℝ → ℝ)) t =
      (posRpow ν a t - posRpow ν b t) / Real.Gamma (ν + 1) :=
  riemannLiouvilleIntegral_indicator_Ico_all hν ha hab t

/-- Riemann–Liouville fractional integral of $s \mapsto \mathbf{1}_{c < s} (s - c)^\nu$
($\mu > 0$, $\nu > -1$, $\mu + \nu > 0$, $c \ge 0$). -/
theorem riemannLiouvilleIntegral_posRpow {μ ν c : ℝ} (hμ : 0 < μ) (hν : -1 < ν)
    (hc : 0 ≤ c) (hμν : 0 < μ + ν) (t : ℝ) :
    riemannLiouvilleIntegral μ 0 (fun s ↦ if c < s then (s - c) ^ ν else 0) t =
      Real.Gamma (ν + 1) / Real.Gamma (μ + ν + 1) * posRpow (μ + ν) c t := by
  rw [riemannLiouvilleIntegral_ite_Ioi_eq hc]
  rcases le_or_gt t c with htc | hct
  · rw [riemannLiouvilleIntegral_of_le htc, posRpow_of_le hμν.ne' htc, mul_zero]
  · rw [riemannLiouvilleIntegral_sub_rpow hμ hν hct, posRpow_of_ge (μ + ν) hct.le]

/-- Specialized Riemann–Liouville fractional integral of `posRpow ν c`
for $\mu > 0$, $\nu > 0$, and $c \ge 0$. -/
theorem riemannLiouvilleIntegral_posRpow_of_pos {μ ν c : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hc : 0 ≤ c) (t : ℝ) :
    riemannLiouvilleIntegral μ 0 (posRpow ν c) t =
      Real.Gamma (ν + 1) / Real.Gamma (μ + ν + 1) * posRpow (μ + ν) c t := by
  rw [riemannLiouvilleIntegral_congr (g := fun s ↦ if c < s then (s - c) ^ ν else 0) fun s _ ↦ by
      by_cases hcs : c < s
      · simp only [hcs, ↓reduceIte, posRpow_of_ge ν hcs.le]
      · simp only [hcs, ↓reduceIte, posRpow_of_le hν.ne' (not_lt.mp hcs)],
    riemannLiouvilleIntegral_posRpow hμ (by linarith) hc (by linarith) t]

/-- Critical cancellation at $\nu = \alpha - 2 \in (-1, 0)$ ($1 < \alpha < 2$, $c \ge 0$):
$I_{0^+}^{2 - \alpha}(\mathbf{1}_{c < s}(s - c)^{\alpha - 2}/\Gamma(\alpha - 1))(t)
= \mathbf{1}_{c < t}$. -/
theorem riemannLiouvilleIntegral_posRpow_inv_gamma_cancel {α c : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc : 0 ≤ c) (t : ℝ) :
    riemannLiouvilleIntegral (2 - α) 0
        (fun s ↦ if c < s then (s - c) ^ (α - 2) / Real.Gamma (α - 1) else 0) t =
      if c < t then 1 else 0 := by
  rw [riemannLiouvilleIntegral_ite_Ioi_eq hc]
  rcases le_or_gt t c with htc | hct
  · simp only [not_lt.mpr htc, ↓reduceIte, riemannLiouvilleIntegral_of_le htc]
  · simp only [hct, ↓reduceIte]
    have hG : 0 < Real.Gamma (α - 1) := Real.Gamma_pos_of_pos (by linarith)
    rw [show (fun s : ℝ ↦ (s - c) ^ (α - 2) / Real.Gamma (α - 1)) =
        (Real.Gamma (α - 1))⁻¹ • fun s : ℝ ↦ (s - c) ^ (α - 2) from
      funext fun s ↦ by simp [div_eq_inv_mul],
      riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) hct,
      show α - 2 + 1 = α - 1 by ring, show 2 - α + (α - 2) + 1 = 1 by ring,
      show 2 - α + (α - 2) = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
      inv_mul_cancel₀ hG.ne']

/-! ### 2. Closed-Form Fractional Integrals of 1D Haar Wavelets -/

private lemma riemannLiouvilleIntegral_haar1D_zero_all {ν : ℝ} (hν : 0 < ν) (p : ℕ) (t : ℝ) :
    riemannLiouvilleIntegral ν 0 (haar1D 0 p) t =
      (posRpow ν 0 t - posRpow ν 1 t) / Real.Gamma (ν + 1) := by
  rw [show haar1D 0 p = (Ico (0 : ℝ) 1).indicator (1 : ℝ → ℝ) from funext (haar1D_zero p)]
  exact riemannLiouvilleIntegral_indicator_Ico_all hν le_rfl zero_le_one t

private lemma riemannLiouvilleIntegral_haar1D_succ_all {ν : ℝ} (hν : 0 < ν) (j p : ℕ) (t : ℝ) :
    riemannLiouvilleIntegral ν 0 (haar1D (j + 1) p) t =
      (posRpow ν ((2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) t -
        2 * posRpow ν ((2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))) t +
        posRpow ν ((2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))) t) /
      Real.Gamma (ν + 1) := by
  have hδ : (0 : ℝ) < (2 : ℝ) ^ (-((j : ℤ) + 1)) := zpow_pos two_pos _
  set u₁ : ℝ := (2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))
  set u₂ : ℝ := (2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))
  set u₃ : ℝ := (2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))
  have hfn : haar1D (j + 1) p =
      (Ico u₁ u₂).indicator (1 : ℝ → ℝ) - (Ico u₂ u₃).indicator (1 : ℝ → ℝ) := funext fun x ↦ by
    rw [haar1D_succ, Pi.sub_apply, dyadicInterval1D_def, dyadicInterval1D_def]; push_cast
    rw [show (2 * (p : ℝ) + 1 + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1)) = u₃ by dsimp only [u₃]; ring]
  rw [hfn, riemannLiouvilleIntegral_sub (riemannLiouvilleIntegrable_indicator_Ico hν)
      (riemannLiouvilleIntegrable_indicator_Ico hν),
    riemannLiouvilleIntegral_indicator_Ico_all hν (mul_nonneg (by positivity) hδ.le)
      (by dsimp only [u₁, u₂]; nlinarith) t,
    riemannLiouvilleIntegral_indicator_Ico_all hν (mul_nonneg (by positivity) hδ.le)
      (by dsimp only [u₂, u₃]; nlinarith) t]
  ring

/-- Closed-form Riemann–Liouville fractional integral of $h_{0, p} = \mathbf{1}_{[0, 1)}$. -/
theorem riemannLiouvilleIntegral_haar1D_zero {ν : ℝ} (hν : 0 < ν) (p : ℕ) (t : ℝ) :
    riemannLiouvilleIntegral ν 0 (haar1D 0 p) t =
      (posRpow ν 0 t - posRpow ν 1 t) / Real.Gamma (ν + 1) :=
  riemannLiouvilleIntegral_haar1D_zero_all hν p t

/-- On $[0, 1]$, $I_{0^+}^\nu h_{0, p}(t) = t^\nu / \Gamma(\nu + 1)$. -/
theorem riemannLiouvilleIntegral_haar1D_zero_of_mem_Icc {ν : ℝ} (hν : 0 < ν) (p : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    riemannLiouvilleIntegral ν 0 (haar1D 0 p) t = t ^ ν / Real.Gamma (ν + 1) := by
  rw [riemannLiouvilleIntegral_haar1D_zero hν p t, posRpow_of_ge ν ht.1, sub_zero,
    posRpow_of_le hν.ne' ht.2, sub_zero]

/-- Closed-form Riemann–Liouville fractional integral of $h_{j + 1, p}$ with breakpoints
$u_k = (2p + k - 1) 2^{-(j + 1)}$ ($k = 1, 2, 3$). -/
theorem riemannLiouvilleIntegral_haar1D_succ {ν : ℝ} (hν : 0 < ν) (j p : ℕ) (t : ℝ) :
    riemannLiouvilleIntegral ν 0 (haar1D (j + 1) p) t =
      (posRpow ν ((2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) t -
        2 * posRpow ν ((2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))) t +
        posRpow ν ((2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))) t) /
      Real.Gamma (ν + 1) :=
  riemannLiouvilleIntegral_haar1D_succ_all hν j p t

/-- Region 1 ($t \le u_1$): $I_{0^+}^\nu h_{j+1, p}(t) = 0$. -/
theorem riemannLiouvilleIntegral_haar1D_succ_of_le_left {ν : ℝ} (hν : 0 < ν) (j p : ℕ) {t : ℝ}
    (ht : t ≤ (2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) :
    riemannLiouvilleIntegral ν 0 (haar1D (j + 1) p) t = 0 := by
  have hδ : (0 : ℝ) < (2 : ℝ) ^ (-((j : ℤ) + 1)) := zpow_pos two_pos _
  rw [riemannLiouvilleIntegral_haar1D_succ_all hν j p t, posRpow_of_le hν.ne' ht,
    posRpow_of_le hν.ne' (by nlinarith), posRpow_of_le hν.ne' (by nlinarith)]; ring

/-- Region 2 ($u_1 \le t \le u_2$):
$I_{0^+}^\nu h_{j+1, p}(t) = (t - u_1)^\nu / \Gamma(\nu + 1)$. -/
theorem riemannLiouvilleIntegral_haar1D_succ_of_mem_left {ν : ℝ} (hν : 0 < ν) (j p : ℕ) {t : ℝ}
    (ht₁ : (2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1)) ≤ t)
    (ht₂ : t ≤ (2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))) :
    riemannLiouvilleIntegral ν 0 (haar1D (j + 1) p) t =
      (t - (2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) ^ ν / Real.Gamma (ν + 1) := by
  have hδ : (0 : ℝ) < (2 : ℝ) ^ (-((j : ℤ) + 1)) := zpow_pos two_pos _
  rw [riemannLiouvilleIntegral_haar1D_succ_all hν j p t, posRpow_of_ge ν ht₁,
    posRpow_of_le hν.ne' ht₂, posRpow_of_le hν.ne' (by nlinarith)]; ring

/-- Region 3 ($u_2 \le t \le u_3$):
$I_{0^+}^\nu h_{j+1, p}(t) = ((t - u_1)^\nu - 2 (t - u_2)^\nu) / \Gamma(\nu + 1)$. -/
theorem riemannLiouvilleIntegral_haar1D_succ_of_mem_right {ν : ℝ} (hν : 0 < ν) (j p : ℕ) {t : ℝ}
    (ht₂ : (2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1)) ≤ t)
    (ht₃ : t ≤ (2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))) :
    riemannLiouvilleIntegral ν 0 (haar1D (j + 1) p) t =
      ((t - (2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) ^ ν -
        2 * (t - (2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))) ^ ν) / Real.Gamma (ν + 1) := by
  have hδ : (0 : ℝ) < (2 : ℝ) ^ (-((j : ℤ) + 1)) := zpow_pos two_pos _
  rw [riemannLiouvilleIntegral_haar1D_succ_all hν j p t, posRpow_of_ge ν (by nlinarith),
    posRpow_of_ge ν ht₂, posRpow_of_le hν.ne' ht₃]; ring

/-- Region 4 ($u_3 \le t$):
$I_{0^+}^\nu h_{j+1, p}(t) =
((t - u_1)^\nu - 2 (t - u_2)^\nu + (t - u_3)^\nu) / \Gamma(\nu + 1)$. -/
theorem riemannLiouvilleIntegral_haar1D_succ_of_ge_right {ν : ℝ} (hν : 0 < ν) (j p : ℕ) {t : ℝ}
    (ht₃ : (2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1)) ≤ t) :
    riemannLiouvilleIntegral ν 0 (haar1D (j + 1) p) t =
      ((t - (2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) ^ ν -
        2 * (t - (2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))) ^ ν +
        (t - (2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))) ^ ν) / Real.Gamma (ν + 1) := by
  have hδ : (0 : ℝ) < (2 : ℝ) ^ (-((j : ℤ) + 1)) := zpow_pos two_pos _
  rw [riemannLiouvilleIntegral_haar1D_succ_all hν j p t, posRpow_of_ge ν (by nlinarith),
    posRpow_of_ge ν (by nlinarith), posRpow_of_ge ν ht₃]

/-- For $\nu > 0$, $t \mapsto I_{0^+}^\nu h_{s, p}(t)$ is continuous on $[0, \infty)$. -/
theorem continuousOn_riemannLiouvilleIntegral_haar1D {ν : ℝ} (hν : 0 < ν) (s p : ℕ) :
    ContinuousOn (riemannLiouvilleIntegral ν 0 (haar1D s p)) (Ici 0) := by
  cases s with
  | zero =>
    rw [show riemannLiouvilleIntegral ν 0 (haar1D 0 p) =
        fun t ↦ (posRpow ν 0 t - posRpow ν 1 t) / Real.Gamma (ν + 1) from
      funext (riemannLiouvilleIntegral_haar1D_zero_all hν p)]
    exact (((continuous_posRpow hν 0).sub (continuous_posRpow hν 1)).div_const _).continuousOn
  | succ j =>
    rw [show riemannLiouvilleIntegral ν 0 (haar1D (j + 1) p) = fun t ↦
        (posRpow ν ((2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) t -
          2 * posRpow ν ((2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))) t +
          posRpow ν ((2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))) t) /
        Real.Gamma (ν + 1) from funext (riemannLiouvilleIntegral_haar1D_succ_all hν j p)]
    exact ((((continuous_posRpow hν _).sub (continuous_const.mul (continuous_posRpow hν _))).add
      (continuous_posRpow hν _)).div_const _).continuousOn

private lemma hasDerivAt_riemannLiouvilleIntegral_haar1D_all {α : ℝ} (hα : 1 < α) (s p : ℕ)
    (t : ℝ) :
    HasDerivAt (riemannLiouvilleIntegral α 0 (haar1D s p))
      (riemannLiouvilleIntegral (α - 1) 0 (haar1D s p) t) t := by
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hG : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα0.ne'
  cases s with
  | zero =>
    rw [show riemannLiouvilleIntegral α 0 (haar1D 0 p) =
        fun x ↦ (posRpow α 0 x - posRpow α 1 x) / Real.Gamma (α + 1) from
      funext (riemannLiouvilleIntegral_haar1D_zero_all hα0 p),
      riemannLiouvilleIntegral_haar1D_zero_all hα1 p t, sub_add_cancel]
    refine (((hasDerivAt_posRpow hα 0 t).sub
      (hasDerivAt_posRpow hα 1 t)).div_const _).congr_deriv ?_
    rw [hG]; field_simp [hα0.ne', (Real.Gamma_pos_of_pos hα0).ne']
  | succ j =>
    let u₁ : ℝ := (2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))
    let u₂ : ℝ := (2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))
    let u₃ : ℝ := (2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))
    rw [show riemannLiouvilleIntegral α 0 (haar1D (j + 1) p) =
        fun x ↦ (posRpow α u₁ x - 2 * posRpow α u₂ x + posRpow α u₃ x) / Real.Gamma (α + 1) from
      funext (riemannLiouvilleIntegral_haar1D_succ_all hα0 j p),
      riemannLiouvilleIntegral_haar1D_succ_all hα1 j p t, sub_add_cancel]
    refine ((((hasDerivAt_posRpow hα u₁ t).sub ((hasDerivAt_posRpow hα u₂ t).const_mul 2)).add
      (hasDerivAt_posRpow hα u₃ t)).div_const (Real.Gamma (α + 1))).congr_deriv ?_
    rw [show α * posRpow (α - 1) u₁ t - 2 * (α * posRpow (α - 1) u₂ t) +
          α * posRpow (α - 1) u₃ t =
        α * (posRpow (α - 1) u₁ t - 2 * posRpow (α - 1) u₂ t +
          posRpow (α - 1) u₃ t) by ring, hG, mul_div_mul_left _ _ hα0.ne']

/-- For $\alpha > 1$ and $t \in \mathbb{R}$, $(I_{0^+}^\alpha h_{s, p})'(t) =
I_{0^+}^{\alpha - 1} h_{s, p}(t)$. -/
theorem hasDerivAt_riemannLiouvilleIntegral_haar1D {α : ℝ} (hα : 1 < α) (s p : ℕ) (t : ℝ) :
    HasDerivAt (riemannLiouvilleIntegral α 0 (haar1D s p))
      (riemannLiouvilleIntegral (α - 1) 0 (haar1D s p) t) t :=
  hasDerivAt_riemannLiouvilleIntegral_haar1D_all hα s p t

/-- For $\alpha > 1$, the derivative within $[0, 1]$ of $I_{0^+}^\alpha h_{s, p}$ at any
$t \in \mathbb{R}$ is $I_{0^+}^{\alpha - 1} h_{s, p}(t)$. -/
theorem hasDerivWithinAt_riemannLiouvilleIntegral_haar1D_Icc {α : ℝ} (hα : 1 < α) (s p : ℕ)
    (t : ℝ) :
    HasDerivWithinAt (riemannLiouvilleIntegral α 0 (haar1D s p))
      (riemannLiouvilleIntegral (α - 1) 0 (haar1D s p) t) (Icc 0 1) t :=
  (hasDerivAt_riemannLiouvilleIntegral_haar1D_all hα s p t).hasDerivWithinAt

/-- Semigroup identity: for $\mu, \nu > 0$ and $t \in \mathbb{R}$,
$I_{0^+}^\mu (I_{0^+}^\nu h_{s, p})(t) = I_{0^+}^{\mu + \nu} h_{s, p}(t)$. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleIntegral_haar1D {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (s p : ℕ) (t : ℝ) :
    riemannLiouvilleIntegral μ 0 (riemannLiouvilleIntegral ν 0 (haar1D s p)) t =
      riemannLiouvilleIntegral (μ + ν) 0 (haar1D s p) t := by
  have hGν : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hGμν : 0 < Real.Gamma (μ + ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hint (c : ℝ) : RiemannLiouvilleIntegrable μ 0 (posRpow ν c) t :=
    ContinuousOn.riemannLiouvilleIntegrable hμ (continuous_posRpow hν c).continuousOn
  cases s with
  | zero =>
    rw [show riemannLiouvilleIntegral ν 0 (haar1D 0 p) =
        (Real.Gamma (ν + 1))⁻¹ • (posRpow ν 0 - posRpow ν 1) from funext fun x ↦ by
      rw [riemannLiouvilleIntegral_haar1D_zero_all hν p x, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, inv_mul_eq_div],
      riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_sub (hint 0) (hint 1),
      riemannLiouvilleIntegral_posRpow_of_pos hμ hν le_rfl t,
      riemannLiouvilleIntegral_posRpow_of_pos hμ hν zero_le_one t,
      riemannLiouvilleIntegral_haar1D_zero (by linarith) p t]
    field_simp [hGν.ne', hGμν.ne']
  | succ j =>
    have hδ : (0 : ℝ) < (2 : ℝ) ^ (-((j : ℤ) + 1)) := zpow_pos two_pos _
    let u₁ : ℝ := (2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))
    let u₂ : ℝ := (2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))
    let u₃ : ℝ := (2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))
    rw [show riemannLiouvilleIntegral ν 0 (haar1D (j + 1) p) =
        (Real.Gamma (ν + 1))⁻¹ • ((posRpow ν u₁ - (2 : ℝ) • posRpow ν u₂) + posRpow ν u₃) from
      funext fun x ↦ by
        rw [riemannLiouvilleIntegral_haar1D_succ_all hν j p x]
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, inv_mul_eq_div,
          u₁, u₂, u₃],
      riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_add ((hint u₁).sub ((hint u₂).smul 2)) (hint u₃),
      riemannLiouvilleIntegral_sub (hint u₁) ((hint u₂).smul 2),
      riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_posRpow_of_pos hμ hν (mul_nonneg (by positivity) hδ.le) t,
      riemannLiouvilleIntegral_posRpow_of_pos hμ hν (mul_nonneg (by positivity) hδ.le) t,
      riemannLiouvilleIntegral_posRpow_of_pos hμ hν (mul_nonneg (by positivity) hδ.le) t,
      riemannLiouvilleIntegral_haar1D_succ (by linarith) j p t]
    field_simp [hGν.ne', hGμν.ne']

/-- The finite set of jump discontinuity points of `haar1D s p`: $\{0, 1\}$ for $s = 0$, and
$\{u_1, u_2, u_3\}$ for $s = j + 1$. -/
noncomputable def haar1DJumps : ℕ → ℕ → Set ℝ
  | 0, _ => {(0 : ℝ), 1}
  | j + 1, p =>
      {(2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1)),
        (2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1)),
        (2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))}

@[simp, grind =] theorem haar1DJumps_zero (p : ℕ) : haar1DJumps 0 p = {(0 : ℝ), 1} := by
  rw [haar1DJumps]

@[simp, grind =] theorem haar1DJumps_succ (j p : ℕ) :
    haar1DJumps (j + 1) p =
      {(2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1)),
        (2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1)),
        (2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))} := by
  rw [haar1DJumps]

private lemma indicator_Ico_eq_step_sub {a b t : ℝ} (hab : a ≤ b) (ha : t ≠ a) (hb : t ≠ b) :
    (Ico a b).indicator (1 : ℝ → ℝ) t =
      (if a < t then 1 else 0) - (if b < t then 1 else 0) := by
  rcases lt_or_gt_of_ne ha with h1 | h1
  · simp only [not_lt.mpr h1.le, not_lt.mpr (h1.le.trans hab), ↓reduceIte,
      indicator_of_notMem (show t ∉ Ico a b from fun h ↦ by linarith [h.1]), sub_self]
  · rcases lt_or_gt_of_ne hb with h2 | h2
    · simp only [h1, not_lt.mpr h2.le, ↓reduceIte,
        indicator_of_mem (show t ∈ Ico a b from ⟨h1.le, h2⟩), Pi.one_apply, sub_zero]
    · simp only [h1, h2, ↓reduceIte,
        indicator_of_notMem (show t ∉ Ico a b from fun h ↦ by linarith [h.2]), sub_self]

private lemma haar1D_succ_eq_step_comb {j p : ℕ} {t : ℝ} (ht : t ∉ haar1DJumps (j + 1) p) :
    haar1D (j + 1) p t =
      (if (2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1)) < t then 1 else 0) -
        2 * (if (2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1)) < t then 1 else 0) +
        (if (2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1)) < t then 1 else 0) := by
  have hδ : (0 : ℝ) < (2 : ℝ) ^ (-((j : ℤ) + 1)) := zpow_pos two_pos _
  simp only [haar1DJumps_succ, mem_insert_iff, mem_singleton_iff, not_or] at ht
  set u₁ : ℝ := (2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))
  set u₂ : ℝ := (2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))
  set u₃ : ℝ := (2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))
  rw [haar1D_succ, dyadicInterval1D_def, dyadicInterval1D_def]; push_cast
  rw [show (2 * (p : ℝ) + 1 + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1)) = u₃ by dsimp only [u₃]; ring,
    indicator_Ico_eq_step_sub (by dsimp only [u₁, u₂]; nlinarith) ht.1 ht.2.1,
    indicator_Ico_eq_step_sub (by dsimp only [u₂, u₃]; nlinarith) ht.2.1 ht.2.2]
  ring

private noncomputable def singPow (α c x : ℝ) : ℝ :=
  if c < x then (x - c) ^ (α - 2) / Real.Gamma (α - 1) else 0

private lemma iteratedDeriv_two_haar1D_eq {α : ℝ} (hα : 1 < α)
    (s p : ℕ) {x : ℝ} (hx : x ∉ haar1DJumps s p) :
    iteratedDeriv 2 (riemannLiouvilleIntegral α 0 (haar1D s p)) x =
      match s with
      | 0 => singPow α 0 x - singPow α 1 x
      | j + 1 =>
          singPow α ((2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) x -
          2 * singPow α ((2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))) x +
          singPow α ((2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))) x := by
  have hα1 : 0 < α - 1 := by linarith
  have hG : Real.Gamma α = (α - 1) * Real.Gamma (α - 1) := by
    simpa [sub_add_cancel] using Real.Gamma_add_one hα1.ne'
  have hG1 : 0 < Real.Gamma (α - 1) := Real.Gamma_pos_of_pos hα1
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (riemannLiouvilleIntegral α 0 (haar1D s p)) =
      riemannLiouvilleIntegral (α - 1) 0 (haar1D s p) from
    funext fun y ↦ (hasDerivAt_riemannLiouvilleIntegral_haar1D_all hα s p y).deriv]
  have hterm (c : ℝ) (hxc : x ≠ c) :
      HasDerivAt (fun y ↦ posRpow (α - 1) c y / Real.Gamma α) (singPow α c x) x := by
    refine ((hasDerivAt_posRpow_of_ne hα1 hxc).div_const (Real.Gamma α)).congr_deriv ?_
    dsimp only [singPow]; split_ifs
    · rw [hG, show α - 1 - 1 = α - 2 by ring]; field_simp [hα1.ne', hG1.ne']
    · exact zero_div _
  cases s with
  | zero =>
    simp only [haar1DJumps_zero, mem_insert_iff, mem_singleton_iff, not_or] at hx
    rw [show riemannLiouvilleIntegral (α - 1) 0 (haar1D 0 p) =
        fun y ↦ posRpow (α - 1) 0 y / Real.Gamma α - posRpow (α - 1) 1 y / Real.Gamma α from
      funext fun y ↦ by rw [riemannLiouvilleIntegral_haar1D_zero_all hα1 p y, sub_add_cancel,
        sub_div]]
    exact ((hterm 0 hx.1).sub (hterm 1 hx.2)).deriv
  | succ j =>
    simp only [haar1DJumps_succ, mem_insert_iff, mem_singleton_iff, not_or] at hx
    rw [show riemannLiouvilleIntegral (α - 1) 0 (haar1D (j + 1) p) = fun y ↦
        posRpow (α - 1) ((2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))) y / Real.Gamma α -
          2 * (posRpow (α - 1) ((2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))) y / Real.Gamma α) +
          posRpow (α - 1) ((2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))) y / Real.Gamma α from
      funext fun y ↦ by rw [riemannLiouvilleIntegral_haar1D_succ_all hα1 j p y, sub_add_cancel]
                        ring]
    exact (((hterm _ hx.1).sub ((hterm _ hx.2.1).const_mul 2)).add (hterm _ hx.2.2)).deriv

/-- Second-order fractional recovery for $1 < \alpha < 2$: away from `haar1DJumps s p`,
$I_{0^+}^{2 - \alpha} \bigl((I_{0^+}^\alpha h_{s, p})''\bigr)(t) = h_{s, p}(t)$. -/
theorem riemannLiouvilleIntegral_haar1D_second_deriv_recovery {α : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (s p : ℕ) {t : ℝ} (ht : t ∉ haar1DJumps s p) :
    riemannLiouvilleIntegral (2 - α) 0
        (iteratedDeriv 2 (riemannLiouvilleIntegral α 0 (haar1D s p))) t =
      haar1D s p t := by
  have hint (c : ℝ) (hc : 0 ≤ c) : RiemannLiouvilleIntegrable (2 - α) 0 (singPow α c) t :=
    ((riemannLiouvilleIntegrable_posRpow_sing (μ := 2 - α) (ν := α - 2) (c := c) (t := t)
      (by linarith) (by linarith) hc).smul (Real.Gamma (α - 1))⁻¹).congr_fun (fun x _ ↦ by
      dsimp only [singPow, Pi.smul_apply, smul_eq_mul]
      by_cases hcx : c < x
      · simp only [hcx, ↓reduceIte]; ring
      · simp [hcx]) measurableSet_Ioo
  have hcancel (c : ℝ) (hc : 0 ≤ c) :
      riemannLiouvilleIntegral (2 - α) 0 (singPow α c) t = if c < t then 1 else 0 :=
    riemannLiouvilleIntegral_posRpow_inv_gamma_cancel hα1 hα2 hc t
  have hae : ∀ᵐ x ∂volume, x ∉ haar1DJumps s p := by
    rw [ae_iff]; simp only [not_not]
    cases s with
    | zero => exact ((Set.finite_singleton _).insert _).measure_zero volume
    | succ j => exact (((Set.finite_singleton _).insert _).insert _).measure_zero volume
  cases s with
  | zero =>
    have hne : t ≠ 0 ∧ t ≠ 1 := by
      simpa [haar1DJumps_zero, mem_insert_iff, mem_singleton_iff, not_or] using ht
    have hcongr : riemannLiouvilleIntegral (2 - α) 0
          (iteratedDeriv 2 (riemannLiouvilleIntegral α 0 (haar1D 0 p))) t =
        riemannLiouvilleIntegral (2 - α) 0 (singPow α 0 - singPow α 1) t :=
      setIntegral_congr_ae measurableSet_Ioo (by
        filter_upwards [hae] with x hx _
        rw [iteratedDeriv_two_haar1D_eq hα1 0 p hx]; rfl)
    rw [hcongr, riemannLiouvilleIntegral_sub (hint 0 le_rfl) (hint 1 zero_le_one),
      hcancel 0 le_rfl, hcancel 1 zero_le_one, haar1D_zero,
      indicator_Ico_eq_step_sub zero_le_one hne.1 hne.2]
  | succ j =>
    have hδ : (0 : ℝ) < (2 : ℝ) ^ (-((j : ℤ) + 1)) := zpow_pos two_pos _
    set u₁ : ℝ := (2 * (p : ℝ)) * (2 : ℝ) ^ (-((j : ℤ) + 1))
    set u₂ : ℝ := (2 * (p : ℝ) + 1) * (2 : ℝ) ^ (-((j : ℤ) + 1))
    set u₃ : ℝ := (2 * (p : ℝ) + 2) * (2 : ℝ) ^ (-((j : ℤ) + 1))
    have hcongr : riemannLiouvilleIntegral (2 - α) 0
          (iteratedDeriv 2 (riemannLiouvilleIntegral α 0 (haar1D (j + 1) p))) t =
        riemannLiouvilleIntegral (2 - α) 0
          ((singPow α u₁ - (2 : ℝ) • singPow α u₂) + singPow α u₃) t :=
      setIntegral_congr_ae measurableSet_Ioo (by
        filter_upwards [hae] with x hx _
        rw [iteratedDeriv_two_haar1D_eq hα1 (j + 1) p hx]; rfl)
    have hu1 : 0 ≤ u₁ := mul_nonneg (by positivity) hδ.le
    have hu2 : 0 ≤ u₂ := mul_nonneg (by positivity) hδ.le
    have hu3 : 0 ≤ u₃ := mul_nonneg (by positivity) hδ.le
    rw [hcongr,
      riemannLiouvilleIntegral_add ((hint u₁ hu1).sub ((hint u₂ hu2).smul 2)) (hint u₃ hu3),
      riemannLiouvilleIntegral_sub (hint u₁ hu1) ((hint u₂ hu2).smul 2),
      riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      hcancel u₁ hu1, hcancel u₂ hu2, hcancel u₃ hu3,
      haar1D_succ_eq_step_comb ht]

/-- Order-$2$ recovery: away from `haar1DJumps s p`, $(I_{0^+}^2 h_{s, p})''(t) = h_{s, p}(t)$. -/
theorem iteratedDeriv_two_riemannLiouvilleIntegral_haar1D (s p : ℕ) {t : ℝ}
    (ht : t ∉ haar1DJumps s p) :
    iteratedDeriv 2 (riemannLiouvilleIntegral 2 0 (haar1D s p)) t = haar1D s p t := by
  rw [iteratedDeriv_two_haar1D_eq one_lt_two s p ht]
  have h2 (c : ℝ) : singPow 2 c t = if c < t then 1 else 0 := by
    simp [singPow, show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_one]
  cases s with
  | zero =>
    have hne : t ≠ 0 ∧ t ≠ 1 := by
      simpa [haar1DJumps_zero, mem_insert_iff, mem_singleton_iff, not_or] using ht
    rw [haar1D_zero, indicator_Ico_eq_step_sub zero_le_one hne.1 hne.2, h2, h2]
  | succ j => dsimp only; rw [haar1D_succ_eq_step_comb ht, h2, h2, h2]

end PaperLib.MeasureTheory
