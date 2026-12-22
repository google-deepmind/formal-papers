/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Integral.SharpYoung.OneDim

/-!
# Multidimensional Tensorization, Multifold Sharp Young, and Small-Ball Bounds

This module proves Minkowski's integral inequality for `ℝ≥0∞`, lifts Beckner's one-dimensional
sharp Young convolution inequality to `Fin d → ℝ` and arbitrary finite-dimensional real normed
spaces equipped with additive Haar measures, extends it by induction to $k$-fold convolutions,
and derives sharp uniform-sum density and small-ball probability bounds.

## Main declarations

- Minkowski's integral inequality: `MeasureTheory.lintegral_rpow_lintegral_le`.
- Multidimensional sharp Young convolution inequality:
  `MeasureTheory.lintegral_rpow_conv_pi_le_becknerYoungConst`,
  `MeasureTheory.lintegral_rpow_conv_le_becknerYoungConst_of_isAddHaarMeasure`.
- Iterated convolution and multifold sharp Young inequality:
  `MeasureTheory.iteratedConv`, `MeasureTheory.iteratedConv_zero`,
  `MeasureTheory.iteratedConv_one`, `MeasureTheory.iteratedConv_two`,
  `MeasureTheory.iteratedConv_succ_succ`, `MeasureTheory.iteratedConv_snoc`,
  `MeasureTheory.Measurable.iteratedConv`,
  `MeasureTheory.lintegral_pi_prod_mul_comp_sum`,
  `MeasureTheory.lintegral_pi_prod_mul_indicator_sum`,
  `MeasureTheory.setLIntegral_iteratedConv_eq_snoc_zero`,
  `MeasureTheory.lintegral_rpow_iteratedConv_le_becknerYoungConst`,
  `MeasureTheory.iteratedConv_le_becknerYoungConst`.
- Exact constant identities:
  `MeasureTheory.becknerYoungConst_succ_div_pow_succ`,
  `MeasureTheory.becknerYoungConst_div_pred_pow`.
- Uniform-sum and small-ball probability bounds:
  `MeasureTheory.measureReal_sum_uniform_mem_le_linear`,
  `MeasureTheory.measureReal_sum_uniform_mem_le`,
  `MeasureTheory.measureReal_norm_sum_le_of_uniform_closedBall`,
  `MeasureTheory.measureReal_norm_sum_le_of_uniform_closedBall_witness`.

## References

* Dylan J. Altschuler, Pandelis Dodos, Konstantin Tikhomirov, Konstantinos Tyros, *A universal
  threshold for geometric embeddings of trees*, arXiv:2504.15212 (2025) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise

/-! ### Section 1: Minkowski's Integral Inequality for `ℝ≥0∞` -/

/-- **Minkowski's integral inequality** for `ℝ≥0∞`-valued measurable functions on `σ`-finite
measure spaces: for `1 ≤ r`,
$$\Bigl(\int \Bigl(\int F(x, y)\,d\mu(x)\Bigr)^r d\nu(y)\Bigr)^{1/r}
  \le \int \Bigl(\int F(x, y)^r\,d\nu(y)\Bigr)^{1/r} d\mu(x).$$ -/
theorem lintegral_rpow_lintegral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {r : ℝ} (hr : 1 ≤ r) {F : α × β → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, (∫⁻ x, F (x, y) ∂μ) ^ r ∂ν) ^ (1 / r) ≤
      ∫⁻ x, (∫⁻ y, F (x, y) ^ r ∂ν) ^ (1 / r) ∂μ := by
  rcases hr.eq_or_lt with rfl | hr1
  · simp only [div_one, ENNReal.rpow_one]
    exact (lintegral_lintegral_swap (f := fun x y ↦ F (x, y)) hF.aemeasurable).symm.le
  have hr0 : 0 < r := zero_lt_one.trans hr1
  set r' := r / (r - 1)
  have hrr' : r.HolderConjugate r' := Real.holderConjugate_iff.mpr ⟨hr1, by
    dsimp only [r']; field_simp [(sub_pos.mpr hr1).ne', hr0.ne']; ring⟩
  have hconj : 1 / r + 1 / r' = 1 := by simpa only [one_div] using hrr'.inv_add_inv_eq_one
  set h : β → ℝ≥0∞ := fun y ↦ ∫⁻ x, F (x, y) ∂μ
  have hh_meas : Measurable h := hF.lintegral_prod_left'
  set RHS := ∫⁻ x, (∫⁻ y, F (x, y) ^ r ∂ν) ^ (1 / r) ∂μ
  let hn : ℕ → β → ℝ≥0∞ := fun n y ↦ (spanningSets ν n).indicator (fun y ↦ min (h y) n) y
  have hn_meas : ∀ n, Measurable (hn n) := fun n ↦
    (hh_meas.min measurable_const).indicator (measurableSet_spanningSets ν n)
  have hn_mono : Monotone hn := fun m n hmn y ↦ by
    by_cases hm : y ∈ spanningSets ν m
    · have hn' : y ∈ spanningSets ν n := monotone_spanningSets ν hmn hm
      simp only [hn, Set.indicator_of_mem hm, Set.indicator_of_mem hn']
      exact min_le_min le_rfl (by exact_mod_cast hmn)
    · simp only [hn, Set.indicator_of_notMem hm, zero_le]
  have hn_sup : ∀ y, ⨆ n : ℕ, hn n y = h y := fun y ↦ by
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · by_cases hy : y ∈ spanningSets ν n <;> simp [hn, hy]
    · have hy_mem : y ∈ ⋃ n, spanningSets ν n := by rw [iUnion_spanningSets ν]; trivial
      obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hy_mem
      have hsub : h y ≤ ⨆ k : ℕ, min (h y) k := by
        rcases eq_or_ne (h y) ⊤ with htop | hfin
        · rw [htop]; refine le_of_eq (Eq.symm (iSup_eq_top.mpr fun b hb ↦ ?_))
          obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hb.ne; exact ⟨k, by simp [hk]⟩
        · obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hfin
          exact le_iSup_of_le k (by simp [min_eq_left hk.le])
      refine hsub.trans (iSup_le fun k ↦ le_iSup_of_le (max k N) ?_)
      have hmem : y ∈ spanningSets ν (max k N) := monotone_spanningSets ν (le_max_right k N) hN
      simp only [hn, Set.indicator_of_mem hmem]
      exact min_le_min le_rfl (by exact_mod_cast le_max_left k N)
  have h_le_RHS : ∀ n : ℕ, ∫⁻ y, hn n y ^ r ∂ν ≤ RHS ^ r := fun n ↦ by
    set Hn := ∫⁻ y, hn n y ^ r ∂ν
    have hHn_lt_top : Hn < ⊤ := by
      calc Hn ≤ ∫⁻ y, (spanningSets ν n).indicator (fun _ ↦ (n : ℝ≥0∞) ^ r) y ∂ν :=
            lintegral_mono fun y ↦ by
              by_cases hy : y ∈ spanningSets ν n
              · simp only [hn, Set.indicator_of_mem hy]
                exact ENNReal.rpow_le_rpow (min_le_right _ _) hr0.le
              · simp [hn, hy, ENNReal.zero_rpow_of_pos hr0]
        _ = (n : ℝ≥0∞) ^ r * ν (spanningSets ν n) := by
            rw [lintegral_indicator (measurableSet_spanningSets ν n), setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hr0.le
            (ENNReal.natCast_ne_top n)) (measure_spanningSets_lt_top ν n)
    by_cases hHn0 : Hn = 0
    · simp [hHn0]
    have hHn_bound : Hn ≤ RHS * Hn ^ (1 / r') := by
      have h1 : Hn ≤ ∫⁻ y, h y * hn n y ^ (r - 1) ∂ν := lintegral_mono fun y ↦ by
        have hy_le : hn n y ≤ h y := by by_cases hy : y ∈ spanningSets ν n <;> simp [hn, hy]
        conv_lhs => rw [show r = 1 + (r - 1) by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_pos.mpr hr1).le, ENNReal.rpow_one]
        exact mul_le_mul_left hy_le _
      have h2 : ∫⁻ y, h y * hn n y ^ (r - 1) ∂ν =
          ∫⁻ x, ∫⁻ y, F (x, y) * hn n y ^ (r - 1) ∂ν ∂μ := by
        have hswap_meas : Measurable (fun p : β × α ↦ F (p.2, p.1) * hn n p.1 ^ (r - 1)) :=
          (hF.comp measurable_swap).mul (((hn_meas n).pow_const (r - 1)).comp measurable_fst)
        rw [← lintegral_lintegral_swap (f := fun y x ↦ F (x, y) * hn n y ^ (r - 1))
          hswap_meas.aemeasurable]
        congr 1; ext y
        exact (lintegral_mul_const (hn n y ^ (r - 1))
          (hF.comp (measurable_id.prodMk measurable_const))).symm
      have h3 : ∀ x, ∫⁻ y, F (x, y) * hn n y ^ (r - 1) ∂ν ≤
          (∫⁻ y, F (x, y) ^ r ∂ν) ^ (1 / r) * Hn ^ (1 / r') := fun x ↦ by
        have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hrr'
          (f := fun y ↦ F (x, y)) (g := fun y ↦ hn n y ^ (r - 1))
          (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
          ((hn_meas n).pow_const (r - 1)).aemeasurable
        have hr_id : ∀ y, (hn n y ^ (r - 1)) ^ r' = hn n y ^ r := fun y ↦ by
          rw [← ENNReal.rpow_mul]; congr 1
          dsimp only [r']; field_simp [(sub_pos.mpr hr1).ne']
        simpa only [Pi.mul_apply, hr_id, one_div] using hhol
      calc Hn ≤ ∫⁻ x, ∫⁻ y, F (x, y) * hn n y ^ (r - 1) ∂ν ∂μ := h2 ▸ h1
        _ ≤ ∫⁻ x, (∫⁻ y, F (x, y) ^ r ∂ν) ^ (1 / r) * Hn ^ (1 / r') ∂μ := lintegral_mono h3
        _ = RHS * Hn ^ (1 / r') := lintegral_mul_const _
            (((hF.pow_const r).lintegral_prod_right').pow_const (1 / r))
    have hc_pos : 0 < 1 / r' := div_pos zero_lt_one hrr'.symm.pos
    have hHnc_pos : 0 < Hn ^ (1 / r') :=
      ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hHn0) hc_pos.le
    have hHnc_lt_top : Hn ^ (1 / r') < ⊤ := ENNReal.rpow_lt_top_of_nonneg hc_pos.le hHn_lt_top.ne
    have hdiv : Hn ^ (1 / r) ≤ RHS := by
      calc Hn ^ (1 / r) = (Hn ^ (1 / r) * Hn ^ (1 / r')) * (Hn ^ (1 / r'))⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hHnc_pos.ne' hHnc_lt_top.ne, mul_one]
        _ = Hn * (Hn ^ (1 / r'))⁻¹ := by
            rw [← ENNReal.rpow_add _ _ hHn0 hHn_lt_top.ne, hconj, ENNReal.rpow_one]
        _ ≤ (RHS * Hn ^ (1 / r')) * (Hn ^ (1 / r'))⁻¹ := mul_le_mul_left hHn_bound _
        _ = RHS := by rw [mul_assoc, ENNReal.mul_inv_cancel hHnc_pos.ne' hHnc_lt_top.ne, mul_one]
    calc Hn = (Hn ^ (1 / r)) ^ r := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
      _ ≤ RHS ^ r := ENNReal.rpow_le_rpow hdiv hr0.le
  have hsup_eq : ∫⁻ y, h y ^ r ∂ν = ⨆ n : ℕ, ∫⁻ y, hn n y ^ r ∂ν := by
    rw [← lintegral_iSup (fun n ↦ (hn_meas n).pow_const r)
      (fun m n hmn y ↦ ENNReal.rpow_le_rpow (hn_mono hmn y) hr0.le)]
    congr 1; ext y; rw [← hn_sup y, ENNReal.iSup_rpow_of_pos hr0]
  calc (∫⁻ y, h y ^ r ∂ν) ^ (1 / r) ≤ (RHS ^ r) ^ (1 / r) :=
        ENNReal.rpow_le_rpow (hsup_eq ▸ iSup_le h_le_RHS) (div_pos zero_lt_one hr0).le
    _ = RHS := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-! ### Section 2: Tensorization to `Fin d → ℝ` and Finite-Dimensional Normed Spaces -/

private lemma piFinSuccAbove_zero_symm_sub {d : ℕ} (p q : ℝ × (Fin d → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm (p.1 - q.1, p.2 - q.2) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm p -
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm q := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [MeasurableEquiv.piFinSuccAbove]

/-- **Multidimensional sharp Young convolution inequality on `Fin d → ℝ`**: for `1 < p, q, r` with
`1 / p + 1 / q = 1 + 1 / r` and Hölder conjugate `r'` of `r`, and measurable
`f, g : (Fin d → ℝ) → ℝ≥0∞`,
$$\Bigl(\int_{\mathbb{R}^d} \Bigl(\int_{\mathbb{R}^d} f(y)\,g(z - y)\,dy\Bigr)^r dz\Bigr)^{1/r}
  \le (C_p C_q C_{r'})^d \Bigl(\int_{\mathbb{R}^d} f^p\Bigr)^{1/p}
  \Bigl(\int_{\mathbb{R}^d} g^q\Bigr)^{1/q}.$$ -/
theorem lintegral_rpow_conv_pi_le_becknerYoungConst (d : ℕ)
    {p q r r' : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hrr' : r.HolderConjugate r') (hpqr : 1 / p + 1 / q = 1 + 1 / r)
    {f g : (Fin d → ℝ) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z, (∫⁻ y, f y * g (z - y)) ^ r) ^ (1 / r) ≤
      ENNReal.ofReal ((becknerYoungConst p * becknerYoungConst q * becknerYoungConst r') ^ d) *
        (∫⁻ x, f x ^ p) ^ (1 / p) * (∫⁻ y, g y ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hC_nn : 0 ≤ becknerYoungConst p * becknerYoungConst q * becknerYoungConst r' :=
    mul_nonneg (mul_nonneg (becknerYoungConst_pos hp).le (becknerYoungConst_pos hq).le)
      (becknerYoungConst_pos hrr'.symm.lt).le
  induction d with
  | zero =>
    have huniv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]
      exact Finset.prod_eq_one fun i _ ↦ Fin.elim0 i
    have hl : ∀ h : (Fin 0 → ℝ) → ℝ≥0∞, ∫⁻ x, h x = h 0 := fun h ↦ by
      rw [show h = fun _ ↦ h 0 from funext fun x ↦ congrArg h (Subsingleton.elim x 0),
        lintegral_const, huniv, mul_one]
    simp only [hl, sub_zero, pow_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.rpow_mul,
      mul_one_div_cancel hr0.ne', mul_one_div_cancel hp0.ne', mul_one_div_cancel hq0.ne',
      ENNReal.rpow_one, le_rfl]
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have he : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    let f' : ℝ × (Fin d → ℝ) → ℝ≥0∞ := fun x ↦ f (e.symm x)
    let g' : ℝ × (Fin d → ℝ) → ℝ≥0∞ := fun x ↦ g (e.symm x)
    have hf' : Measurable f' := hf.comp e.symm.measurable
    have hg' : Measurable g' := hg.comp e.symm.measurable
    have hconv_eq : ∀ (t : ℝ) (w : Fin d → ℝ),
        ∫⁻ y, f y * g (e.symm (t, w) - y) =
          ∫⁻ s : ℝ, ∫⁻ u : Fin d → ℝ, f' (s, u) * g' (t - s, w - u) := fun t w ↦ by
      have hm_in : Measurable (fun y : Fin (d + 1) → ℝ ↦ f y * g (e.symm (t, w) - y)) :=
        hf.mul (hg.comp (measurable_const.sub measurable_id))
      rw [← he.symm.lintegral_comp hm_in]
      have hmeas_fg : Measurable (fun x : ℝ × (Fin d → ℝ) ↦ f' x * g' (t - x.1, w - x.2)) :=
        hf'.mul (hg'.comp ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.sub measurable_snd)))
      rw [show (fun x : ℝ × (Fin d → ℝ) ↦ f (e.symm x) * g (e.symm (t, w) - e.symm x)) =
          (fun x : ℝ × (Fin d → ℝ) ↦ f' x * g' (t - x.1, w - x.2)) from funext fun x ↦ by
        dsimp only [e, f', g']; rw [← piFinSuccAbove_zero_symm_sub (t, w) x]]
      exact lintegral_prod _ hmeas_fg.aemeasurable
    set Kd := ENNReal.ofReal
      ((becknerYoungConst p * becknerYoungConst q * becknerYoungConst r') ^ d)
    set F₁ : ℝ → ℝ≥0∞ := fun s ↦ (∫⁻ u : Fin d → ℝ, f' (s, u) ^ p) ^ (1 / p)
    set G₁ : ℝ → ℝ≥0∞ := fun s ↦ (∫⁻ u : Fin d → ℝ, g' (s, u) ^ q) ^ (1 / q)
    have hF₁_meas : Measurable F₁ :=
      ((hf'.pow_const p).lintegral_prod_right').pow_const (1 / p)
    have hG₁_meas : Measurable G₁ :=
      ((hg'.pow_const q).lintegral_prod_right').pow_const (1 / q)
    have hslice : ∀ t : ℝ,
        ∫⁻ w : Fin d → ℝ, (∫⁻ y, f y * g (e.symm (t, w) - y)) ^ r ≤
          Kd ^ r * (∫⁻ s : ℝ, F₁ s * G₁ (t - s)) ^ r := fun t ↦ by
      simp_rw [hconv_eq t]
      let H : ℝ × (Fin d → ℝ) → ℝ≥0∞ :=
        fun sw ↦ ∫⁻ u : Fin d → ℝ, f' (sw.1, u) * g' (t - sw.1, sw.2 - u)
      have hH_meas : Measurable H := by
        have hm : Measurable (fun p : (ℝ × (Fin d → ℝ)) × (Fin d → ℝ) ↦
            f' (p.1.1, p.2) * g' (t - p.1.1, p.1.2 - p.2)) :=
          (hf'.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
            (hg'.comp ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
              ((measurable_snd.comp measurable_fst).sub measurable_snd)))
        exact hm.lintegral_prod_right'
      have hmink := lintegral_rpow_lintegral_le (μ := volume) (ν := volume) hr.le hH_meas
      have hstep : ∫⁻ s : ℝ, (∫⁻ w : Fin d → ℝ, H (s, w) ^ r) ^ (1 / r) ≤
          Kd * ∫⁻ s : ℝ, F₁ s * G₁ (t - s) := by
        have hFG_s : Measurable (fun s : ℝ ↦ F₁ s * G₁ (t - s)) :=
          hF₁_meas.mul (hG₁_meas.comp (measurable_const.sub measurable_id))
        rw [← lintegral_const_mul Kd hFG_s]
        refine lintegral_mono fun s ↦ ?_
        have hih := ih (f := fun u ↦ f' (s, u)) (g := fun u ↦ g' (t - s, u))
          (hf'.comp (measurable_const.prodMk measurable_id))
          (hg'.comp (measurable_const.prodMk measurable_id))
        simpa only [H, Kd, F₁, G₁, mul_assoc] using hih
      have hbound : (∫⁻ w : Fin d → ℝ, (∫⁻ s : ℝ, H (s, w)) ^ r) ^ (1 / r) ≤
          Kd * ∫⁻ s : ℝ, F₁ s * G₁ (t - s) := hmink.trans hstep
      change ∫⁻ w : Fin d → ℝ, (∫⁻ s : ℝ, H (s, w)) ^ r ≤ _
      calc ∫⁻ w : Fin d → ℝ, (∫⁻ s : ℝ, H (s, w)) ^ r
          = ((∫⁻ w : Fin d → ℝ, (∫⁻ s : ℝ, H (s, w)) ^ r) ^ (1 / r)) ^ r := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
        _ ≤ (Kd * ∫⁻ s : ℝ, F₁ s * G₁ (t - s)) ^ r := ENNReal.rpow_le_rpow hbound hr0.le
        _ = Kd ^ r * (∫⁻ s : ℝ, F₁ s * G₁ (t - s)) ^ r :=
            ENNReal.mul_rpow_of_nonneg _ _ hr0.le
    have hlhs_eq : ∫⁻ z, (∫⁻ y, f y * g (z - y)) ^ r =
        ∫⁻ t : ℝ, ∫⁻ w : Fin d → ℝ, (∫⁻ y, f y * g (e.symm (t, w) - y)) ^ r := by
      have houter_meas : Measurable (fun z : Fin (d + 1) → ℝ ↦ (∫⁻ y, f y * g (z - y)) ^ r) :=
        (((hf.comp measurable_snd).mul
          (hg.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right').pow_const r
      rw [← he.symm.lintegral_comp houter_meas]
      exact lintegral_prod _ (houter_meas.comp e.symm.measurable).aemeasurable
    have h1d := lintegral_rpow_conv_le_becknerYoungConst hp hq hr hrr' hpqr hF₁_meas hG₁_meas
    have hF₁_int : ∫⁻ s : ℝ, F₁ s ^ p = ∫⁻ x, f x ^ p := by
      simp_rw [F₁, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      rw [← lintegral_prod _ (hf'.pow_const p).aemeasurable]
      exact he.symm.lintegral_comp (hf.pow_const p)
    have hG₁_int : ∫⁻ s : ℝ, G₁ s ^ q = ∫⁻ y, g y ^ q := by
      simp_rw [G₁, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      rw [← lintegral_prod _ (hg'.pow_const q).aemeasurable]
      exact he.symm.lintegral_comp (hg.pow_const q)
    have hconst_eq : Kd *
        ENNReal.ofReal (becknerYoungConst p * becknerYoungConst q * becknerYoungConst r') =
        ENNReal.ofReal
          ((becknerYoungConst p * becknerYoungConst q * becknerYoungConst r') ^ (d + 1)) := by
      rw [← ENNReal.ofReal_mul (pow_nonneg hC_nn d), pow_succ]
    have hFG_meas : Measurable (fun t : ℝ ↦ (∫⁻ s : ℝ, F₁ s * G₁ (t - s)) ^ r) :=
      (((hF₁_meas.comp measurable_snd).mul
        (hG₁_meas.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right').pow_const r
    calc (∫⁻ z, (∫⁻ y, f y * g (z - y)) ^ r) ^ (1 / r)
        = (∫⁻ t : ℝ, ∫⁻ w : Fin d → ℝ, (∫⁻ y, f y * g (e.symm (t, w) - y)) ^ r) ^ (1 / r) := by
          rw [hlhs_eq]
      _ ≤ (∫⁻ t : ℝ, Kd ^ r * (∫⁻ s : ℝ, F₁ s * G₁ (t - s)) ^ r) ^ (1 / r) :=
          ENNReal.rpow_le_rpow (lintegral_mono hslice) (div_pos zero_lt_one hr0).le
      _ = Kd * (∫⁻ t : ℝ, (∫⁻ s : ℝ, F₁ s * G₁ (t - s)) ^ r) ^ (1 / r) := by
          rw [lintegral_const_mul _ hFG_meas,
            ENNReal.mul_rpow_of_nonneg _ _ (div_pos zero_lt_one hr0).le,
            ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
      _ ≤ Kd * (ENNReal.ofReal (becknerYoungConst p * becknerYoungConst q * becknerYoungConst r') *
            (∫⁻ s, F₁ s ^ p) ^ (1 / p) * (∫⁻ s, G₁ s ^ q) ^ (1 / q)) :=
          mul_le_mul_right h1d _
      _ = ENNReal.ofReal
            ((becknerYoungConst p * becknerYoungConst q * becknerYoungConst r') ^ (d + 1)) *
            (∫⁻ x, f x ^ p) ^ (1 / p) * (∫⁻ y, g y ^ q) ^ (1 / q) := by
          rw [hF₁_int, hG₁_int, ← mul_assoc, ← mul_assoc, hconst_eq]

/-- **Coordinate-free sharp Young convolution inequality on any finite-dimensional real normed
space**: for any additive Haar measure `μ` on a finite-dimensional real normed space `E`,
exponents `1 < p, q, r` with `1 / p + 1 / q = 1 + 1 / r` and Hölder conjugate `r'` of `r`, and
measurable `f, g : E → ℝ≥0∞`,
$$\Bigl(\int_E \Bigl(\int_E f(y)\,g(z - y)\,d\mu(y)\Bigr)^r d\mu(z)\Bigr)^{1/r}
  \le (C_p C_q C_{r'})^{\dim_{\mathbb{R}} E}
  \Bigl(\int_E f^p\,d\mu\Bigr)^{1/p} \Bigl(\int_E g^q\,d\mu\Bigr)^{1/q}.$$ -/
theorem lintegral_rpow_conv_le_becknerYoungConst_of_isAddHaarMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {p q r r' : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hrr' : r.HolderConjugate r') (hpqr : 1 / p + 1 / q = 1 + 1 / r)
    {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z, (∫⁻ y, f y * g (z - y) ∂μ) ^ r ∂μ) ^ (1 / r) ≤
      ENNReal.ofReal ((becknerYoungConst p * becknerYoungConst q * becknerYoungConst r') ^
        Module.finrank ℝ E) *
        (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) * (∫⁻ y, g y ^ q ∂μ) ^ (1 / q) := by
  set d := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  let e : E ≃L[ℝ] (Fin d → ℝ) := b.equivFunL
  let em : E ≃ᵐ (Fin d → ℝ) := e.toHomeomorph.toMeasurableEquiv
  have hmap_haar : Measure.map em b.addHaar = (volume : Measure (Fin d → ℝ)) := by
    change Measure.map e b.addHaar = volume
    rw [b.map_addHaar e]
    have hmap_b : b.map e.toLinearEquiv = Pi.basisFun ℝ (Fin d) := by
      ext i j
      simp only [Module.Basis.map_apply, e, Module.Basis.equivFunL, Module.Basis.equivFun_self]
      change (if i = j then (1 : ℝ) else 0) = (Pi.basisFun ℝ (Fin d)) i j
      rw [Pi.basisFun_apply, Pi.single_apply]
      split_ifs <;> simp_all [eq_comm]
    rw [hmap_b, Module.Basis.addHaar_eq_iff, Module.Basis.parallelepiped_basisFun]
    simp only [TopologicalSpace.PositiveCompacts.piIcc01,
      TopologicalSpace.PositiveCompacts.coe_mk, TopologicalSpace.Compacts.coe_mk]
    rw [volume_pi_pi]
    simp
  have hmp : MeasurePreserving em b.addHaar volume := ⟨em.measurable, hmap_haar⟩
  set c₀ : ℝ≥0 := Measure.addHaarScalarFactor μ b.addHaar
  set c : ℝ≥0∞ := (c₀ : ℝ≥0∞)
  have hμ_eq : μ = c • b.addHaar := by
    rw [Measure.isAddLeftInvariant_eq_smul μ b.addHaar]
    ext s _
    rw [FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, ENNReal.smul_def,
      smul_eq_mul]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr0 : 0 < r := zero_lt_one.trans hr
  let f' : (Fin d → ℝ) → ℝ≥0∞ := fun u ↦ f (em.symm u)
  let g' : (Fin d → ℝ) → ℝ≥0∞ := fun u ↦ g (em.symm u)
  have hf' : Measurable f' := hf.comp em.symm.measurable
  have hg' : Measurable g' := hg.comp em.symm.measurable
  have hlint : ∀ {h : E → ℝ≥0∞}, Measurable h → ∫⁻ x, h x ∂μ = c * ∫⁻ u, h (em.symm u) :=
    fun {h} hh ↦ by
      rw [hμ_eq, lintegral_smul_measure, smul_eq_mul, ← hmp.symm.lintegral_comp hh]
  have hconv_pt : ∀ w : Fin d → ℝ,
      ∫⁻ y, f y * g (em.symm w - y) ∂μ = c * ∫⁻ u, f' u * g' (w - u) := fun w ↦ by
    rw [hlint (h := fun y ↦ f y * g (em.symm w - y))
      (hf.mul (hg.comp (measurable_const.sub measurable_id)))]
    congr 1; refine lintegral_congr fun u ↦ ?_
    have hsub : em.symm w - em.symm u = em.symm (w - u) := (e.symm.map_sub w u).symm
    simp only [f', g', hsub]
  have houter_meas : Measurable (fun z : E ↦ (∫⁻ y, f y * g (z - y) ∂μ) ^ r) :=
    (((hf.comp measurable_snd).mul
      (hg.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right').pow_const r
  have hfg'_meas : Measurable (fun w : Fin d → ℝ ↦ (∫⁻ u, f' u * g' (w - u)) ^ r) :=
    (((hf'.comp measurable_snd).mul
      (hg'.comp (measurable_fst.sub measurable_snd))).lintegral_prod_right').pow_const r
  have hlhs : (∫⁻ z, (∫⁻ y, f y * g (z - y) ∂μ) ^ r ∂μ) ^ (1 / r) =
      c ^ (1 + 1 / r) * (∫⁻ w, (∫⁻ u, f' u * g' (w - u)) ^ r) ^ (1 / r) := by
    rw [hlint houter_meas]
    simp_rw [hconv_pt, ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
    rw [lintegral_const_mul _ hfg'_meas, ← mul_assoc,
      ENNReal.mul_rpow_of_nonneg _ _ (div_pos zero_lt_one hr0).le,
      ENNReal.mul_rpow_of_nonneg _ _ (div_pos zero_lt_one hr0).le,
      ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one, mul_comm (c ^ (1 / r)) c]
    congr 1
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (div_pos zero_lt_one hr0).le, ENNReal.rpow_one]
  have hf_norm : (∫⁻ x, f x ^ p ∂μ) ^ (1 / p) = c ^ (1 / p) * (∫⁻ u, f' u ^ p) ^ (1 / p) := by
    rw [hlint (hf.pow_const p), ENNReal.mul_rpow_of_nonneg _ _ (div_pos zero_lt_one hp0).le]
  have hg_norm : (∫⁻ y, g y ^ q ∂μ) ^ (1 / q) = c ^ (1 / q) * (∫⁻ u, g' u ^ q) ^ (1 / q) := by
    rw [hlint (hg.pow_const q), ENNReal.mul_rpow_of_nonneg _ _ (div_pos zero_lt_one hq0).le]
  have hpi := lintegral_rpow_conv_pi_le_becknerYoungConst d hp hq hr hrr' hpqr hf' hg'
  rw [hlhs, hf_norm, hg_norm]
  calc c ^ (1 + 1 / r) * (∫⁻ w, (∫⁻ u, f' u * g' (w - u)) ^ r) ^ (1 / r)
      ≤ c ^ (1 + 1 / r) * (ENNReal.ofReal
          ((becknerYoungConst p * becknerYoungConst q * becknerYoungConst r') ^ d) *
          (∫⁻ u, f' u ^ p) ^ (1 / p) * (∫⁻ u, g' u ^ q) ^ (1 / q)) := mul_le_mul_right hpi _
    _ = ENNReal.ofReal
          ((becknerYoungConst p * becknerYoungConst q * becknerYoungConst r') ^ d) *
          (c ^ (1 / p) * (∫⁻ u, f' u ^ p) ^ (1 / p)) *
          (c ^ (1 / q) * (∫⁻ u, g' u ^ q) ^ (1 / q)) := by
        rw [← hpqr, ENNReal.rpow_add_of_nonneg _ _ (div_pos zero_lt_one hp0).le
          (div_pos zero_lt_one hq0).le]
        ring

/-! ### Section 3: Iterated Convolution and Multifold Sharp Young Inequality -/

/-- The **$k$-fold convolution** $f_0 * f_1 * \dots * f_{k-1}$ of `ℝ≥0∞`-valued functions with
respect to a measure `μ` on an additive group `E`. Returns `0` for `k = 0`, `f 0` for `k = 1`,
and `(f_0 * ... * f_{k-2}) * f_{k-1}` recursively for `k ≥ 2`. -/
def iteratedConv {E : Type*} [AddGroup E] [MeasurableSpace E] (μ : Measure E) :
    ∀ {k : ℕ}, (Fin k → E → ℝ≥0∞) → E → ℝ≥0∞
  | 0, _, _ => 0
  | 1, f, z => f 0 z
  | k + 2, f, z => ∫⁻ y, iteratedConv μ (Fin.init f) y * f (Fin.last (k + 1)) (z - y) ∂μ

/-- `iteratedConv` of zero factors is `0`. -/
@[simp] theorem iteratedConv_zero {E : Type*} [AddGroup E] [MeasurableSpace E] (μ : Measure E)
    (f : Fin 0 → E → ℝ≥0∞) (z : E) : iteratedConv μ f z = 0 := by rfl

/-- `iteratedConv` of a single factor `f` is `f 0`. -/
@[simp] theorem iteratedConv_one {E : Type*} [AddGroup E] [MeasurableSpace E] (μ : Measure E)
    (f : Fin 1 → E → ℝ≥0∞) (z : E) : iteratedConv μ f z = f 0 z := by rfl

/-- Recursive defining equation for `iteratedConv` on `k + 2` factors. -/
theorem iteratedConv_succ_succ {E : Type*} [AddGroup E] [MeasurableSpace E] (μ : Measure E)
    {k : ℕ} (f : Fin (k + 2) → E → ℝ≥0∞) (z : E) :
    iteratedConv μ f z =
      ∫⁻ y, iteratedConv μ (Fin.init f) y * f (Fin.last (k + 1)) (z - y) ∂μ := by rfl

/-- Binary convolution formula `iteratedConv` for `k = 2`. -/
theorem iteratedConv_two {E : Type*} [AddGroup E] [MeasurableSpace E] (μ : Measure E)
    (f : Fin 2 → E → ℝ≥0∞) (z : E) :
    iteratedConv μ f z = ∫⁻ y, f 0 y * f 1 (z - y) ∂μ := by rfl

/-- Appending a factor `g` via `Fin.snoc` convolves `iteratedConv μ f` with `g`. -/
@[simp] theorem iteratedConv_snoc {E : Type*} [AddGroup E] [MeasurableSpace E] (μ : Measure E)
    {k : ℕ} (f : Fin (k + 1) → E → ℝ≥0∞) (g : E → ℝ≥0∞) (z : E) :
    iteratedConv μ (Fin.snoc f g) z = ∫⁻ y, iteratedConv μ f y * g (z - y) ∂μ := by
  simp only [iteratedConv_succ_succ, Fin.init_snoc, Fin.snoc_last]

/-- Measurability of `iteratedConv μ f` when each factor `f i` is measurable. -/
theorem Measurable.iteratedConv {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableSub₂ E]
    {μ : Measure E} [SFinite μ] {k : ℕ} {f : Fin k → E → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    Measurable (MeasureTheory.iteratedConv μ f) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    cases k with
    | zero => exact hf 0
    | succ m =>
      have hinit : Measurable (MeasureTheory.iteratedConv μ (Fin.init f)) :=
        ih fun i ↦ hf i.castSucc
      exact ((hinit.comp measurable_snd).mul
        ((hf (Fin.last (m + 1))).comp (measurable_fst.sub measurable_snd))).lintegral_prod_right'

/-- **Product-space sum law for `iteratedConv`**: for `k ≥ 1`, measurable factors
`f_0, ..., f_{k-1}`, and any measurable test function `φ : E → ℝ≥0∞`,
$$\int_{E^k} \Bigl(\prod_{i} f_i(y_i)\Bigr) \varphi\Bigl(\sum_{i} y_i\Bigr)\,d\mu^{\otimes k}(y)
  = \int_E (f_0 * \dots * f_{k-1})(z)\,\varphi(z)\,d\mu(z).$$ -/
theorem lintegral_pi_prod_mul_comp_sum {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E] {μ : Measure E} [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {k : ℕ} (hk : 1 ≤ k) {f : Fin k → E → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    {φ : E → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y : Fin k → E, (∏ i, f i (y i)) * φ (∑ i, y i) ∂(Measure.pi fun _ ↦ μ) =
      ∫⁻ z, iteratedConv μ f z * φ z ∂μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m generalizing φ with
  | zero =>
    let e := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ E)
    have he : MeasurePreserving e (Measure.pi fun _ : Fin 1 ↦ μ) μ :=
      measurePreserving_piUnique (fun _ ↦ μ)
    have hmeas : Measurable (fun y : Fin 1 → E ↦ (∏ i, f i (y i)) * φ (∑ i, y i)) :=
      ((Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)).mul
        (hφ.comp (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)))
    rw [← he.symm.lintegral_comp hmeas]
    congr 1; ext x
    simp [e, MeasurableEquiv.piUnique, iteratedConv_one]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ E) (Fin.last (m + 1))
    have he : MeasurePreserving e (Measure.pi fun _ : Fin (m + 2) ↦ μ)
        (μ.prod (Measure.pi fun _ : Fin (m + 1) ↦ μ)) :=
      measurePreserving_piFinSuccAbove (fun _ ↦ μ) (Fin.last (m + 1))
    have hmeas : Measurable (fun y : Fin (m + 2) → E ↦ (∏ i, f i (y i)) * φ (∑ i, y i)) :=
      ((Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)).mul
        (hφ.comp (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)))
    have he_val : ∀ (x : E) (y' : Fin (m + 1) → E),
        (∏ i : Fin (m + 2), f i (e.symm (x, y') i)) * φ (∑ i : Fin (m + 2), e.symm (x, y') i) =
          (∏ j : Fin (m + 1), Fin.init f j (y' j)) *
            (f (Fin.last (m + 1)) x * φ ((∑ j : Fin (m + 1), y' j) + x)) := fun x y' ↦ by
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      have hcast : ∀ j : Fin (m + 1), e.symm (x, y') j.castSucc = y' j := fun j ↦ by
        simp [e, MeasurableEquiv.piFinSuccAbove]
      have hlast : e.symm (x, y') (Fin.last (m + 1)) = x := by
        simp [e, MeasurableEquiv.piFinSuccAbove]
      simp only [hcast, hlast, Fin.init_def, mul_assoc]
    have hstep1 : ∫⁻ y : Fin (m + 2) → E, (∏ i, f i (y i)) * φ (∑ i, y i)
          ∂(Measure.pi fun _ ↦ μ) =
        ∫⁻ x : E, ∫⁻ s : E,
          iteratedConv μ (Fin.init f) s * (f (Fin.last (m + 1)) x * φ (s + x)) ∂μ ∂μ := by
      rw [← he.symm.lintegral_comp hmeas]
      rw [lintegral_prod (fun p : E × (Fin (m + 1) → E) ↦
        (∏ i, f i (e.symm p i)) * φ (∑ i, e.symm p i)) (hmeas.comp e.symm.measurable).aemeasurable]
      congr 1; ext x
      simp_rw [he_val x]
      exact ih (measurable_const.mul (hφ.comp (measurable_id.add measurable_const)))
        (by omega) (fun j ↦ hf j.castSucc)
    have hinit_meas : Measurable (iteratedConv μ (Fin.init f)) :=
      Measurable.iteratedConv fun j ↦ hf j.castSucc
    have hflast : Measurable (f (Fin.last (m + 1))) := hf (Fin.last (m + 1))
    rw [hstep1]
    have hswap1 : Measurable (fun p : E × E ↦
        iteratedConv μ (Fin.init f) p.2 * (f (Fin.last (m + 1)) p.1 * φ (p.2 + p.1))) :=
      (hinit_meas.comp measurable_snd).mul
        ((hflast.comp measurable_fst).mul (hφ.comp (measurable_snd.add measurable_fst)))
    rw [lintegral_lintegral_swap hswap1.aemeasurable]
    have htrans : ∀ s : E,
        ∫⁻ x : E, iteratedConv μ (Fin.init f) s * (f (Fin.last (m + 1)) x * φ (s + x)) ∂μ =
          ∫⁻ z : E, iteratedConv μ (Fin.init f) s * f (Fin.last (m + 1)) (z - s) * φ z ∂μ :=
      fun s ↦ by
        rw [← lintegral_add_left_eq_self
          (fun z ↦ iteratedConv μ (Fin.init f) s * f (Fin.last (m + 1)) (z - s) * φ z) s]
        congr 1; ext x; simp [add_sub_cancel_left, mul_assoc]
    simp_rw [htrans]
    have hswap2 : Measurable (fun p : E × E ↦
        iteratedConv μ (Fin.init f) p.1 * f (Fin.last (m + 1)) (p.2 - p.1) * φ p.2) :=
      ((hinit_meas.comp measurable_fst).mul
        (hflast.comp (measurable_snd.sub measurable_fst))).mul (hφ.comp measurable_snd)
    rw [lintegral_lintegral_swap hswap2.aemeasurable]
    congr 1; ext z
    have hprod_meas : Measurable (fun s : E ↦
        iteratedConv μ (Fin.init f) s * f (Fin.last (m + 1)) (z - s)) :=
      hinit_meas.mul (hflast.comp (measurable_const.sub measurable_id))
    rw [lintegral_mul_const (φ z) hprod_meas, iteratedConv_succ_succ]

/-- Product-space sum law specialized to an indicator of a measurable set `A`. -/
theorem lintegral_pi_prod_mul_indicator_sum {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E] {μ : Measure E} [SigmaFinite μ] [μ.IsAddLeftInvariant]
    {k : ℕ} (hk : 1 ≤ k) {f : Fin k → E → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    {A : Set E} (hA : MeasurableSet A) :
    ∫⁻ y : Fin k → E, (∏ i, f i (y i)) * A.indicator 1 (∑ i, y i) ∂(Measure.pi fun _ ↦ μ) =
      ∫⁻ z in A, iteratedConv μ f z ∂μ := by
  have hind : Measurable (A.indicator (1 : E → ℝ≥0∞)) :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator hA
  rw [lintegral_pi_prod_mul_comp_sum hk hf hind, ← lintegral_indicator hA]
  congr 1; ext z; by_cases hz : z ∈ A <;> simp [hz]

/-- The integral of a $k$-fold convolution over a set `A` equals the $(k + 1)$-fold convolution
with `(-A).indicator 1` evaluated at `0`. -/
theorem setLIntegral_iteratedConv_eq_snoc_zero {E : Type*} [AddGroup E] [MeasurableSpace E]
    (μ : Measure E) {k : ℕ} (f : Fin (k + 1) → E → ℝ≥0∞) {A : Set E} (hA : MeasurableSet A) :
    ∫⁻ z in A, iteratedConv μ f z ∂μ =
      iteratedConv μ (Fin.snoc f ((-A).indicator 1)) 0 := by
  rw [iteratedConv_snoc, ← lintegral_indicator hA]
  congr 1; ext y
  by_cases hy : y ∈ A <;> simp [hy]

/-- **Multifold sharp Young convolution inequality ($L^r$ form)**: for `k ≥ 2`, exponents
`p_i > 1` and `r > 1` with Hölder conjugate `r'` satisfying `∑ i, 1 / p i = k - 1 + 1 / r`, and
measurable `f_i : E → ℝ≥0∞`,
$$\Bigl(\int_E (f_0 * \dots * f_{k-1})(z)^r\,d\mu(z)\Bigr)^{1/r}
  \le \Bigl(C_{r'} \prod_{i} C_{p_i}\Bigr)^{\dim_{\mathbb{R}} E}
  \prod_{i} \Bigl(\int_E f_i^{p_i}\,d\mu\Bigr)^{1/p_i}.$$ -/
theorem lintegral_rpow_iteratedConv_le_becknerYoungConst
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℝ} (hp : ∀ i, 1 < p i)
    {r r' : ℝ} (hr : 1 < r) (hrr' : r.HolderConjugate r')
    (hsum : ∑ i, (1 / p i) = (k : ℝ) - 1 + 1 / r)
    {f : Fin k → E → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    (∫⁻ z, iteratedConv μ f z ^ r ∂μ) ^ (1 / r) ≤
      ENNReal.ofReal ((becknerYoungConst r' * ∏ i, becknerYoungConst (p i)) ^
        Module.finrank ℝ E) *
        ∏ i, (∫⁻ x, f i x ^ p i ∂μ) ^ (1 / p i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m generalizing r r' with
  | zero =>
    rw [Fin.sum_univ_two] at hsum
    have h2 := lintegral_rpow_conv_le_becknerYoungConst_of_isAddHaarMeasure (μ := μ)
      (hp 0) (hp 1) hr hrr' (by push_cast at hsum; linarith) (hf 0) (hf 1)
    simp_rw [iteratedConv_two]
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    have hcomm : becknerYoungConst r' * (becknerYoungConst (p 0) * becknerYoungConst (p 1)) =
        becknerYoungConst (p 0) * becknerYoungConst (p 1) * becknerYoungConst r' := by ring
    rw [hcomm, ← mul_assoc]
    exact h2
  | succ m ih =>
    set k' := m + 2
    have hsum' : (∑ i : Fin k', 1 / p i.castSucc) + 1 / p (Fin.last k') =
        (k' : ℝ) + 1 / r := by
      have h := Fin.sum_univ_castSucc (fun i : Fin (k' + 1) ↦ 1 / p i)
      rw [hsum] at h
      push_cast [k'] at h ⊢
      linarith
    set inv_s := 1 + 1 / r - 1 / p (Fin.last k')
    have hinv_s_pos : 0 < inv_s := by
      have hp_last : 1 / p (Fin.last k') < 1 :=
        (div_lt_one (zero_lt_one.trans (hp (Fin.last k')))).mpr (hp (Fin.last k'))
      have hr_pos : 0 < 1 / r := div_pos zero_lt_one (zero_lt_one.trans hr)
      linarith
    have hinv_s_lt_one : inv_s < 1 := by
      have hdiff : 1 - inv_s = ∑ i : Fin k', (1 - 1 / p i.castSucc) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        linarith [hsum']
      have hpos : 0 < ∑ i : Fin k', (1 - 1 / p i.castSucc) :=
        Finset.sum_pos (fun i _ ↦ sub_pos.mpr
          ((div_lt_one (zero_lt_one.trans (hp i.castSucc))).mpr (hp i.castSucc)))
          ⟨0, Finset.mem_univ _⟩
      linarith
    set s := inv_s⁻¹
    have hs : 1 < s := one_lt_inv_iff₀.mpr ⟨hinv_s_pos, hinv_s_lt_one⟩
    have hinv_s_eq : 1 / s = inv_s := by simp [s]
    set s' := s / (s - 1)
    have hss' : s.HolderConjugate s' := Real.holderConjugate_iff.mpr ⟨hs, by
      dsimp only [s']; field_simp [(sub_pos.mpr hs).ne', (zero_lt_one.trans hs).ne']; ring⟩
    have hbin := lintegral_rpow_conv_le_becknerYoungConst_of_isAddHaarMeasure (μ := μ)
      hs (hp (Fin.last k')) hr hrr' (by linarith [hinv_s_eq])
      (Measurable.iteratedConv (μ := μ) fun i ↦ hf i.castSucc) (hf (Fin.last k'))
    have hih := ih hs hss' (by omega) (p := fun i ↦ p i.castSucc) (fun i ↦ hp i.castSucc)
      (by linarith [hsum', hinv_s_eq]) (fun i ↦ hf i.castSucc)
    have hC_nn1 : 0 ≤ becknerYoungConst s * becknerYoungConst (p (Fin.last k')) *
        becknerYoungConst r' :=
      mul_nonneg (mul_nonneg (becknerYoungConst_pos hs).le
        (becknerYoungConst_pos (hp (Fin.last k'))).le) (becknerYoungConst_pos hrr'.symm.lt).le
    have hconst : ENNReal.ofReal ((becknerYoungConst s * becknerYoungConst (p (Fin.last k')) *
          becknerYoungConst r') ^ Module.finrank ℝ E) *
        ENNReal.ofReal ((becknerYoungConst s' *
          ∏ i : Fin k', becknerYoungConst (p i.castSucc)) ^ Module.finrank ℝ E) =
        ENNReal.ofReal ((becknerYoungConst r' *
          ∏ i : Fin (k' + 1), becknerYoungConst (p i)) ^ Module.finrank ℝ E) := by
      rw [← ENNReal.ofReal_mul (pow_nonneg hC_nn1 _), ← mul_pow,
        Fin.prod_univ_castSucc (f := fun i : Fin (k' + 1) ↦ becknerYoungConst (p i))]
      congr 2
      calc (becknerYoungConst s * becknerYoungConst (p (Fin.last k')) * becknerYoungConst r') *
            (becknerYoungConst s' * ∏ i : Fin k', becknerYoungConst (p i.castSucc))
          = (becknerYoungConst s * becknerYoungConst s') * becknerYoungConst r' *
              ((∏ i : Fin k', becknerYoungConst (p i.castSucc)) *
                becknerYoungConst (p (Fin.last k'))) := by ring
        _ = becknerYoungConst r' *
              ((∏ i : Fin k', becknerYoungConst (p i.castSucc)) *
                becknerYoungConst (p (Fin.last k'))) := by
            rw [becknerYoungConst_mul_conj hss', one_mul]
    simp_rw [iteratedConv_succ_succ]
    calc (∫⁻ z, (∫⁻ y, iteratedConv μ (Fin.init f) y * f (Fin.last k') (z - y) ∂μ) ^ r ∂μ) ^
            (1 / r)
        ≤ ENNReal.ofReal ((becknerYoungConst s * becknerYoungConst (p (Fin.last k')) *
            becknerYoungConst r') ^ Module.finrank ℝ E) *
            (∫⁻ x, iteratedConv μ (Fin.init f) x ^ s ∂μ) ^ (1 / s) *
            (∫⁻ y, f (Fin.last k') y ^ p (Fin.last k') ∂μ) ^ (1 / p (Fin.last k')) := hbin
      _ ≤ ENNReal.ofReal ((becknerYoungConst s * becknerYoungConst (p (Fin.last k')) *
            becknerYoungConst r') ^ Module.finrank ℝ E) *
            (ENNReal.ofReal ((becknerYoungConst s' *
              ∏ i : Fin k', becknerYoungConst (p i.castSucc)) ^ Module.finrank ℝ E) *
              ∏ i : Fin k', (∫⁻ x, f i.castSucc x ^ p i.castSucc ∂μ) ^ (1 / p i.castSucc)) *
            (∫⁻ y, f (Fin.last k') y ^ p (Fin.last k') ∂μ) ^ (1 / p (Fin.last k')) :=
          mul_le_mul_left (mul_le_mul_right hih _) _
      _ = ENNReal.ofReal ((becknerYoungConst r' *
            ∏ i : Fin (k' + 1), becknerYoungConst (p i)) ^ Module.finrank ℝ E) *
            ∏ i : Fin (k' + 1), (∫⁻ x, f i x ^ p i ∂μ) ^ (1 / p i) := by
          rw [Fin.prod_univ_castSucc (f := fun i : Fin (k' + 1) ↦
            (∫⁻ x, f i x ^ p i ∂μ) ^ (1 / p i)), ← hconst]; ring

/-- **Multifold sharp Young convolution inequality (dual endpoint $L^\infty$ form)**: for `k ≥ 2`,
exponents `p_i > 1` satisfying `∑ i, 1 / p i = k - 1`, measurable `f_i : E → ℝ≥0∞`, and every
`z : E`,
$$(f_0 * \dots * f_{k-1})(z)
  \le \Bigl(\prod_{i} C_{p_i}\Bigr)^{\dim_{\mathbb{R}} E}
  \prod_{i} \Bigl(\int_E f_i^{p_i}\,d\mu\Bigr)^{1/p_i}.$$ -/
theorem iteratedConv_le_becknerYoungConst
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℝ} (hp : ∀ i, 1 < p i)
    (hsum : ∑ i, (1 / p i) = (k : ℝ) - 1)
    {f : Fin k → E → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (z : E) :
    iteratedConv μ f z ≤
      ENNReal.ofReal ((∏ i, becknerYoungConst (p i)) ^ Module.finrank ℝ E) *
        ∏ i, (∫⁻ x, f i x ^ p i ∂μ) ^ (1 / p i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero =>
    rw [Fin.sum_univ_two] at hsum
    have h01 : (p 0).HolderConjugate (p 1) :=
      Real.holderConjugate_iff.mpr ⟨hp 0, by
        push_cast at hsum; rw [← one_div, ← one_div]; linarith⟩
    rw [iteratedConv_two, Fin.prod_univ_two, Fin.prod_univ_two, becknerYoungConst_mul_conj h01,
      one_pow, ENNReal.ofReal_one, one_mul]
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h01 (g := fun y ↦ f 1 (z - y))
      (hf 0).aemeasurable ((hf 1).comp (measurable_const.sub measurable_id)).aemeasurable
    simpa only [Pi.mul_apply, lintegral_sub_left_eq_self (fun x ↦ f 1 x ^ p 1) (μ := μ) z,
      one_div] using hhol
  | succ m =>
    set k' := m + 2
    set pL := p (Fin.last k')
    have hpL : 1 < pL := hp (Fin.last k')
    set s := pL / (pL - 1)
    have hspL : s.HolderConjugate pL := (Real.holderConjugate_iff.mpr ⟨hpL, by
      dsimp only [s]; field_simp [(sub_pos.mpr hpL).ne', (zero_lt_one.trans hpL).ne']; ring⟩).symm
    have hinv_s : 1 / s + 1 / pL = 1 := by simpa only [one_div] using hspL.inv_add_inv_eq_one
    have hsum_init : ∑ i : Fin k', 1 / p i.castSucc = (k' : ℝ) - 1 + 1 / s := by
      have h := Fin.sum_univ_castSucc (fun i : Fin (k' + 1) ↦ 1 / p i)
      rw [hsum] at h
      push_cast [k'] at h ⊢
      linarith
    have hinit_meas : Measurable (iteratedConv μ (Fin.init f)) :=
      Measurable.iteratedConv fun i ↦ hf i.castSucc
    have hhol : ∫⁻ y, iteratedConv μ (Fin.init f) y * f (Fin.last k') (z - y) ∂μ ≤
        (∫⁻ y, iteratedConv μ (Fin.init f) y ^ s ∂μ) ^ (1 / s) *
          (∫⁻ x, f (Fin.last k') x ^ pL ∂μ) ^ (1 / pL) := by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hspL (g := fun y ↦ f (Fin.last k') (z - y))
        hinit_meas.aemeasurable
        ((hf (Fin.last k')).comp (measurable_const.sub measurable_id)).aemeasurable
      simpa only [Pi.mul_apply,
        lintegral_sub_left_eq_self (fun x ↦ f (Fin.last k') x ^ pL) (μ := μ) z, one_div] using h
    have hlr := lintegral_rpow_iteratedConv_le_becknerYoungConst (μ := μ) (k := k')
      (by omega) (fun i ↦ hp i.castSucc) hspL.lt hspL hsum_init (fun i ↦ hf i.castSucc)
    rw [iteratedConv_succ_succ]
    calc ∫⁻ y, iteratedConv μ (Fin.init f) y * f (Fin.last k') (z - y) ∂μ
        ≤ (∫⁻ y, iteratedConv μ (Fin.init f) y ^ s ∂μ) ^ (1 / s) *
            (∫⁻ x, f (Fin.last k') x ^ pL ∂μ) ^ (1 / pL) := hhol
      _ ≤ (ENNReal.ofReal ((becknerYoungConst pL *
            ∏ i : Fin k', becknerYoungConst (p i.castSucc)) ^ Module.finrank ℝ E) *
            ∏ i : Fin k', (∫⁻ x, f i.castSucc x ^ p i.castSucc ∂μ) ^ (1 / p i.castSucc)) *
            (∫⁻ x, f (Fin.last k') x ^ pL ∂μ) ^ (1 / pL) := mul_le_mul_left hlr _
      _ = ENNReal.ofReal ((∏ i : Fin (k' + 1), becknerYoungConst (p i)) ^ Module.finrank ℝ E) *
            ∏ i : Fin (k' + 1), (∫⁻ x, f i x ^ p i ∂μ) ^ (1 / p i) := by
          rw [Fin.prod_univ_castSucc (f := fun i : Fin (k' + 1) ↦ becknerYoungConst (p i)),
            Fin.prod_univ_castSucc (f := fun i : Fin (k' + 1) ↦
              (∫⁻ x, f i x ^ p i ∂μ) ^ (1 / p i)),
            mul_comm (becknerYoungConst pL), mul_assoc]

/-! ### Section 4: Exact Algebraic Identities for `becknerYoungConst` -/

/-- Exact value of `becknerYoungConst ((k + 1) / k) ^ (k + 1)` for `1 ≤ k`:
$$C_{(k + 1)/k}^{k + 1} = \frac{(1 + 1/k)^{k / 2}}{\sqrt{k + 1}}.$$ -/
theorem becknerYoungConst_succ_div_pow_succ {k : ℕ} (hk : 1 ≤ k) :
    becknerYoungConst (((k : ℝ) + 1) / k) ^ (k + 1) =
      (1 + 1 / (k : ℝ)) ^ ((k : ℝ) / 2) / Real.sqrt (k + 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set c : ℝ := (k : ℝ) / ((k : ℝ) + 1)
  have hc0 : 0 < c := div_pos hk_pos hk1_pos
  have hc1 : c < 1 := (div_lt_one hk1_pos).mpr (by linarith)
  have h1c : 1 - c = 1 / ((k : ℝ) + 1) := by dsimp only [c]; field_simp [hk1_pos.ne']; ring
  have hinv_c : ((k : ℝ) + 1) / k = 1 / c := by dsimp only [c]; field_simp [hk_pos.ne', hk1_pos.ne']
  rw [hinv_c, becknerYoungConst_one_div hc0 hc1, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  have hbase : (1 - c) ^ (1 - c) / c ^ c =
      (((k : ℝ) + 1) / k) ^ ((k : ℝ) / ((k : ℝ) + 1)) /
        ((k : ℝ) + 1) ^ (1 / ((k : ℝ) + 1)) := by
    rw [h1c, one_div ((k : ℝ) + 1), Real.inv_rpow hk1_pos.le,
      Real.div_rpow hk_pos.le hk1_pos.le, Real.div_rpow hk1_pos.le hk_pos.le]
    have h1 : (((k : ℝ) + 1) ^ (((k : ℝ) + 1)⁻¹))⁻¹ / ((k : ℝ) ^ c / ((k : ℝ) + 1) ^ c) =
        ((k : ℝ) + 1) ^ c / (k : ℝ) ^ c / ((k : ℝ) + 1) ^ (((k : ℝ) + 1)⁻¹) := by
      field_simp [Real.rpow_pos_of_pos hk_pos, Real.rpow_pos_of_pos hk1_pos]
    simpa only [c, one_div] using h1
  rw [hbase, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul hk1_pos.le, Real.sqrt_eq_rpow]
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  rw [hcast]
  have he1 : (k : ℝ) / ((k : ℝ) + 1) * (1 / 2 * ((k : ℝ) + 1)) = (k : ℝ) / 2 := by
    field_simp [hk1_pos.ne']
  have he2 : 1 / ((k : ℝ) + 1) * (1 / 2 * ((k : ℝ) + 1)) = 1 / 2 := by
    field_simp [hk1_pos.ne']
  have hfrac : ((k : ℝ) + 1) / k = 1 + 1 / (k : ℝ) := by field_simp [hk_pos.ne']
  rw [he1, he2, hfrac]

/-- Exact value of `becknerYoungConst (k / (k - 1)) ^ k` for `2 ≤ k`:
$$C_{k / (k - 1)}^k = \frac{k^{(k - 2) / 2}}{(k - 1)^{(k - 1) / 2}}.$$ -/
theorem becknerYoungConst_div_pred_pow {k : ℕ} (hk : 2 ≤ k) :
    becknerYoungConst ((k : ℝ) / (k - 1)) ^ k =
      (k : ℝ) ^ (((k : ℝ) - 2) / 2) / ((k : ℝ) - 1) ^ (((k : ℝ) - 1) / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (m + 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsucc := becknerYoungConst_succ_div_pow_succ (k := m + 1) (by omega)
  have harg : ((m + 2 : ℕ) : ℝ) / (((m + 2 : ℕ) : ℝ) - 1) =
      (((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [harg, hsucc]
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := hm_pos
  have hm2_eq : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
  have hm1_eq : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hm1_eq, show 1 + 1 / ((m + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) by
      rw [← hm2_eq]; field_simp [hm1_pos.ne'],
    Real.div_rpow hk_pos.le hm1_pos.le, hm2_eq, Real.sqrt_eq_rpow, div_div,
    mul_comm (((m + 1 : ℕ) : ℝ) ^ _) _, ← div_div, ← Real.rpow_sub hk_pos]
  congr 2; push_cast; ring

/-! ### Section 5: Uniform-Sum Density and Small-Ball Probability Bounds -/

private lemma measure_pi_const_smul {ι E : Type*} [Fintype ι] [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    Measure.pi (fun _ : ι ↦ c • ν) = c ^ Fintype.card ι • Measure.pi (fun _ : ι ↦ ν) := by
  have : SigmaFinite (c • ν) :=
    ⟨⟨⟨spanningSets ν, fun _ ↦ Set.mem_univ _, fun n ↦ by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hc.lt_top (measure_spanningSets_lt_top ν n),
      iUnion_spanningSets ν⟩⟩⟩
  refine (Measure.pi_eq (μ := fun _ : ι ↦ c • ν) fun s _ ↦ ?_)
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

private lemma measure_sum_mem_eq_of_uniform
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (hk : 1 ≤ k) {K A : Set E} (hK : MeasurableSet K) (hA : MeasurableSet A)
    (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤)
    {X : Fin k → Ω → E} (hIndep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.cond μ K) P) :
    P {ω | ∑ i, X i ω ∈ A} =
      (μ K)⁻¹ ^ k * ∫⁻ z in A, iteratedConv μ (fun _ : Fin k ↦ K.indicator 1) z ∂μ := by
  have hcond_prob : IsProbabilityMeasure (ProbabilityTheory.cond μ K) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hK0 hKtop
  have hP_prob : IsProbabilityMeasure P := (hX ⟨0, by omega⟩).isProbabilityMeasure
  let S : Set (Fin k → E) := {y | ∑ i, y i ∈ A}
  have hS : MeasurableSet S := hA.preimage (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  have hmap : P.map (fun ω i ↦ X i ω) =
      Measure.pi (fun _ : Fin k ↦ ProbabilityTheory.cond μ K) := by
    rw [hIndep.map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)]
    congr 1; funext i; exact (hX i).map_eq
  have hP_eq : P {ω | ∑ i, X i ω ∈ A} =
      (Measure.pi fun _ : Fin k ↦ ProbabilityTheory.cond μ K) S := by
    rw [← hmap, Measure.map_apply_of_aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable) hS]; rfl
  have hpi_cond : Measure.pi (fun _ : Fin k ↦ ProbabilityTheory.cond μ K) =
      (μ K)⁻¹ ^ k • (Measure.pi fun _ : Fin k ↦ μ).restrict (Set.univ.pi fun _ ↦ K) := by
    simp only [ProbabilityTheory.cond]
    rw [measure_pi_const_smul (μ.restrict K) (μ K)⁻¹ (ENNReal.inv_ne_top.mpr hK0),
      Fintype.card_fin, Measure.restrict_pi_pi]
  rw [hP_eq, hpi_cond, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' (MeasurableSet.univ_pi fun _ ↦ hK)]
  congr 1
  have hK_meas : Measurable (K.indicator (1 : E → ℝ≥0∞)) :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator hK
  rw [← lintegral_indicator_one (hS.inter (MeasurableSet.univ_pi fun _ ↦ hK)),
    ← lintegral_pi_prod_mul_indicator_sum hk (f := fun _ : Fin k ↦ K.indicator 1)
      (fun _ ↦ hK_meas) hA]
  congr 1; ext y
  by_cases hy : y ∈ S ∩ Set.univ.pi fun _ ↦ K
  · rcases hy with ⟨hyS, hyK⟩
    have hyA : ∑ i, y i ∈ A := hyS
    have hK_all : ∀ i, y i ∈ K := fun i ↦ hyK i (Set.mem_univ i)
    rw [Set.indicator_of_mem (Set.mem_inter hyS hyK), Set.indicator_of_mem hyA,
      Pi.one_apply, Pi.one_apply, mul_one]
    exact (Finset.prod_eq_one fun i _ ↦ by rw [Set.indicator_of_mem (hK_all i), Pi.one_apply]).symm
  · rw [Set.indicator_of_notMem hy]
    by_cases hyA : ∑ i, y i ∈ A
    · have hnotK : ¬ ∀ i, y i ∈ K := fun hall ↦ hy ⟨hyA, fun i _ ↦ hall i⟩
      push Not at hnotK
      obtain ⟨i₀, hi₀⟩ := hnotK
      have hprod0 : ∏ i : Fin k, K.indicator (1 : E → ℝ≥0∞) (y i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
      rw [hprod0, zero_mul]
    · rw [Set.indicator_of_notMem hyA, mul_zero]

/-- **Linear $k$-fold sup-norm probability bound for sums of i.i.d. uniform vectors**: if
$X_0, \dots, X_{k-1}$ ($k \ge 2$) are independent and uniformly distributed on a measurable set $K$
with $0 < \mu(K) < \infty$, then for every measurable set $A$ with $\mu(A) < \infty$,
$$\mathbb{P}\Bigl(\sum_{i} X_i \in A\Bigr)
  \le \frac{\mu(A)}{\mu(K)} \bigl(C_{k/(k-1)}^k\bigr)^{\dim_{\mathbb{R}} E}.$$ -/
theorem measureReal_sum_uniform_mem_le_linear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (hk : 2 ≤ k) {K A : Set E} (hK : MeasurableSet K) (hA : MeasurableSet A)
    (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤) (hAtop : μ A ≠ ⊤)
    {X : Fin k → Ω → E} (hIndep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.cond μ K) P) :
    P.real {ω | ∑ i, X i ω ∈ A} ≤
      (μ.real A / μ.real K) *
        (becknerYoungConst ((k : ℝ) / (k - 1)) ^ k) ^ Module.finrank ℝ E := by
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp1 : 1 < (k : ℝ) / ((k : ℝ) - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have hp0 : 0 < (k : ℝ) / ((k : ℝ) - 1) := zero_lt_one.trans hp1
  have hsum : ∑ _i : Fin k, 1 / ((k : ℝ) / ((k : ℝ) - 1)) = (k : ℝ) - 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(by linarith : (k : ℝ) ≠ 0), (by linarith : (k : ℝ) - 1 ≠ 0)]
  have hind_rpow : ∫⁻ x, (K.indicator (1 : E → ℝ≥0∞) x) ^ ((k : ℝ) / ((k : ℝ) - 1)) ∂μ = μ K := by
    rw [← lintegral_indicator_one hK]
    congr 1; ext x; by_cases hx : x ∈ K <;> simp [hx, ENNReal.zero_rpow_of_pos hp0]
  have hK_meas : Measurable (K.indicator (1 : E → ℝ≥0∞)) :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator hK
  have hpt : ∀ z : E, iteratedConv μ (fun _ : Fin k ↦ K.indicator 1) z ≤
      ENNReal.ofReal ((becknerYoungConst ((k : ℝ) / (k - 1)) ^ k) ^ Module.finrank ℝ E) *
        ((μ K) ^ (((k : ℝ) - 1) / k)) ^ k := fun z ↦ by
    have h := iteratedConv_le_becknerYoungConst (μ := μ) hk (p := fun _ ↦ (k : ℝ) / (k - 1))
      (fun _ ↦ hp1) hsum (f := fun _ : Fin k ↦ K.indicator 1) (fun _ ↦ hK_meas) z
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hind_rpow, one_div_div]
      using h
  have hmeas_le : P {ω | ∑ i, X i ω ∈ A} ≤
      (μ K)⁻¹ ^ k * (ENNReal.ofReal
        ((becknerYoungConst ((k : ℝ) / (k - 1)) ^ k) ^ Module.finrank ℝ E) *
        ((μ K) ^ (((k : ℝ) - 1) / k)) ^ k * μ A) := by
    rw [measure_sum_mem_eq_of_uniform (by omega) hK hA hK0 hKtop hIndep hX]
    refine mul_le_mul_right ?_ _
    exact (setLIntegral_mono' hA fun z _ ↦ hpt z).trans (by rw [setLIntegral_const])
  have hC_pos : 0 < becknerYoungConst ((k : ℝ) / (k - 1)) := becknerYoungConst_pos hp1
  have hexp_nn : 0 ≤ ((k : ℝ) - 1) / k := div_nonneg (by linarith) (by linarith)
  have hrhs_ne_top : (μ K)⁻¹ ^ k * (ENNReal.ofReal
        ((becknerYoungConst ((k : ℝ) / (k - 1)) ^ k) ^ Module.finrank ℝ E) *
        ((μ K) ^ (((k : ℝ) - 1) / k)) ^ k * μ A) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hK0)) ?_
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) hAtop
    exact ENNReal.pow_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp_nn hKtop)
  have hreal := ENNReal.toReal_mono hrhs_ne_top hmeas_le
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity :
      0 ≤ (becknerYoungConst ((k : ℝ) / (k - 1)) ^ k) ^ Module.finrank ℝ E)] at hreal
  have hμK_pos : 0 < μ.real K := ENNReal.toReal_pos hK0 hKtop
  have hpow_cancel : (μ.real K)⁻¹ ^ k * ((μ.real K) ^ (((k : ℝ) - 1) / k)) ^ k =
      (μ.real K)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hμK_pos.le,
      Real.inv_rpow hμK_pos.le, ← Real.rpow_neg hμK_pos.le, ← Real.rpow_add hμK_pos]
    have hexp : -(k : ℝ) + ((k : ℝ) - 1) / (k : ℝ) * (k : ℝ) = -1 := by
      field_simp [(by linarith : (k : ℝ) ≠ 0)]; ring
    rw [hexp, Real.rpow_neg_one]
  change (P {ω | ∑ i, X i ω ∈ A}).toReal ≤ _
  refine hreal.trans_eq ?_
  change (μ.real K)⁻¹ ^ k * ((becknerYoungConst ((k : ℝ) / (k - 1)) ^ k) ^ Module.finrank ℝ E *
      ((μ.real K) ^ (((k : ℝ) - 1) / k)) ^ k * μ.real A) = _
  calc (μ.real K)⁻¹ ^ k * ((becknerYoungConst ((k : ℝ) / (k - 1)) ^ k) ^ Module.finrank ℝ E *
        ((μ.real K) ^ (((k : ℝ) - 1) / k)) ^ k * μ.real A)
      = ((μ.real K)⁻¹ ^ k * ((μ.real K) ^ (((k : ℝ) - 1) / k)) ^ k) * μ.real A *
          (becknerYoungConst ((k : ℝ) / (k - 1)) ^ k) ^ Module.finrank ℝ E := by ring
    _ = (μ.real A / μ.real K) *
          (becknerYoungConst ((k : ℝ) / (k - 1)) ^ k) ^ Module.finrank ℝ E := by
        rw [hpow_cancel]; ring

/-- **Sharp $(k + 1)$-fold small-ball probability bound for sums of i.i.d. uniform vectors**: if
$X_0, \dots, X_{k-1}$ ($k \ge 1$) are independent and uniformly distributed on a measurable set $K$
with $0 < \mu(K) < \infty$, then for every measurable set $A$ with $\mu(A) < \infty$,
$$\mathbb{P}\Bigl(\sum_{i} X_i \in A\Bigr)
  \le \bigl(C_{(k+1)/k}^{k + 1}\bigr)^{\dim_{\mathbb{R}} E}
  \left(\frac{\mu(A)}{\mu(K)}\right)^{k / (k + 1)}.$$ -/
theorem measureReal_sum_uniform_mem_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (hk : 1 ≤ k) {K A : Set E} (hK : MeasurableSet K) (hA : MeasurableSet A)
    (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤) (hAtop : μ A ≠ ⊤)
    {X : Fin k → Ω → E} (hIndep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.cond μ K) P) :
    P.real {ω | ∑ i, X i ω ∈ A} ≤
      (becknerYoungConst (((k : ℝ) + 1) / k) ^ (k + 1)) ^ Module.finrank ℝ E *
        (μ.real A / μ.real K) ^ ((k : ℝ) / (k + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hk_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
  set p : ℝ := (((m + 1 : ℕ) : ℝ) + 1) / (m + 1 : ℕ)
  have hp1 : 1 < p := by dsimp only [p]; rw [one_lt_div hk_pos]; linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hsum : ∑ _i : Fin (m + 1 + 1), 1 / p = ((m + 1 + 1 : ℕ) : ℝ) - 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, p]
    push_cast; field_simp [hk_pos.ne', hk1_pos.ne']; ring
  let fs : Fin (m + 1 + 1) → E → ℝ≥0∞ :=
    Fin.snoc (fun _ : Fin (m + 1) ↦ K.indicator 1) ((-A).indicator 1)
  have hK_meas : Measurable (K.indicator (1 : E → ℝ≥0∞)) :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator hK
  have hA_meas : Measurable ((-A).indicator (1 : E → ℝ≥0∞)) :=
    (measurable_const (a := (1 : ℝ≥0∞))).indicator hA.neg
  have hfs_meas : ∀ i, Measurable (fs i) := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [fs, Fin.snoc_last] using hA_meas
    · simpa only [fs, Fin.snoc_castSucc] using hK_meas
  have hind_rpow : ∀ {S : Set E}, MeasurableSet S →
      ∫⁻ x, (S.indicator (1 : E → ℝ≥0∞) x) ^ p ∂μ = μ S := fun {S} hS ↦ by
    rw [← lintegral_indicator_one hS]
    congr 1; ext x; by_cases hx : x ∈ S <;> simp [hx, ENNReal.zero_rpow_of_pos hp0]
  have hconv_le := iteratedConv_le_becknerYoungConst (μ := μ) (k := m + 1 + 1) (by omega)
    (p := fun _ ↦ p) (fun _ ↦ hp1) hsum hfs_meas 0
  have hprod_eq : ∏ i : Fin (m + 1 + 1), (∫⁻ x, fs i x ^ p ∂μ) ^ (1 / p) =
      ((μ K) ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1))) ^ (m + 1) *
        (μ A) ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) := by
    rw [Fin.prod_univ_castSucc]
    have hlast : fs (Fin.last (m + 1)) = (-A).indicator 1 := Fin.snoc_last _ _
    have hinit : ∀ j : Fin (m + 1), fs j.castSucc = K.indicator 1 := fun j ↦ Fin.snoc_castSucc _ _ j
    simp only [hlast, hinit, hind_rpow hA.neg, hind_rpow hK, Measure.measure_neg,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, p, one_div_div]
  rw [hprod_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hconv_le
  have hmeas_le : P {ω | ∑ i, X i ω ∈ A} ≤
      (μ K)⁻¹ ^ (m + 1) * (ENNReal.ofReal
        ((becknerYoungConst p ^ (m + 1 + 1)) ^ Module.finrank ℝ E) *
        (((μ K) ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1))) ^ (m + 1) *
          (μ A) ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)))) := by
    rw [measure_sum_mem_eq_of_uniform (by omega) hK hA hK0 hKtop hIndep hX,
      setLIntegral_iteratedConv_eq_snoc_zero μ (fun _ : Fin (m + 1) ↦ K.indicator 1) hA]
    exact mul_le_mul_right hconv_le _
  have hC_pos : 0 < becknerYoungConst p := becknerYoungConst_pos hp1
  have hrhs_ne_top : (μ K)⁻¹ ^ (m + 1) * (ENNReal.ofReal
        ((becknerYoungConst p ^ (m + 1 + 1)) ^ Module.finrank ℝ E) *
        (((μ K) ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1))) ^ (m + 1) *
          (μ A) ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)))) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hK0)) ?_
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hKtop))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hAtop)
  have hreal := ENNReal.toReal_mono hrhs_ne_top hmeas_le
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity :
      0 ≤ (becknerYoungConst p ^ (m + 1 + 1)) ^ Module.finrank ℝ E)] at hreal
  have hμK_pos : 0 < μ.real K := ENNReal.toReal_pos hK0 hKtop
  have hpow_cancel : (μ.real K)⁻¹ ^ (m + 1) *
        ((μ.real K) ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1))) ^ (m + 1) =
      ((μ.real K) ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hμK_pos.le,
      Real.inv_rpow hμK_pos.le, ← Real.rpow_neg hμK_pos.le, ← Real.rpow_add hμK_pos,
      ← Real.rpow_neg hμK_pos.le]
    congr 1; field_simp [hk1_pos.ne']; ring
  change (P {ω | ∑ i, X i ω ∈ A}).toReal ≤ _
  refine hreal.trans_eq ?_
  change (μ.real K)⁻¹ ^ (m + 1) * ((becknerYoungConst p ^ (m + 1 + 1)) ^ Module.finrank ℝ E *
      (((μ.real K) ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1))) ^ (m + 1) *
        (μ.real A) ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)))) = _
  calc (μ.real K)⁻¹ ^ (m + 1) * ((becknerYoungConst p ^ (m + 1 + 1)) ^ Module.finrank ℝ E *
        (((μ.real K) ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1))) ^ (m + 1) *
          (μ.real A) ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1))))
      = (becknerYoungConst p ^ (m + 1 + 1)) ^ Module.finrank ℝ E *
          (((μ.real K)⁻¹ ^ (m + 1) *
            ((μ.real K) ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1))) ^ (m + 1)) *
            (μ.real A) ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1))) := by ring
    _ = (becknerYoungConst p ^ (m + 1 + 1)) ^ Module.finrank ℝ E *
          (μ.real A / μ.real K) ^ (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) := by
        rw [hpow_cancel, Real.div_rpow measureReal_nonneg hμK_pos.le]; ring

/-- **Normed-space unit-ball small-ball probability bound**: if $X_0, \dots, X_{k-1}$ ($k \ge 1$)
are independent and uniformly distributed on the closed unit ball `Metric.closedBall 0 1` of a
finite-dimensional real normed space $E$ with additive Haar measure $\mu$, then for every $R > 0$,
$$\mathbb{P}\Bigl(\Bigl\|\sum_{i} X_i\Bigr\| \le R\Bigr)
  \le \left(\frac{(1 + 1/k)^{k/2}}{\sqrt{k + 1}}\,
    R^{k / (k + 1)}\right)^{\dim_{\mathbb{R}} E}.$$ -/
theorem measureReal_norm_sum_le_of_uniform_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R)
    {X : Fin k → Ω → E} (hIndep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i)
      (ProbabilityTheory.cond μ (Metric.closedBall 0 1)) P) :
    P.real {ω | ‖∑ i, X i ω‖ ≤ R} ≤
      (((1 + 1 / (k : ℝ)) ^ ((k : ℝ) / 2) / Real.sqrt (k + 1)) *
        R ^ ((k : ℝ) / (k + 1))) ^ Module.finrank ℝ E := by
  have hB1_pos : μ (Metric.closedBall (0 : E) 1) ≠ 0 :=
    ((pos_iff_ne_zero.mpr (Measure.IsOpenPosMeasure.open_pos (Metric.ball (0 : E) 1)
      Metric.isOpen_ball (Metric.nonempty_ball.mpr zero_lt_one))).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne'
  have hB1_top : μ (Metric.closedBall (0 : E) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hBR_top : μ (Metric.closedBall (0 : E) R) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hset : {ω | ‖∑ i, X i ω‖ ≤ R} = {ω | ∑ i, X i ω ∈ Metric.closedBall 0 R} := by
    ext ω; simp [Metric.mem_closedBall, dist_zero_right]
  have hsmul : Metric.closedBall (0 : E) R = R • Metric.closedBall (0 : E) 1 := by
    ext x
    simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
    constructor
    · intro hx
      refine ⟨R⁻¹ • x, ?_, smul_inv_smul₀ hR.ne' x⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      exact (inv_mul_le_iff₀ hR).mpr (by simpa only [mul_one] using hx)
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      exact (mul_le_of_le_one_right hR.le hy)
  have hratio : μ.real (Metric.closedBall (0 : E) R) / μ.real (Metric.closedBall (0 : E) 1) =
      R ^ Module.finrank ℝ E := by
    have hvol : μ (Metric.closedBall (0 : E) R) =
        ENNReal.ofReal (R ^ Module.finrank ℝ E) * μ (Metric.closedBall (0 : E) 1) := by
      rw [hsmul, Measure.addHaar_smul_of_nonneg μ hR.le]
    have hvol_real : μ.real (Metric.closedBall (0 : E) R) =
        R ^ Module.finrank ℝ E * μ.real (Metric.closedBall (0 : E) 1) := by
      simp only [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
    have hB1_real_ne : μ.real (Metric.closedBall (0 : E) 1) ≠ 0 :=
      (ENNReal.toReal_pos hB1_pos hB1_top).ne'
    rw [hvol_real, mul_div_cancel_right₀ _ hB1_real_ne]
  rw [hset]
  have hmain := measureReal_sum_uniform_mem_le hk measurableSet_closedBall measurableSet_closedBall
    hB1_pos hB1_top hBR_top hIndep hX
  rw [hratio, becknerYoungConst_succ_div_pow_succ hk] at hmain
  refine hmain.trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast R, ← Real.rpow_mul hR.le, mul_comm (Module.finrank ℝ E : ℝ),
    Real.rpow_mul hR.le, Real.rpow_natCast]

/-- **Non-vacuity and strict `< 1` decay witness**: for two independent random variables uniformly
distributed on `[-1, 1] ⊂ ℝ`, `measureReal_norm_sum_le_of_uniform_closedBall` applies and yields
the sharp upper bound `√3 / 2 < 1` for `‖X_0 + X_1‖ ≤ 1`. -/
theorem measureReal_norm_sum_le_of_uniform_closedBall_witness :
    let P : Measure (Fin 2 → ℝ) :=
      Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.cond volume (Metric.closedBall (0 : ℝ) 1)
    P.real {ω : Fin 2 → ℝ | ‖∑ i : Fin 2, ω i‖ ≤ 1} ≤ Real.sqrt 3 / 2 ∧ Real.sqrt 3 / 2 < 1 := by
  dsimp only
  have hB1_pos : (volume : Measure ℝ) (Metric.closedBall (0 : ℝ) 1) ≠ 0 := by
    rw [Real.closedBall_eq_Icc, Real.volume_Icc]; norm_num
  have hB1_top : (volume : Measure ℝ) (Metric.closedBall (0 : ℝ) 1) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  have hprob : IsProbabilityMeasure
      (ProbabilityTheory.cond (volume : Measure ℝ) (Metric.closedBall (0 : ℝ) 1)) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hB1_pos hB1_top
  have hindep : ProbabilityTheory.iIndepFun (fun i (ω : Fin 2 → ℝ) ↦ ω i)
      (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.cond volume (Metric.closedBall (0 : ℝ) 1)) :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ measurable_id.aemeasurable
  have hlaw : ∀ i : Fin 2, ProbabilityTheory.HasLaw (fun ω : Fin 2 → ℝ ↦ ω i)
      (ProbabilityTheory.cond volume (Metric.closedBall (0 : ℝ) 1))
      (Measure.pi fun _ : Fin 2 ↦ ProbabilityTheory.cond volume (Metric.closedBall (0 : ℝ) 1)) :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval
        (fun _ : Fin 2 ↦ ProbabilityTheory.cond (volume : Measure ℝ) (Metric.closedBall 0 1))
        i).map_eq⟩
  have hbound := measureReal_norm_sum_le_of_uniform_closedBall (E := ℝ) (μ := volume)
    (k := 2) (by omega) zero_lt_one hindep hlaw
  have hval : (((1 + 1 / ((2 : ℕ) : ℝ)) ^ (((2 : ℕ) : ℝ) / 2) / Real.sqrt ((2 : ℕ) + 1)) *
      (1 : ℝ) ^ (((2 : ℕ) : ℝ) / ((2 : ℕ) + 1))) ^ Module.finrank ℝ ℝ = Real.sqrt 3 / 2 := by
    rw [Module.finrank_self, pow_one, Real.one_rpow, mul_one]
    norm_num
    rw [div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne', div_mul_eq_mul_div,
      Real.mul_self_sqrt (by norm_num)]
  refine ⟨hval ▸ hbound, ?_⟩
  linarith [show Real.sqrt 3 < 2 from
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)]

end MeasureTheory
