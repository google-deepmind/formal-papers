module

public import PaperLib.Analysis.ODE.CaputoODE.Basic
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial

import PaperLib.Analysis.ODE.CaputoODE.Comparison
import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall

/-!
# Linear Caputo Variation of Constants for Bounded Measurable Forcing

Extends the Riemann--Liouville semigroup identity and the scalar complex Caputo linear
variation-of-constants representation to inhomogeneous terms $g \colon \mathbb{R} \to \mathbb{C}$
that are bounded and `AEStronglyMeasurable` on $(0, T)$ rather than continuous.

## Main declarations

* `PaperLib.ODE.integrableOn_rl_of_bdd_meas`
* `PaperLib.ODE.continuousOn_rlIntegral_of_bdd_aestronglyMeasurable`
* `PaperLib.ODE.rlIntegral_rlIntegral_of_bdd_aestronglyMeasurable`
* `PaperLib.ODE.caputo_linear_voc_of_bdd_aestronglyMeasurable`

## References

* Shuvojit Mondal, Nandadulal Bairagi, *On the stability of fractional order Leslie-Gower type
  model with non-monotone functional response of intermediate predator*, arXiv:2401.06734 (2024)
  (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology

namespace PaperLib.ODE

open PaperLib.MeasureTheory

public section

private lemma integrableOn_sub_rpow_Ioo_ab {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) :
    IntegrableOn (fun s : ℝ ↦ (b - s) ^ (α - 1)) (Ioo a b) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  simpa using (intervalIntegral.intervalIntegrable_rpow' (by linarith) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume (b - b) (b - a)).comp_sub_left b |>.symm

/-- Riemann--Liouville integrability and $M (b - a)^\alpha / \Gamma(\alpha + 1)$ norm
bound for a bounded strongly measurable function on $(0, T)$. -/
public theorem integrableOn_rl_of_bdd_meas {α a b T M : ℝ} (hα : 0 < α) (_hM : 0 ≤ M)
    {h : ℝ → ℂ} (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 T)))
    (hh_bd : ∀ s ∈ Ioo 0 T, ‖h s‖ ≤ M) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) :
    RiemannLiouvilleIntegrable α a h b ∧
      ‖riemannLiouvilleIntegral α a h b‖ ≤ M * (b - a) ^ α / Real.Gamma (α + 1) := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hbd : ∀ s ∈ Ioo a b, ‖h s‖ ≤ M := fun s hs ↦ hh_bd s ⟨ha0.trans_lt hs.1, hs.2.trans_le hbT⟩
  refine ⟨?_, MeasureTheory.norm_riemannLiouvilleIntegral_le hα hab hbd⟩
  rw [riemannLiouvilleIntegrable_iff]
  rcases hab.eq_or_lt with rfl | _
  · simp
  · refine (((integrableOn_sub_rpow_Ioo_ab hα hab).div_const (Real.Gamma α)).mul_const M).mono'
      ((((continuousOn_const.sub continuousOn_id).rpow_const fun _ (hs : _ ∈ Ioo a b) ↦
        Or.inl (sub_ne_zero.mpr hs.2.ne')).div_const (Real.Gamma α) |>.aestronglyMeasurable
        measurableSet_Ioo).smul (hh_meas.mono_set (Ioo_subset_Ioo ha0 hbT))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _) hG)]
    exact mul_le_mul_of_nonneg_left (hbd s hs)
      (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hG.le)

private lemma riemannLiouvilleIntegral_holder_of_bdd_meas {α T M : ℝ}
    (hα0 : 0 < α) (_hα1 : α ≤ 1) (_hT : 0 ≤ T) (hM : 0 ≤ M) {h : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 T)))
    (hh_bd : ∀ s ∈ Ioo 0 T, ‖h s‖ ≤ M) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (ht₁₂ : t₁ ≤ t₂) :
    ‖riemannLiouvilleIntegral α 0 h t₂ - riemannLiouvilleIntegral α 0 h t₁‖ ≤
      (2 * M / Real.Gamma (α + 1)) * (t₂ - t₁) ^ α := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  rcases ht₁₂.eq_or_lt with rfl | ht₁_lt_t₂
  · simp [Real.zero_rpow hα0.ne']
  · rcases ht₁.1.eq_or_lt with rfl | ha_lt_t₁
    · rw [riemannLiouvilleIntegral_same, sub_zero]
      have hb := (integrableOn_rl_of_bdd_meas hα0 hM hh_meas hh_bd le_rfl ht₁_lt_t₂.le ht₂.2).2
      linarith [hb, show 0 ≤ M * (t₂ - 0) ^ α / Real.Gamma (α + 1) from by positivity,
        show (2 * M / Real.Gamma (α + 1)) * (t₂ - 0) ^ α =
          2 * (M * (t₂ - 0) ^ α / Real.Gamma (α + 1)) by ring]
    · have hint_all := riemannLiouvilleIntegrable_iff.mp
        (integrableOn_rl_of_bdd_meas hα0 hM hh_meas hh_bd le_rfl ht₂.1 ht₂.2).1
      have hint_t₁ := riemannLiouvilleIntegrable_iff.mp
        (integrableOn_rl_of_bdd_meas hα0 hM hh_meas hh_bd le_rfl ht₁.1 ht₁.2).1
      have hsplit : riemannLiouvilleIntegral α 0 h t₂ =
          (∫ s in Ioo 0 t₁, ((t₂ - s) ^ (α - 1) / Real.Gamma α) • h s) +
            riemannLiouvilleIntegral α t₁ h t₂ := by
        rw [riemannLiouvilleIntegral_def, (Ioo_union_Ico_eq_Ioo ha_lt_t₁ ht₁_lt_t₂.le).symm,
          setIntegral_union
            (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 t₁) (h2 : _ ∈ Ico t₁ t₂) ↦
              not_lt_of_ge h2.1 h1.2) measurableSet_Ico
            (hint_all.mono_set (Ioo_subset_Ioo_right ht₁_lt_t₂.le))
            (hint_all.mono_set (Ico_subset_Ioo_left ha_lt_t₁)),
          integral_Ico_eq_integral_Ioo, ← riemannLiouvilleIntegral_def]
      have hi₁ := Real.integrableOn_sub_rpow_Ioo hα0 t₁
      have hi₂ : IntegrableOn (fun s : ℝ ↦ (t₂ - s) ^ (α - 1)) (Ioo 0 t₁) :=
        (Real.integrableOn_sub_rpow_Ioo hα0 t₂).mono_set (Ioo_subset_Ioo_right ht₁_lt_t₂.le)
      have hbound1 : ‖(∫ s in Ioo 0 t₁, ((t₂ - s) ^ (α - 1) / Real.Gamma α) • h s) -
          riemannLiouvilleIntegral α 0 h t₁‖ ≤ M * (t₂ - t₁) ^ α / Real.Gamma (α + 1) := by
        rw [riemannLiouvilleIntegral_def,
          ← integral_sub (hint_all.mono_set (Ioo_subset_Ioo_right ht₁_lt_t₂.le)) hint_t₁]
        have h1 : ‖∫ s in Ioo 0 t₁,
              (((t₂ - s) ^ (α - 1) / Real.Gamma α) • h s -
                ((t₁ - s) ^ (α - 1) / Real.Gamma α) • h s)‖ ≤
            ∫ s in Ioo 0 t₁, (M / Real.Gamma α) * ((t₁ - s) ^ (α - 1) - (t₂ - s) ^ (α - 1)) := by
          refine norm_integral_le_of_norm_le ((hi₁.sub hi₂).const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hrpow : (t₂ - s) ^ (α - 1) ≤ (t₁ - s) ^ (α - 1) :=
            Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2) (by linarith) (by linarith)
          rw [← sub_smul, ← sub_div, norm_smul, Real.norm_eq_abs,
            abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hG.le),
            show -(((t₂ - s) ^ (α - 1) - (t₁ - s) ^ (α - 1)) / Real.Gamma α) =
              ((t₁ - s) ^ (α - 1) - (t₂ - s) ^ (α - 1)) / Real.Gamma α by ring]
          exact (mul_le_mul_of_nonneg_left (hh_bd s ⟨hs.1, hs.2.trans_le ht₁.2⟩)
            (div_nonneg (sub_nonneg.mpr hrpow) hG.le)).trans_eq (by ring)
        have ht₂_val : (∫ s in Ioo 0 t₁, (t₂ - s) ^ (α - 1)) =
            ((t₂ - 0) ^ α - (t₂ - t₁) ^ α) / α := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha_lt_t₁.le]
          simpa using (intervalIntegral.integral_comp_sub_left
            (fun u : ℝ ↦ u ^ (α - 1)) t₂ (a := 0) (b := t₁)).trans
            (integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α - 1)))
        have hrpow_mono : (t₁ - 0) ^ α ≤ (t₂ - 0) ^ α :=
          Real.rpow_le_rpow (sub_nonneg.mpr ha_lt_t₁.le) (by linarith) hα0.le
        calc ‖∫ s in Ioo 0 t₁, _‖
            ≤ ∫ s in Ioo 0 t₁, (M / Real.Gamma α) * ((t₁ - s) ^ (α - 1) - (t₂ - s) ^ (α - 1)) := h1
          _ = (M / Real.Gamma α) * (((t₁ - 0) ^ α - ((t₂ - 0) ^ α - (t₂ - t₁) ^ α)) / α) := by
              rw [integral_const_mul, integral_sub hi₁ hi₂,
                Real.integral_sub_rpow_Ioo hα0 ha_lt_t₁.le, ht₂_val]; ring_nf
          _ ≤ (M / Real.Gamma α) * ((t₂ - t₁) ^ α / α) := by gcongr; linarith
          _ = M * (t₂ - t₁) ^ α / Real.Gamma (α + 1) := by
              rw [Real.Gamma_add_one hα0.ne']; field_simp [hα0.ne', hG.ne']
      have hbound2 :=
        (integrableOn_rl_of_bdd_meas hα0 hM hh_meas hh_bd ha_lt_t₁.le ht₁_lt_t₂.le ht₂.2).2
      rw [hsplit, add_sub_right_comm]
      exact (norm_add_le _ _).trans (by
        linarith [add_le_add hbound1 hbound2, show (2 * M / Real.Gamma (α + 1)) * (t₂ - t₁) ^ α =
          M * (t₂ - t₁) ^ α / Real.Gamma (α + 1) + M * (t₂ - t₁) ^ α / Real.Gamma (α + 1) by ring])

/-- Continuity on $[0, T]$ of the Riemann--Liouville fractional integral of a bounded
strongly measurable function of order $\alpha \in (0, 1]$. -/
public theorem continuousOn_rlIntegral_of_bdd_aestronglyMeasurable {α T M : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T) (hM : 0 ≤ M) {h : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 T)))
    (hh_bd : ∀ s ∈ Ioo 0 T, ‖h s‖ ≤ M) :
    ContinuousOn (riemannLiouvilleIntegral α 0 h) (Icc 0 T) := by
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  let L_H : ℝ := 2 * M / Real.Gamma (α + 1) + 1
  have hLH : 0 < L_H := by positivity
  intro t₁ ht₁; rw [Metric.continuousWithinAt_iff]; intro ε hε
  refine ⟨(ε / L_H) ^ (1 / α), by positivity, fun t₂ ht₂ hdist ↦ ?_⟩
  have hdiff_le : ‖riemannLiouvilleIntegral α 0 h t₂ - riemannLiouvilleIntegral α 0 h t₁‖ ≤
      L_H * |t₂ - t₁| ^ α := by
    rcases le_total t₁ t₂ with h12 | h21
    · rw [abs_of_nonneg (sub_nonneg.mpr h12)]
      exact (riemannLiouvilleIntegral_holder_of_bdd_meas
        hα0 hα1 hT hM hh_meas hh_bd ht₁ ht₂ h12).trans
        (mul_le_mul_of_nonneg_right (by dsimp [L_H]; linarith) (by positivity))
    · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr h21), neg_sub]
      exact (riemannLiouvilleIntegral_holder_of_bdd_meas
        hα0 hα1 hT hM hh_meas hh_bd ht₂ ht₁ h21).trans
        (mul_le_mul_of_nonneg_right (by dsimp [L_H]; linarith) (by positivity))
  have hp := Real.rpow_lt_rpow (abs_nonneg (t₂ - t₁)) (by simpa [Real.dist_eq] using hdist) hα0
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα0.ne', Real.rpow_one] at hp
  rw [dist_eq_norm]
  exact hdiff_le.trans_lt ((mul_lt_mul_of_pos_left hp hLH).trans_eq (mul_div_cancel₀ ε hLH.ne'))

/-- Semigroup law $I_{0^+}^\alpha I_{0^+}^\beta h = I_{0^+}^{\alpha + \beta} h$ on
$[0, T]$ for a bounded strongly measurable function $h$ on $(0, T)$. -/
public theorem rlIntegral_rlIntegral_of_bdd_aestronglyMeasurable {α β T M : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (_hT : 0 ≤ T) (hM : 0 ≤ M) {h : ℝ → ℂ}
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 T)))
    (hh_bd : ∀ s ∈ Ioo 0 T, ‖h s‖ ≤ M) {x : ℝ} (hx : x ∈ Icc 0 T) :
    riemannLiouvilleIntegral α 0 (riemannLiouvilleIntegral β 0 h) x =
      riemannLiouvilleIntegral (α + β) 0 h x := by
  rcases hx.1.eq_or_lt with rfl | hax
  · simp
  · let hext : ℝ → ℂ := (Ioo 0 T).indicator h
    have hext_meas : AEStronglyMeasurable hext volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hh_meas
    have hext_bd : ∀ s : ℝ, ‖hext s‖ ≤ M := fun s ↦ by
      by_cases hs : s ∈ Ioo 0 T <;> simp [hext, hs, hM, hh_bd]
    have hcongr_in : ∀ s ∈ Ioo 0 x,
        riemannLiouvilleIntegral β 0 h s = riemannLiouvilleIntegral β 0 hext s := fun s hs ↦
      riemannLiouvilleIntegral_congr fun u hu ↦ by
        simp [hext, (⟨hu.1, hu.2.trans (hs.2.trans_le hx.2)⟩ : u ∈ Ioo 0 T)]
    have hcongr_out : riemannLiouvilleIntegral (α + β) 0 h x =
        riemannLiouvilleIntegral (α + β) 0 hext x :=
      riemannLiouvilleIntegral_congr fun u hu ↦ by
        simp [hext, (⟨hu.1, hu.2.trans_le hx.2⟩ : u ∈ Ioo 0 T)]
    rw [riemannLiouvilleIntegral_congr hcongr_in, hcongr_out]
    let μ : Measure ℝ := volume.restrict (Ioo 0 x)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let K : ℝ × ℝ → ℂ := S.indicator fun p ↦
      (((x - p.1) ^ (α - 1) / Real.Gamma α) * ((p.1 - p.2) ^ (β - 1) / Real.Gamma β)) • hext p.2
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
    have hGαβ : 0 < Real.Gamma (α + β) := Real.Gamma_pos_of_pos (by positivity)
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) :=
      AEStronglyMeasurable.indicator
        (((measurable_const.sub measurable_fst).pow_const _ |>.div_const _ |>.mul
          ((measurable_fst.sub measurable_snd).pow_const _
            |>.div_const _)).aestronglyMeasurable.smul
          ((hext_meas.mono_measure Measure.restrict_le_self).comp_snd (ν := μ))) hS
    have hslice_eq : ∀ s : ℝ, (fun u : ℝ ↦ K (s, u)) = (Ioo 0 s).indicator fun u ↦
        (((x - s) ^ (α - 1) / Real.Gamma α) * ((s - u) ^ (β - 1) / Real.Gamma β)) • hext u :=
      fun s ↦ by
        ext u; by_cases hu : u ∈ Ioo 0 s
        · simp [K, S, hu.1, hu.2]
        · by_cases hus : u < s
          · have hu0 : ¬ 0 < u := fun h0 ↦ hu ⟨h0, hus⟩
            simp [K, S, hu, hus, hext, hu0]
          · simp [K, S, hu, hus]
    have hslice_int : ∀ s ∈ Ioo 0 x, Integrable (fun u : ℝ ↦ K (s, u)) μ := fun s hs ↦ by
      rw [hslice_eq s, integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le)]
      refine ((((Real.integrableOn_sub_rpow_Ioo hβ s).div_const (Real.Gamma β)).const_mul
        ((x - s) ^ (α - 1) / Real.Gamma α)).mul_const M).mono' ?_ ?_
      · exact ((continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).rpow_const
          fun _ (hu : _ ∈ Ioo 0 s) ↦ Or.inl (sub_ne_zero.mpr hu.2.ne')).div_const
          (Real.Gamma β))).aestronglyMeasurable measurableSet_Ioo).smul
          ((hext_meas.mono_measure Measure.restrict_le_self).mono_set
            (Ioo_subset_Ioo_right hs.2.le))
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _) hGα)
            (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _) hGβ))]
        exact (mul_le_mul_of_nonneg_left (hext_bd u) (mul_nonneg
          (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hGα.le)
          (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _) hGβ.le))).trans_eq (by ring)
    have hK_int : Integrable K (μ.prod μ) := by
      rw [integrable_prod_iff hK_meas]
      refine ⟨Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) hslice_int, ?_⟩
      have hdom_s : Integrable (fun s : ℝ ↦
            (M * x ^ β / (Real.Gamma α * Real.Gamma (β + 1))) * (x - s) ^ (α - 1)) μ :=
          (Real.integrableOn_sub_rpow_Ioo hα x).const_mul _
      refine hdom_s.mono' hK_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hint_eq : (∫ u, ‖K (s, u)‖ ∂μ) = ∫ u in Ioo 0 s,
          (((x - s) ^ (α - 1) / Real.Gamma α) * ((s - u) ^ (β - 1) / Real.Gamma β)) * ‖hext u‖ := by
        rw [show (fun u ↦ ‖K (s, u)‖) = (Ioo 0 s).indicator fun u ↦
            (((x - s) ^ (α - 1) / Real.Gamma α) * ((s - u) ^ (β - 1) / Real.Gamma β)) * ‖hext u‖ by
          ext u; rw [congrFun (hslice_eq s) u, norm_indicator_eq_indicator_norm]
          by_cases hu : u ∈ Ioo 0 s
          · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, norm_smul, Real.norm_eq_abs,
              abs_of_pos (mul_pos
                (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _) hGα)
                (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _) hGβ))]
          · simp [hu],
          integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le)]
      rw [hint_eq]
      have hnorm_int : IntegrableOn (fun u ↦
          (((x - s) ^ (α - 1) / Real.Gamma α) * ((s - u) ^ (β - 1) / Real.Gamma β)) * ‖hext u‖)
          (Ioo 0 s) := by
        have hbase_int : IntegrableOn (fun u ↦ ‖K (s, u)‖) (Ioo 0 x) := (hslice_int s hs).norm
        refine (hbase_int.mono_set (Ioo_subset_Ioo_right hs.2.le)).congr_fun
          (fun u hu ↦ ?_) measurableSet_Ioo
        dsimp only
        rw [congrFun (hslice_eq s) u, Set.indicator_of_mem hu, norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _) hGα)
            (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _) hGβ))]
      have hrhs_int : IntegrableOn (fun u ↦
          (((x - s) ^ (α - 1) / Real.Gamma α) * ((s - u) ^ (β - 1) / Real.Gamma β)) * M)
          (Ioo 0 s) :=
        (((Real.integrableOn_sub_rpow_Ioo hβ s).div_const (Real.Gamma β)).const_mul
          ((x - s) ^ (α - 1) / Real.Gamma α)).mul_const M
      refine (setIntegral_mono_on hnorm_int hrhs_int measurableSet_Ioo fun u hu ↦ ?_).trans ?_
      · exact mul_le_mul_of_nonneg_left (hext_bd u) (mul_nonneg
          (div_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le hGα.le)
          (div_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _).le hGβ.le))
      · rw [show (fun u : ℝ ↦
            (((x - s) ^ (α - 1) / Real.Gamma α) * ((s - u) ^ (β - 1) / Real.Gamma β)) * M) =
            fun u ↦ (((x - s) ^ (α - 1) / Real.Gamma α) * M / Real.Gamma β) * (s - u) ^ (β - 1) by
          ext u; ring]
        rw [integral_const_mul, Real.integral_sub_rpow_Ioo hβ hs.1.le]
        have hsx : s ^ β ≤ x ^ β := Real.rpow_le_rpow hs.1.le hs.2.le hβ.le
        have hxs_nn : 0 ≤ (x - s) ^ (α - 1) := (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
        rw [Real.Gamma_add_one hβ.ne']
        have heq_lhs : (((x - s) ^ (α - 1) / Real.Gamma α) * M / Real.Gamma β) * (s ^ β / β) =
            (M * s ^ β / (Real.Gamma α * (β * Real.Gamma β))) * (x - s) ^ (α - 1) := by
          field_simp [hGα.ne', hGβ.ne', hβ.ne']
        rw [heq_lhs]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsx hM) (by positivity)) hxs_nn
    have hslice_K : ∀ s ∈ Ioo 0 x, ∫ u in Ioo 0 x, K (s, u) =
        ((x - s) ^ (α - 1) / Real.Gamma α) • riemannLiouvilleIntegral β 0 hext s := fun s hs ↦ by
      have heq : (∫ u in Ioo 0 x, K (s, u)) = ∫ u in Ioo 0 x, (Ioo 0 s).indicator
          (fun u ↦ (((x - s) ^ (α - 1) / Real.Gamma α) *
            ((s - u) ^ (β - 1) / Real.Gamma β)) • hext u) u :=
        setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          by_cases hus : u < s <;> simp [K, S, hus, hu.1]
      rw [heq, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right hs.2.le),
        riemannLiouvilleIntegral_def, ← integral_smul]
      exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ (smul_smul _ _ _).symm
    have hrhs_slice : ∀ u ∈ Ioo 0 x, ∫ s in Ioo 0 x, K (s, u) =
        ((x - u) ^ (α + β - 1) / Real.Gamma (α + β)) • hext u := fun u hu ↦ by
      have heq : (∫ s in Ioo 0 x, K (s, u)) = ∫ s in Ioo 0 x, (Ioo u x).indicator
          (fun s ↦ (((x - s) ^ (α - 1) / Real.Gamma α) *
            ((s - u) ^ (β - 1) / Real.Gamma β)) • hext u) s :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          by_cases hus : u < s <;> simp [K, S, hus, hs.2]
      rw [heq, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le), integral_smul_const]
      congr 1
      have hrl := riemannLiouvilleIntegral_sub_rpow (α := α) (β := β - 1) (a := u) (x := x)
        hα (by linarith) hu.2
      rw [riemannLiouvilleIntegral_def] at hrl
      have heq2 : (∫ s in Ioo u x, ((x - s) ^ (α - 1) / Real.Gamma α) *
          ((s - u) ^ (β - 1) / Real.Gamma β)) =
          (∫ s in Ioo u x, ((x - s) ^ (α - 1) / Real.Gamma α) • ((s - u) ^ (β - 1))) /
            Real.Gamma β := by
        rw [← integral_div]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul]; ring
      rw [heq2, hrl]; simp only [sub_add_cancel]
      rw [show α + (β - 1) + 1 = α + β by ring, show α + (β - 1) = α + β - 1 by ring]
      field_simp [hGα.ne', hGβ.ne', hGαβ.ne']
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
      ← setIntegral_congr_fun measurableSet_Ioo hslice_K,
      ← setIntegral_congr_fun measurableSet_Ioo hrhs_slice]
    exact MeasureTheory.integral_integral_swap hK_int

private lemma hasDerivAt_rlIntegral_one_instab {a b x : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (riemannLiouvilleIntegral 1 a f) (f x) x := by
  refine (intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hy.1.le,
    integral_Ioc_eq_integral_Ioo]

private lemma setIntegral_Ioo_deriv_eq_sub_instab {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hint : IntegrableOn f' (Ioo a b)) :
    ∫ x in Ioo a b, f' x = f b - f a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hf'
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hint)
    ((hf a (left_mem_Icc.mpr hab.le)).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab)))
    ((hf b (right_mem_Icc.mpr hab.le)).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hab)))

/-- Complex scalar Caputo linear variation-of-constants formula on $[0, T]$ for continuous
solutions driven by bounded strongly measurable inhomogeneous forcing $g$. -/
public theorem caputo_linear_voc_of_bdd_aestronglyMeasurable {m T Mg : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hT : 0 ≤ T) (hMg : 0 ≤ Mg) (lam : ℂ) {z g : ℝ → ℂ}
    (hz_cont : ContinuousOn z (Icc 0 T))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hg_bd : ∀ s ∈ Ioo 0 T, ‖g s‖ ≤ Mg)
    (hcap : ∀ s ∈ Ioo 0 T, HasCaputoDerivAt m 0 z (lam * z s + g s) s) :
    z T = z 0 * Complex.mittagLefflerOne (m : ℂ) (lam * ((T ^ m : ℝ) : ℂ)) +
      ∫ s in Ioo 0 T, ((T - s) ^ (m - 1) : ℝ) •
        (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((T - s) ^ m : ℝ)) * g s) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp [Real.zero_rpow hm0.ne']
  · obtain ⟨Bz₀, hBz₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
    let Bz : ℝ := max Bz₀ 0
    have hz_bd : ∀ s ∈ Icc 0 T, ‖z s‖ ≤ Bz := fun s hs ↦ (hBz₀ s hs).trans (le_max_left _ _)
    let h : ℝ → ℂ := fun s ↦ lam * z s + g s
    let Mh : ℝ := ‖lam‖ * Bz + Mg
    have hMh_nn : 0 ≤ Mh := by positivity
    have hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 T)) :=
      ((continuousOn_const.mul (hz_cont.mono Ioo_subset_Icc_self)).aestronglyMeasurable
        measurableSet_Ioo).add hg_meas
    have hh_bd : ∀ s ∈ Ioo 0 T, ‖h s‖ ≤ Mh := fun s hs ↦ by
      refine (norm_add_le _ _).trans (add_le_add ?_ (hg_bd s hs))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hz_bd s (Ioo_subset_Icc_self hs)) (norm_nonneg _)
    have hh_int : IntegrableOn h (Ioo 0 T) :=
      (integrableOn_const (by simp : volume (Ioo 0 T) ≠ ⊤)).mono' hh_meas
        (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioo) hh_bd)
    have hz_vol : ∀ t ∈ Icc 0 T, z t = z 0 + riemannLiouvilleIntegral m 0 h t := by
      intro t ht; rcases ht.1.eq_or_lt with rfl | ht_pos
      · simp
      · rcases hm1.eq_or_lt with rfl | hlt
        · rw [riemannLiouvilleIntegral_one,
            setIntegral_Ioo_deriv_eq_sub_instab ht_pos (hz_cont.mono (Icc_subset_Icc_right ht.2))
              (fun s hs ↦ hasCaputoDerivAt_one_iff.mp (hcap s ⟨hs.1, hs.2.trans_le ht.2⟩))
              (hh_int.mono_set (Ioo_subset_Ioo_right ht.2)), add_sub_cancel]
        · let F : ℝ → ℂ := riemannLiouvilleIntegral (1 - m) 0 (fun s ↦ z s - z 0)
          have hF_cont : ContinuousOn F (Icc 0 T) :=
            continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hlt) hT_pos.le
              (hz_cont.sub continuousOn_const)
          have hF_eq : ∀ y ∈ Icc 0 T, F y = riemannLiouvilleIntegral 1 0 h y := fun y hy ↦ by
            rcases hy.1.eq_or_lt with rfl | hy_pos
            · simp [F]
            · rw [riemannLiouvilleIntegral_one,
                setIntegral_Ioo_deriv_eq_sub_instab hy_pos
                  (hF_cont.mono (Icc_subset_Icc_right hy.2))
                  (fun s hs ↦ (hasCaputoDerivAt_of_ne_one_iff hlt.ne).mp
                    (hcap s ⟨hs.1, hs.2.trans_le hy.2⟩))
                  (hh_int.mono_set (Ioo_subset_Ioo_right hy.2)),
                show F 0 = 0 from riemannLiouvilleIntegral_same _ _ _, sub_zero]
          let err : ℝ → ℂ := fun s ↦ (z s - z 0) - riemannLiouvilleIntegral m 0 h s
          have hrl_cont := continuousOn_rlIntegral_of_bdd_aestronglyMeasurable
            hm0 hm1 hT_pos.le hMh_nn hh_meas hh_bd
          have herr_cont : ContinuousOn err (Icc 0 T) :=
            (hz_cont.sub continuousOn_const).sub hrl_cont
          have herr_int1 : ∀ y ∈ Icc 0 T, riemannLiouvilleIntegral 1 0 err y = 0 := fun y hy ↦ by
            have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral hm0 (sub_pos.mpr hlt)
              herr_cont hy
            rw [add_sub_cancel] at hsemi; rw [← hsemi]
            have hzero_on : ∀ u ∈ Ioo 0 y, riemannLiouvilleIntegral (1 - m) 0 err u = 0 :=
              fun u hu ↦ by
                have hu_T : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans hy.2⟩
                let z₀_fn : ℝ → ℂ := fun s ↦ z s - z 0
                have hz0_i : RiemannLiouvilleIntegrable (1 - m) 0 z₀_fn u :=
                  ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hlt)
                    ((hz_cont.sub continuousOn_const).mono (Icc_subset_Icc_right hu_T.2))
                have hIh_i :
                    RiemannLiouvilleIntegrable (1 - m) 0 (riemannLiouvilleIntegral m 0 h) u :=
                  ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hlt)
                    (hrl_cont.mono (Icc_subset_Icc_right hu_T.2))
                change riemannLiouvilleIntegral (1 - m) 0
                  (z₀_fn - riemannLiouvilleIntegral m 0 h) u = 0
                rw [riemannLiouvilleIntegral_sub hz0_i hIh_i,
                  rlIntegral_rlIntegral_of_bdd_aestronglyMeasurable (sub_pos.mpr hlt) hm0 hT_pos.le
                    hMh_nn hh_meas hh_bd hu_T, sub_add_cancel]
                exact sub_eq_zero.mpr (hF_eq u hu_T)
            rw [riemannLiouvilleIntegral_congr (g := (0 : ℝ → ℂ)) hzero_on,
              riemannLiouvilleIntegral_zero]
          have hsub : Icc 0 T ⊆ {s ∈ Icc 0 T | err s = 0} := by
            conv_lhs => rw [← closure_Ioo hT_pos.ne]
            refine closure_minimal (fun s hs ↦ ⟨Ioo_subset_Icc_self hs, ?_⟩)
              (herr_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
            exact (hasDerivAt_rlIntegral_one_instab herr_cont hs).unique <|
              (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq (by
                filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
                exact herr_int1 y (Ioo_subset_Icc_self hy))
          have herr_t : err t = 0 := (hsub ht).2; dsimp only [err] at herr_t
          rwa [sub_eq_zero, sub_eq_iff_eq_add'] at herr_t
    let z_hom : ℝ → ℂ := fun t ↦ z 0 * Complex.mittagLefflerOne (m : ℂ) (lam * ((t ^ m : ℝ) : ℂ))
    have hm_re : 0 < (m : ℂ).re := by simpa using hm0
    have hzhom_cont : ContinuousOn z_hom (Icc 0 T) :=
      continuousOn_const.mul
        ((Complex.differentiable_mittagLefflerOne hm_re).continuous.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hm0.le))))
    have hzhom_cap : ∀ s ∈ Ioo 0 T, HasCaputoDerivAt m 0 z_hom (lam * z_hom s + 0) s := by
      have hvoc0 := (caputo_linear_variation_complex (lam := lam) (u₀ := z 0) (u := z_hom)
        hm0 hm1 hT_pos.le (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℂ)) (Icc 0 T))).mpr
        fun t _ ↦ by dsimp [z_hom]; simp
      exact fun s hs ↦ hvoc0.hasCaputoDerivAt hs
    have hzhom_vol : ∀ t ∈ Icc 0 T,
        z_hom t = z 0 + riemannLiouvilleIntegral m 0 (fun s ↦ lam * z_hom s) t := fun t ht ↦ by
      have hv := eq_add_riemannLiouvilleIntegral_of_hasCaputoDerivAt (g := fun s ↦ lam * z_hom s)
        hm0 hm1 hzhom_cont (continuousOn_const.mul hzhom_cont)
        (fun s hs ↦ by simpa using hzhom_cap s hs) t ht
      have h0 : z_hom 0 = z 0 := by dsimp [z_hom]; simp [Real.zero_rpow hm0.ne']
      rwa [h0] at hv
    let v : ℝ → ℂ := fun t ↦ ∫ s in Ioo 0 t, ((t - s) ^ (m - 1) : ℝ) •
      (Complex.mittagLeffler (m : ℂ) (m : ℂ) (lam * ((t - s) ^ m : ℝ)) * g s)
    let vTerm : ℕ → ℝ → ℂ := fun k t ↦
      lam ^ k * riemannLiouvilleIntegral (m * ((k + 1 : ℕ) : ℝ)) 0 g t
    let B : ℕ → ℝ := fun k ↦ Mg * T ^ m *
      ((‖lam‖ * T ^ m) ^ k / Real.Gamma (m * (k : ℝ) + (m + 1)))
    have hB_sum : Summable B :=
      (Real.hasSum_mittagLeffler hm0 (m + 1) (‖lam‖ * T ^ m)).summable.mul_left _
    have ht_pow : ∀ (k : ℕ) {t : ℝ}, t ∈ Icc 0 T →
        t ^ (m * ((k + 1 : ℕ) : ℝ)) ≤ T ^ m * (T ^ m) ^ k := fun k t ht ↦ by
      have hαk : 0 < m * ((k + 1 : ℕ) : ℝ) := by positivity
      have he : m * ((k + 1 : ℕ) : ℝ) = m + m * (k : ℝ) := by push_cast; ring
      calc t ^ (m * ((k + 1 : ℕ) : ℝ)) ≤ T ^ (m * ((k + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow ht.1 ht.2 hαk.le
        _ = T ^ m * (T ^ m) ^ k := by
            rw [he, Real.rpow_add hT_pos, Real.rpow_mul hT_pos.le, Real.rpow_natCast]
    have hrl_term_bd : ∀ (k : ℕ) {t : ℝ}, t ∈ Icc 0 T → ‖vTerm k t‖ ≤ B k := fun k t ht ↦ by
      dsimp only [vTerm, B]; rw [norm_mul, norm_pow]
      have hαk : 0 < m * ((k + 1 : ℕ) : ℝ) := by positivity
      have hrl_le := (integrableOn_rl_of_bdd_meas hαk hMg hg_meas hg_bd le_rfl ht.1 ht.2).2
      rw [sub_zero] at hrl_le
      have hG_nn : 0 ≤ Real.Gamma (m * ((k + 1 : ℕ) : ℝ) + 1) :=
        (Real.Gamma_pos_of_pos (by positivity)).le
      calc ‖lam‖ ^ k * ‖riemannLiouvilleIntegral (m * ((k + 1 : ℕ) : ℝ)) 0 g t‖
          ≤ ‖lam‖ ^ k * (Mg * t ^ (m * ((k + 1 : ℕ) : ℝ)) /
              Real.Gamma (m * ((k + 1 : ℕ) : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hrl_le (by positivity)
        _ ≤ ‖lam‖ ^ k * (Mg * (T ^ m * (T ^ m) ^ k) /
              Real.Gamma (m * ((k + 1 : ℕ) : ℝ) + 1)) := by
            have := ht_pow k ht; gcongr
        _ = Mg * T ^ m * ((‖lam‖ * T ^ m) ^ k / Real.Gamma (m * (k : ℝ) + (m + 1))) := by
            rw [mul_pow, show m * ((k + 1 : ℕ) : ℝ) + 1 = m * (k : ℝ) + (m + 1) by push_cast; ring]
            ring
    have hvTerm_step : ∀ k : ℕ, ∀ t ∈ Icc 0 T,
        vTerm (k + 1) t = lam * riemannLiouvilleIntegral m 0 (vTerm k) t := fun k t ht ↦ by
      dsimp only [vTerm]
      have hscale : riemannLiouvilleIntegral m 0
          (fun s : ℝ ↦ lam ^ k * riemannLiouvilleIntegral (m * ((k + 1 : ℕ) : ℝ)) 0 g s) t =
          lam ^ k * riemannLiouvilleIntegral m 0
            (riemannLiouvilleIntegral (m * ((k + 1 : ℕ) : ℝ)) 0 g) t := by
        rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
          rw [Complex.real_smul, Complex.real_smul]; ring
      rw [hscale, rlIntegral_rlIntegral_of_bdd_aestronglyMeasurable hm0 (by positivity)
          hT_pos.le hMg hg_meas hg_bd ht,
        show m + m * ((k + 1 : ℕ) : ℝ) = m * ((k + 2 : ℕ) : ℝ) by push_cast; ring,
        pow_succ', mul_assoc]
    have hvTerm_cont : ∀ k : ℕ, ContinuousOn (vTerm k) (Icc 0 T) := fun k ↦ by
      induction k with
      | zero => simpa [vTerm] using
          continuousOn_rlIntegral_of_bdd_aestronglyMeasurable hm0 hm1 hT_pos.le hMg hg_meas hg_bd
      | succ k ih => exact (continuousOn_const.mul
          (continuousOn_riemannLiouvilleIntegral hm0 hT_pos.le ih)).congr (hvTerm_step k)
    let v_ser : ℝ → ℂ := fun t ↦ ∑' k : ℕ, vTerm k t
    have hv_ser_cont : ContinuousOn v_ser (Icc 0 T) :=
      continuousOn_tsum hvTerm_cont hB_sum fun k t ht ↦ hrl_term_bd k ht
    have hv_ser_eq_v : ∀ t ∈ Icc 0 T, v_ser t = v t := by
      intro t ht; rcases ht.1.eq_or_lt with rfl | ht_p
      · simp [v_ser, vTerm, v]
      · dsimp only [v_ser, v, vTerm, riemannLiouvilleIntegral_def]
        let Ψ : ℕ → ℝ → ℂ := fun k s ↦ ((t - s) ^ (m - 1) : ℝ) •
          (lam ^ k * ((((t - s) ^ (m * (k : ℝ)) : ℝ) : ℂ) / Real.Gamma (m * (k : ℝ) + m)) * g s)
        have hΨ_eq : ∀ k : ℕ, ∀ s ∈ Ioo 0 t,
            lam ^ k * (((t - s) ^ (m * ((k + 1 : ℕ) : ℝ) - 1) /
              Real.Gamma (m * ((k + 1 : ℕ) : ℝ))) • g s) = Ψ k s := fun k s hs ↦ by
          have hts : 0 < t - s := sub_pos.mpr hs.2
          dsimp only [Ψ]; rw [Complex.real_smul, Complex.real_smul, show (t - s) ^
            (m * ((k + 1 : ℕ) : ℝ) - 1) = (t - s) ^ (m - 1) * (t - s) ^ (m * (k : ℝ)) by
              rw [← Real.rpow_add hts]; congr 1; push_cast; ring,
            show m * ((k + 1 : ℕ) : ℝ) = m * (k : ℝ) + m by push_cast; ring]
          push_cast; ring
        have hΨ_int : ∀ k : ℕ, IntegrableOn (Ψ k) (Ioo 0 t) := fun k ↦
          IntegrableOn.congr_fun ((riemannLiouvilleIntegrable_iff.mp (integrableOn_rl_of_bdd_meas
            (by positivity : 0 < m * ((k + 1 : ℕ) : ℝ)) hMg hg_meas hg_bd
              le_rfl ht.1 ht.2).1).const_mul
            (lam ^ k)) (hΨ_eq k) measurableSet_Ioo
        have hΨ_norm_le : ∀ k : ℕ, (∫ s in Ioo 0 t, ‖Ψ k s‖) ≤ B k := fun k ↦ by
          have hαk : 0 < m * ((k + 1 : ℕ) : ℝ) := by positivity
          have hGk : 0 < Real.Gamma (m * ((k + 1 : ℕ) : ℝ)) := Real.Gamma_pos_of_pos hαk
          have h1 : (∫ s in Ioo 0 t, ‖Ψ k s‖) ≤ ∫ s in Ioo 0 t, (‖lam‖ ^ k * Mg /
              Real.Gamma (m * ((k + 1 : ℕ) : ℝ))) * (t - s) ^ (m * ((k + 1 : ℕ) : ℝ) - 1) := by
            refine setIntegral_mono_on (hΨ_int k).norm
              ((Real.integrableOn_sub_rpow_Ioo hαk t).const_mul _) measurableSet_Ioo fun s hs ↦ ?_
            rw [← hΨ_eq k s hs, norm_mul, norm_pow, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _) hGk)]
            exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (hg_bd s ⟨hs.1, hs.2.trans_le ht.2⟩)
              (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hGk.le))
              (pow_nonneg (norm_nonneg lam) k)).trans_eq (by ring)
          rw [integral_const_mul, Real.integral_sub_rpow_Ioo hαk ht.1] at h1
          have hG1_nn : 0 ≤ Real.Gamma (m * ((k + 1 : ℕ) : ℝ) + 1) :=
            (Real.Gamma_pos_of_pos (by positivity)).le
          refine h1.trans ?_
          rw [show (‖lam‖ ^ k * Mg / Real.Gamma (m * ((k + 1 : ℕ) : ℝ))) *
              (t ^ (m * ((k + 1 : ℕ) : ℝ)) / (m * ((k + 1 : ℕ) : ℝ))) =
              ‖lam‖ ^ k * Mg * t ^ (m * ((k + 1 : ℕ) : ℝ)) /
                Real.Gamma (m * ((k + 1 : ℕ) : ℝ) + 1) by
            rw [Real.Gamma_add_one hαk.ne']; field_simp [hαk.ne', hGk.ne']]
          calc ‖lam‖ ^ k * Mg * t ^ (m * ((k + 1 : ℕ) : ℝ)) /
                Real.Gamma (m * ((k + 1 : ℕ) : ℝ) + 1)
              ≤ ‖lam‖ ^ k * Mg * (T ^ m * (T ^ m) ^ k) /
                  Real.Gamma (m * ((k + 1 : ℕ) : ℝ) + 1) := by have := ht_pow k ht; gcongr
            _ = B k := by
                dsimp only [B]; rw [mul_pow,
                  show m * ((k + 1 : ℕ) : ℝ) + 1 = m * (k : ℝ) + (m + 1) by push_cast; ring]
                ring
        have htsum := hasSum_integral_of_summable_integral_norm hΨ_int
          (Summable.of_nonneg_of_le
            (fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _)
            hΨ_norm_le hB_sum)
        have hterm_val : ∀ k : ℕ, (∫ s in Ioo 0 t, Ψ k s) = lam ^ k * ∫ s in Ioo 0 t,
            ((t - s) ^ (m * ((k + 1 : ℕ) : ℝ) - 1) / Real.Gamma (m * ((k + 1 : ℕ) : ℝ))) • g s :=
          fun k ↦ by rw [← setIntegral_congr_fun measurableSet_Ioo (hΨ_eq k), integral_const_mul]
        rw [funext hterm_val] at htsum; rw [htsum.tsum_eq]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        dsimp only [Ψ]
        have hterm : ∀ k : ℕ, lam ^ k * ((((t - s) ^ (m * (k : ℝ)) : ℝ) : ℂ) /
              (Real.Gamma (m * (k : ℝ) + m) : ℝ)) =
            (lam * ((t - s) ^ m : ℝ)) ^ k / Complex.Gamma ((m : ℂ) * (k : ℂ) + (m : ℂ)) :=
          fun k ↦ by
            rw [← Complex.Gamma_ofReal, show ((m * (k : ℝ) + m : ℝ) : ℂ) =
              (m : ℂ) * (k : ℂ) + (m : ℂ) by push_cast; ring, mul_pow, ← Complex.ofReal_pow,
              ← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hs.2).le]
            ring
        simp_rw [Complex.real_smul, ← mul_assoc, mul_assoc (((t - s) ^ (m - 1) : ℝ) : ℂ), hterm]
        rw [tsum_mul_left, tsum_mul_right, ← Complex.mittagLeffler_def]
    have hv_ser_vol : ∀ t ∈ Icc 0 T,
        v_ser t = riemannLiouvilleIntegral m 0 (fun s ↦ lam * v_ser s + g s) t := by
      intro t ht
      have hlv_int : RiemannLiouvilleIntegrable m 0 (fun s ↦ lam * v_ser s) t :=
        ContinuousOn.riemannLiouvilleIntegrable hm0
          ((continuousOn_const.mul hv_ser_cont).mono (Icc_subset_Icc_right ht.2))
      have hg_int := (integrableOn_rl_of_bdd_meas hm0 hMg hg_meas hg_bd le_rfl ht.1 ht.2).1
      change v_ser t = riemannLiouvilleIntegral m 0 ((fun s ↦ lam * v_ser s) + g) t
      rw [riemannLiouvilleIntegral_add hlv_int hg_int]
      have hrl_lv : riemannLiouvilleIntegral m 0 (fun s ↦ lam * v_ser s) t =
          ∑' k : ℕ, vTerm (k + 1) t := by
        rw [riemannLiouvilleIntegral_def]
        let G : ℕ → ℝ → ℂ := fun k s ↦ ((t - s) ^ (m - 1) / Real.Gamma m) • (lam * vTerm k s)
        have hGm : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm0
        have hG_int : ∀ k : ℕ, IntegrableOn (G k) (Ioo 0 t) := fun k ↦
          riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hm0
            ((continuousOn_const.mul (hvTerm_cont k)).mono (Icc_subset_Icc_right ht.2)))
        rcases ht.1.eq_or_lt with rfl | _
        · simp [vTerm]
        · have hker_i := (Real.integrableOn_sub_rpow_Ioo hm0 t).div_const (Real.Gamma m)
          let C₀ : ℝ := ∫ s in Ioo 0 t, (t - s) ^ (m - 1) / Real.Gamma m
          have hG_norm_sum : Summable fun k : ℕ ↦ ∫ s in Ioo 0 t, ‖G k s‖ := by
            refine Summable.of_nonneg_of_le
              (fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _)
              (fun k ↦ ?_) ((hB_sum.mul_left ‖lam‖).mul_left C₀)
            refine (setIntegral_mono_on (hG_int k).norm (hker_i.mul_const _) measurableSet_Ioo
              fun s hs ↦ ?_).trans_eq (integral_mul_const _ _)
            dsimp only [G]; rw [norm_smul, norm_mul, Real.norm_eq_abs, abs_div,
              abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hGm]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (hrl_term_bd k ⟨hs.1.le, hs.2.le.trans ht.2⟩) (norm_nonneg lam))
              (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hGm.le)
          have htsum := hasSum_integral_of_summable_integral_norm hG_int hG_norm_sum
          have hG_val : ∀ k : ℕ, (∫ s in Ioo 0 t, G k s) = vTerm (k + 1) t := fun k ↦ by
            have h1 : (∫ s in Ioo 0 t, G k s) = lam * riemannLiouvilleIntegral m 0 (vTerm k) t := by
              rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
              exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
                dsimp only [G]; rw [Complex.real_smul, Complex.real_smul]; ring
            rw [h1, ← hvTerm_step k t ht]
          have hv1_sum : HasSum (fun k : ℕ ↦ vTerm (k + 1) t) (∑' k : ℕ, vTerm (k + 1) t) :=
            ((Summable.of_norm_bounded hB_sum fun k ↦ hrl_term_bd k ht).comp_injective
              (add_left_injective 1)).hasSum
          rw [funext hG_val] at htsum; rw [hv1_sum.unique htsum]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          dsimp only [G, v_ser]; simp_rw [Complex.real_smul, ← mul_assoc]; rw [← tsum_mul_left]
      rw [hrl_lv, show riemannLiouvilleIntegral m 0 g t = vTerm 0 t by simp [vTerm], add_comm]
      exact (Summable.of_norm_bounded hB_sum fun k ↦ hrl_term_bd k ht).tsum_eq_zero_add
    let Δ : ℝ → ℂ := fun t ↦ z t - z_hom t - v_ser t
    have hΔ_cont : ContinuousOn Δ (Icc 0 T) := (hz_cont.sub hzhom_cont).sub hv_ser_cont
    have hΔ_vol : ∀ t ∈ Icc 0 T, Δ t = riemannLiouvilleIntegral m 0 (fun s ↦ lam * Δ s) t := by
      intro t ht
      have h1 : RiemannLiouvilleIntegrable m 0 (fun s ↦ lam * z s) t :=
        ContinuousOn.riemannLiouvilleIntegrable hm0
          (((continuousOn_const (c := lam)).mul hz_cont).mono (Icc_subset_Icc_right ht.2))
      have h2 : RiemannLiouvilleIntegrable m 0 (fun s ↦ lam * z_hom s) t :=
        ContinuousOn.riemannLiouvilleIntegrable hm0
          (((continuousOn_const (c := lam)).mul hzhom_cont).mono (Icc_subset_Icc_right ht.2))
      have h3 : RiemannLiouvilleIntegrable m 0 (fun s ↦ lam * v_ser s) t :=
        ContinuousOn.riemannLiouvilleIntegrable hm0
          (((continuousOn_const (c := lam)).mul hv_ser_cont).mono (Icc_subset_Icc_right ht.2))
      have hg_int := (integrableOn_rl_of_bdd_meas hm0 hMg hg_meas hg_bd le_rfl ht.1 ht.2).1
      have hz_eq := hz_vol t ht
      change z t = z 0 + riemannLiouvilleIntegral m 0 ((fun s ↦ lam * z s) + g) t at hz_eq
      rw [riemannLiouvilleIntegral_add h1 hg_int] at hz_eq
      have hv_eq := hv_ser_vol t ht
      change v_ser t = riemannLiouvilleIntegral m 0 ((fun s ↦ lam * v_ser s) + g) t at hv_eq
      rw [riemannLiouvilleIntegral_add h3 hg_int] at hv_eq
      have hΔ_fun : (fun s ↦ lam * Δ s) =
          (fun s ↦ lam * z s) - (fun s ↦ lam * z_hom s) - (fun s ↦ lam * v_ser s) := by
        ext s; dsimp [Δ]; ring
      rw [hΔ_fun, riemannLiouvilleIntegral_sub (h1.sub h2) h3, riemannLiouvilleIntegral_sub h1 h2]
      dsimp only [Δ]; linear_combination hz_eq - hzhom_vol t ht - hv_eq
    have hGm : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm0
    have hgron := MeasureTheory.fractional_gronwall_Icc_of_intervalIntegrable
      (β := m) (b := T) (a := fun _ ↦ (0 : ℝ)) (u := fun r ↦ ‖Δ r‖)
      (g := fun _ ↦ ‖lam‖ / Real.Gamma m) hm0
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ norm_nonneg _) intervalIntegrable_const
      (hΔ_cont.norm.intervalIntegrable_of_Icc hT_pos.le) (fun _ _ ↦ by positivity) monotoneOn_const
      (by have h0 := hΔ_vol 0 (left_mem_Icc.mpr hT_pos.le); rw [riemannLiouvilleIntegral_same] at h0
          simp [h0])
      (fun r hr ↦ by
        rw [zero_add, hΔ_vol r (Ioc_subset_Icc_self hr), riemannLiouvilleIntegral_def,
          intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo]
        have h_rl : IntegrableOn
            (fun s ↦ ((r - s) ^ (m - 1) / Real.Gamma m) • (lam * Δ s)) (Ioo 0 r) :=
          riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hm0
            ((continuousOn_const (c := lam)).mul (hΔ_cont.mono (Icc_subset_Icc_right hr.2))))
        have hi_on : IntegrableOn (fun s ↦ (r - s) ^ (m - 1) / Real.Gamma m * ‖lam * Δ s‖)
            (Ioo 0 r) :=
          IntegrableOn.congr_fun h_rl.norm (fun s hs ↦ by
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _) hGm)])
            measurableSet_Ioo
        calc ‖∫ s in Ioo 0 r, ((r - s) ^ (m - 1) / Real.Gamma m) • (lam * Δ s)‖
            ≤ ∫ s in Ioo 0 r, ((r - s) ^ (m - 1) / Real.Gamma m) * ‖lam * Δ s‖ := by
              refine norm_integral_le_of_norm_le hi_on ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              rw [norm_smul, Real.norm_eq_abs,
                abs_of_pos (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _) hGm)]
          _ = (‖lam‖ / Real.Gamma m) * ∫ s in Ioo 0 r, (r - s) ^ (m - 1) * ‖Δ s‖ := by
              rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_
              rw [norm_mul]; ring)
      (right_mem_Icc.mpr hT_pos.le) (fun _ _ ↦ by simp)
    simp only [mul_zero, intervalIntegral.integral_zero, add_zero] at hgron
    have hΔT : Δ T = 0 := norm_le_zero_iff.mp hgron
    have hT_mem : T ∈ Icc 0 T := right_mem_Icc.mpr hT_pos.le
    dsimp only [Δ] at hΔT; rw [sub_eq_zero, sub_eq_iff_eq_add] at hΔT
    rw [hΔT, hv_ser_eq_v T hT_mem, add_comm]


end

end PaperLib.ODE
