module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Separation.Regular
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Continuous-Time Quasi-Fejér Convergence, Omega-Limit Geometry, and Power-Law Decay

Continuous-time quasi-Fejér monotonicity and convergence lemmas on `[t₀, ∞)`, continuous-curve
ω-limit set geometry, and the sublinear / linear / superlinear scalar power-law differential
inequality decay trichotomy for locally absolutely continuous functions.

## Main declarations

* Quasi-Fejér convergence: `ODE.antitoneOn_sub_intervalIntegral_posPart_of_ae_deriv_le`,
  `ODE.exists_tendsto_of_ae_deriv_le_integrableOn`, `ODE.tendsto_zero_of_memLp_ae_deriv_le_memLp`.
* Omega-limit geometry: `ODE.omegaLimitSet`, `ODE.isClosed_omegaLimitSet`,
  `ODE.mem_omegaLimitSet_iff_exists_seq`, `ODE.mem_omegaLimitSet_iff_exists_seq_ge`,
  `ODE.nonempty_omegaLimitSet_of_isBounded`, `ODE.isCompact_omegaLimitSet_of_isBounded`,
  `ODE.tendsto_infDist_omegaLimitSet_zero_of_isBounded`,
  `ODE.isConnected_omegaLimitSet_of_isBounded`.
* Power-law decay trichotomy: `ODE.antitoneOn_of_ae_deriv_le_neg_mul_rpow`,
  `ODE.eq_zero_of_eq_zero_of_ae_deriv_le_neg_mul_rpow`,
  `ODE.eq_zero_of_ge_of_ae_deriv_le_neg_mul_rpow_lt_one`,
  `ODE.exists_eq_zero_of_ae_deriv_le_neg_mul_rpow_lt_one`,
  `ODE.le_mul_exp_of_ae_deriv_le_neg_mul`, `ODE.le_rpow_of_ae_deriv_le_neg_mul_rpow_gt_one`,
  `ODE.exists_polynomial_bound_of_ae_deriv_le_neg_mul_rpow_gt_one`,
  `ODE.neg_inv_lojasiewicz_exponent_sub_one`.
* Witnesses: `ODE.quasiFejer_integrable_active_witness`, `ODE.quasiFejer_memLp_active_witness`,
  `ODE.omegaLimitSet_exp_neg_eq_singleton`, `ODE.omegaLimitSet_sin_nontrivial`,
  `ODE.powerLaw_sublinear_sharp_witness`, `ODE.powerLaw_linear_sharp_witness`,
  `ODE.powerLaw_superlinear_sharp_witness`, `ODE.not_tendsto_sin_of_deriv_le_one`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace ODE

private lemma ac_of_hasDerivAt {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hcont : Continuous f') (a b : ℝ) : AbsolutelyContinuousOnInterval f a b :=
  ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
    (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn
    countable_empty (fun t _ ↦ hd t) (hcont.intervalIntegrable a b)

/-! ### 1. Continuous-Time Quasi-Fejér Convergence Lemmas -/

section QuasiFejer

private lemma intervalIntegrable_posPart_of_locallyIntegrableOn {G : ℝ → ℝ} {t₀ a b : ℝ}
    (hG : LocallyIntegrableOn G (Ici t₀)) (ha : t₀ ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ max (G s) 0) volume a b := by
  have hsub : Icc a b ⊆ Ici t₀ := fun _ hs ↦ ha.trans hs.1
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    ((hG.integrableOn_compact_subset hsub isCompact_Icc).sup
      (integrableOn_const (hs := measure_Icc_lt_top.ne)))

private lemma exists_tendsto_of_antitoneOn_bddBelow {H : ℝ → ℝ} {t₀ : ℝ}
    (hH : AntitoneOn H (Ici t₀)) (hbdd : BddBelow (H '' Ici t₀)) :
    ∃ L : ℝ, Tendsto H atTop (𝓝 L) := by
  have hne : (H '' Ici t₀).Nonempty := ⟨H t₀, t₀, le_rfl, rfl⟩
  refine ⟨sInf (H '' Ici t₀), tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · exact (eventually_ge_atTop t₀).mono fun t ht ↦ ha.trans_le (csInf_le hbdd ⟨t, ht, rfl⟩)
  · obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hb
    exact (eventually_ge_atTop t₁).mono fun t ht ↦ (hH ht₁ (ht₁.trans ht) ht).trans_lt hlt

/-- **Continuous-time quasi-Fejér monotonicity.** If `F` is locally absolutely continuous on
`[t₀, ∞)`, `G` is locally integrable on `[t₀, ∞)`, and `deriv F t ≤ G t` a.e. on `[t₀, ∞)`, then
`t ↦ F t - ∫ s in t₀..t, max (G s) 0` is antitone on `[t₀, ∞)`. -/
theorem antitoneOn_sub_intervalIntegral_posPart_of_ae_deriv_le {F G : ℝ → ℝ} {t₀ : ℝ}
    (hF : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval F a b)
    (hG : LocallyIntegrableOn G (Ici t₀))
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici t₀), deriv F t ≤ G t) :
    AntitoneOn (fun t ↦ F t - ∫ s in t₀..t, max (G s) 0) (Ici t₀) := by
  intro a ha b _ hab
  have hFac := hF a b ha hab
  have hI₁ := intervalIntegrable_posPart_of_locallyIntegrableOn hG le_rfl ha
  have hI₂ := intervalIntegrable_posPart_of_locallyIntegrableOn hG ha hab
  have hae : ∀ᵐ s ∂volume.restrict (Icc a b), deriv F s ≤ max (G s) 0 :=
    (ae_restrict_of_ae_restrict_of_subset (s := Icc a b) (fun _ hs ↦ ha.trans hs.1) hderiv).mono
      fun _ hs ↦ hs.trans (le_max_left _ _)
  have hmono := intervalIntegral.integral_mono_ae_restrict hab hFac.intervalIntegrable_deriv hI₂ hae
  linarith [hFac.integral_deriv_eq_sub, intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂]

/-- **Continuous-time integrable quasi-Fejér convergence.** If `F` is locally absolutely continuous
and bounded below on `[t₀, ∞)`, `G` is integrable on `[t₀, ∞)`, and `deriv F t ≤ G t` a.e. on
`[t₀, ∞)`, then `F t` converges to a finite real limit as `t → ∞`. -/
theorem exists_tendsto_of_ae_deriv_le_integrableOn {F G : ℝ → ℝ} {t₀ : ℝ}
    (hF : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval F a b)
    (hF_bdd : BddBelow (F '' Ici t₀)) (hG : IntegrableOn G (Ici t₀))
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici t₀), deriv F t ≤ G t) :
    ∃ L : ℝ, Tendsto F atTop (𝓝 L) := by
  have hGpos : IntegrableOn (fun s ↦ max (G s) 0) (Ici t₀) :=
    hG.norm.mono' (hG.aestronglyMeasurable.sup aestronglyMeasurable_const)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _))
  obtain ⟨m, hm⟩ := hF_bdd
  have hH_bdd : BddBelow ((fun t ↦ F t - ∫ s in t₀..t, max (G s) 0) '' Ici t₀) := by
    refine ⟨m - ∫ s in Ici t₀, max (G s) 0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hint_le : ∫ s in t₀..t, max (G s) 0 ≤ ∫ s in Ici t₀, max (G s) 0 := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_mono_set hGpos (Eventually.of_forall fun _ ↦ le_max_right _ _)
        (Eventually.of_forall fun _ hs ↦ hs.1.le)
    linarith [hm ⟨t, ht, rfl⟩]
  obtain ⟨L_H, hL_H⟩ := exists_tendsto_of_antitoneOn_bddBelow
    (antitoneOn_sub_intervalIntegral_posPart_of_ae_deriv_le hF hG.locallyIntegrableOn hderiv) hH_bdd
  have hI_lim : Tendsto (fun t ↦ ∫ s in t₀..t, max (G s) 0) atTop
      (𝓝 (∫ s in Ioi t₀, max (G s) 0)) :=
    intervalIntegral_tendsto_integral_Ioi t₀ (hGpos.mono_set Ioi_subset_Ici_self) tendsto_id
  exact ⟨L_H + ∫ s in Ioi t₀, max (G s) 0, by simpa only [sub_add_cancel] using hL_H.add hI_lim⟩

private lemma lintegral_enorm_rpow_lt_top_of_memLp {F : ℝ → ℝ} {t₀ : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hFp : MemLp F p (volume.restrict (Ici t₀))) :
    (∫⁻ x in Ici t₀, ‖F x‖ₑ ^ p.toReal) < ⊤ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hlt := hFp.eLpNorm_lt_top
  rw [eLpNorm_eq_eLpNorm' hp0 hp_top hFp.aestronglyMeasurable, eLpNorm'] at hlt
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr (ENNReal.toReal_pos hp0 hp_top))] at hlt
  exact lt_irrefl ⊤ hlt

private lemma one_sub_inv_toReal_pos {r : ℝ≥0∞} (hr : 1 < r) : 0 < 1 - 1 / r.toReal := by
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · simp
  · have hr1 : 1 < r.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hr_top).mpr hr
    linarith [(div_lt_one (zero_lt_one.trans hr1)).mpr hr1]

private lemma sub_le_eLpNorm_mul_rpow_of_ae_deriv_le {F G : ℝ → ℝ} {t₀ s t : ℝ} {r : ℝ≥0∞}
    (hr : 1 < r) (hs : t₀ ≤ s) (hst : s ≤ t) (hF : AbsolutelyContinuousOnInterval F s t)
    (hGr : MemLp G r (volume.restrict (Ici t₀)))
    (hderiv : ∀ᵐ u ∂volume.restrict (Ici t₀), deriv F u ≤ G u) :
    F t - F s ≤ (eLpNorm G r (volume.restrict (Ici t₀))).toReal * (t - s) ^ (1 - 1 / r.toReal) := by
  set θ : ℝ := 1 - 1 / r.toReal
  have hsub_Icc : Icc s t ⊆ Ici t₀ := fun _ hu ↦ hs.trans hu.1
  have hsub : Ioc s t ⊆ Ici t₀ := Ioc_subset_Icc_self.trans hsub_Icc
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Ioc s t)) :=
    hGr.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hnorm_le : eLpNorm G 1 (volume.restrict (Ioc s t)) ≤
      eLpNorm G r (volume.restrict (Ici t₀)) * ENNReal.ofReal (t - s) ^ θ := by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr.le hG_meas
    have h2 : eLpNorm G r (volume.restrict (Ioc s t)) ≤ eLpNorm G r (volume.restrict (Ici t₀)) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
    rw [show (volume.restrict (Ioc s t)) univ = ENNReal.ofReal (t - s) by simp [Real.volume_Ioc]]
      at h1
    simpa [θ] using h1.trans (mul_le_mul_left h2 _)
  have hrhs_lt : eLpNorm G r (volume.restrict (Ici t₀)) * ENNReal.ofReal (t - s) ^ θ < ⊤ :=
    ENNReal.mul_lt_top hGr.eLpNorm_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (one_sub_inv_toReal_pos hr).le ENNReal.ofReal_ne_top)
  calc F t - F s = ∫ u in s..t, deriv F u := hF.integral_deriv_eq_sub.symm
    _ ≤ ∫ u in s..t, G u := intervalIntegral.integral_mono_ae_restrict hst
        hF.intervalIntegrable_deriv ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
          (memLp_one_iff_integrable.mp
            ((memLp_iff_eLpNorm_of_pos one_pos).mpr (hnorm_le.trans_lt hrhs_lt))))
        (ae_restrict_of_ae_restrict_of_subset hsub_Icc hderiv)
    _ ≤ (eLpNorm G 1 (volume.restrict (Ioc s t))).toReal := by
        rw [intervalIntegral.integral_of_le hst, eLpNorm_one_eq_lintegral_eNorm hG_meas,
          ← integral_norm_eq_lintegral_eNorm hG_meas]
        exact (Real.le_norm_self _).trans (norm_integral_le_integral_norm _)
    _ ≤ (eLpNorm G r (volume.restrict (Ici t₀))).toReal * (t - s) ^ θ := by
        refine (ENNReal.toReal_mono hrhs_lt.ne hnorm_le).trans_eq ?_
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]

/-- **Continuous-time `Lᵖ`–`Lʳ` quasi-Fejér convergence to zero.** Let `1 ≤ p < ∞` and `1 ≤ r ≤ ∞`.
If `F` is nonnegative and locally absolutely continuous on `[t₀, ∞)`, `F ∈ Lᵖ([t₀, ∞))`,
`G ∈ Lʳ([t₀, ∞))`, and `deriv F t ≤ G t` a.e. on `[t₀, ∞)`, then `F t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_memLp_ae_deriv_le_memLp {F G : ℝ → ℝ} {t₀ : ℝ} {p r : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hr : 1 ≤ r)
    (hF : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval F a b)
    (hF_nonneg : ∀ t ≥ t₀, 0 ≤ F t) (hFp : MemLp F p (volume.restrict (Ici t₀)))
    (hGr : MemLp G r (volume.restrict (Ici t₀)))
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici t₀), deriv F t ≤ G t) :
    Tendsto F atTop (𝓝 0) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  rcases hr.eq_or_lt with rfl | hr_gt
  · have hF_bdd : BddBelow (F '' Ici t₀) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hF_nonneg t ht⟩
    obtain ⟨L, hL⟩ := exists_tendsto_of_ae_deriv_le_integrableOn hF hF_bdd
      (memLp_one_iff_integrable.mp hGr) hderiv
    suffices L = 0 by rwa [this] at hL
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne
      (ge_of_tendsto hL ((eventually_ge_atTop t₀).mono hF_nonneg)) (Ne.symm hne)
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hL.eventually (Ioi_mem_nhds (half_lt_self hL_pos)))
    have hsub : Ici (max t₀ T) ⊆ Ici t₀ := Ici_subset_Ici.mpr (le_max_left _ _)
    have hc_ne : ENNReal.ofReal (L / 2) ^ p.toReal ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (half_pos hL_pos)) ENNReal.ofReal_ne_top).ne'
    exact (lintegral_enorm_rpow_lt_top_of_memLp hp hp_top hFp).ne <| top_unique <| calc
      ⊤ = ∫⁻ _ in Ici (max t₀ T), ENNReal.ofReal (L / 2) ^ p.toReal := by
        rw [setLIntegral_const, Real.volume_Ici, ENNReal.mul_top hc_ne]
      _ ≤ ∫⁻ x in Ici (max t₀ T), ‖F x‖ₑ ^ p.toReal := lintegral_mono_ae <|
          (ae_restrict_mem measurableSet_Ici).mono fun x hx ↦ by
            rw [Real.eNorm_eq_ofReal (hF_nonneg x (hsub hx))]
            exact ENNReal.rpow_le_rpow
              (ENNReal.ofReal_le_ofReal (hT x ((le_max_right _ _).trans hx)).le) hp_pos.le
      _ ≤ ∫⁻ x in Ici t₀, ‖F x‖ₑ ^ p.toReal := lintegral_mono_set hsub
  · set θ : ℝ := 1 - 1 / r.toReal
    have hθ_pos : 0 < θ := one_sub_inv_toReal_pos hr_gt
    set M : ℝ := (eLpNorm G r (volume.restrict (Ici t₀))).toReal
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hfreq' : ∀ T : ℝ, ∃ t ≥ T, ε ≤ F t := fun T ↦ by
      obtain ⟨t, ht, hd⟩ := hfreq (max T t₀)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hF_nonneg t ((le_max_right _ _).trans ht))] at hd
      exact ⟨t, (le_max_left _ _).trans ht, hd⟩
    set δ : ℝ := (ε / (2 * (M + 1))) ^ (1 / θ)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (by linarith)) _
    have hMδ : M * δ ^ θ ≤ ε / 2 := by
      have hM1 : 0 < M + 1 := by linarith
      have hbase : 0 ≤ ε / (2 * (M + 1)) := div_nonneg hε.le (by linarith)
      rw [show δ ^ θ = ε / (2 * (M + 1)) by
        rw [← Real.rpow_mul hbase, one_div_mul_cancel hθ_pos.ne', Real.rpow_one]]
      exact (mul_le_mul_of_nonneg_right (show M ≤ M + 1 by linarith) hbase).trans_eq
        (by field_simp)
    choose next hnext_ge hnext_val using hfreq'
    let seq : ℕ → ℝ := Nat.rec (next (t₀ + δ)) (fun _ prev ↦ next (prev + δ))
    have hseq_val : ∀ k, ε ≤ F (seq k) := fun k ↦ by cases k <;> exact hnext_val _
    have hseq_step : ∀ k, seq k + δ ≤ seq (k + 1) := fun k ↦ hnext_ge (seq k + δ)
    have hseq_ge : ∀ k, t₀ + δ ≤ seq k := fun k ↦ by
      induction k with | zero => exact hnext_ge _ | succ k ih => linarith [hseq_step k]
    have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun k ↦ by linarith [hseq_step k]
    let J : ℕ → Set ℝ := fun k ↦ Ioc (seq k - δ) (seq k)
    have hJ_sub : ∀ k, J k ⊆ Ici t₀ := fun k s hs ↦ show t₀ ≤ s by linarith [hseq_ge k, hs.1]
    have hJ_disj : Pairwise (Function.onFun Disjoint J) := fun i j hij ↦ by
      wlog hlt : i < j generalizing i j
      · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      exact Set.disjoint_left.mpr fun s hsi hsj ↦ by
        linarith [hseq_mono.monotone (Nat.succ_le_of_lt hlt), hseq_step i, hsi.2, hsj.1]
    have hc_ne : ENNReal.ofReal (ε / 2) ^ p.toReal * ENNReal.ofReal δ ≠ 0 := mul_ne_zero
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (half_pos hε)) ENNReal.ofReal_ne_top).ne'
      (ENNReal.ofReal_pos.mpr hδ_pos).ne'
    have hJ_lb : ∀ k, ENNReal.ofReal (ε / 2) ^ p.toReal * ENNReal.ofReal δ ≤
        ∫⁻ s in J k, ‖F s‖ₑ ^ p.toReal := fun k ↦ calc
      ENNReal.ofReal (ε / 2) ^ p.toReal * ENNReal.ofReal δ
        = ∫⁻ _ in J k, ENNReal.ofReal (ε / 2) ^ p.toReal := by
            rw [setLIntegral_const, show volume (J k) = ENNReal.ofReal δ by
              simp [J, Real.volume_Ioc]]
      _ ≤ ∫⁻ s in J k, ‖F s‖ₑ ^ p.toReal := lintegral_mono_ae <|
            (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
              have h1 := sub_le_eLpNorm_mul_rpow_of_ae_deriv_le hr_gt (hJ_sub k hs) hs.2
                (hF s (seq k) (hJ_sub k hs) hs.2) hGr hderiv
              have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hs.2)
                (show seq k - s ≤ δ by linarith [hs.1]) hθ_pos.le) hM_nn
              rw [Real.eNorm_eq_ofReal (hF_nonneg s (hJ_sub k hs))]
              exact ENNReal.rpow_le_rpow
                (ENNReal.ofReal_le_ofReal (show ε / 2 ≤ F s by linarith [hseq_val k])) hp_pos.le
    exact (lintegral_enorm_rpow_lt_top_of_memLp hp hp_top hFp).ne <| top_unique <| calc
      ⊤ = ∑' _ : ℕ, ENNReal.ofReal (ε / 2) ^ p.toReal * ENNReal.ofReal δ :=
        (ENNReal.tsum_const_eq_top_of_ne_zero hc_ne).symm
      _ ≤ ∑' k : ℕ, ∫⁻ s in J k, ‖F s‖ₑ ^ p.toReal := tsum_le_tsum hJ_lb
      _ = ∫⁻ s in ⋃ k, J k, ‖F s‖ₑ ^ p.toReal :=
        (lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hJ_disj _).symm
      _ ≤ ∫⁻ s in Ici t₀, ‖F s‖ₑ ^ p.toReal := lintegral_mono_set (iUnion_subset hJ_sub)

end QuasiFejer

/-! ### 2. Continuous-Curve ω-Limit Set Geometry -/

section OmegaLimitSet

/-- The ω-limit set of a continuous-time curve `γ : ℝ → X` in a topological space `X`. -/
def omegaLimitSet {X : Type*} [TopologicalSpace X] (γ : ℝ → X) : Set X :=
  {x | MapClusterPt x atTop γ}

/-- Defining formula for `ODE.omegaLimitSet`. -/
theorem omegaLimitSet_def {X : Type*} [TopologicalSpace X] (γ : ℝ → X) :
    omegaLimitSet γ = {x | MapClusterPt x atTop γ} := rfl

/-- Membership characterization for `ODE.omegaLimitSet`. -/
@[simp, grind =]
theorem mem_omegaLimitSet_iff {X : Type*} [TopologicalSpace X] {γ : ℝ → X} {x : X} :
    x ∈ omegaLimitSet γ ↔ MapClusterPt x atTop γ := Iff.rfl

/-- Characterization of `ODE.omegaLimitSet` as the decreasing intersection of tail closures. -/
theorem omegaLimitSet_eq_iInter_closure {X : Type*} [TopologicalSpace X] (γ : ℝ → X) :
    omegaLimitSet γ = ⋂ t : ℝ, closure (γ '' Ici t) := by
  ext x
  rw [mem_omegaLimitSet_iff, mem_iInter]
  simp only [MapClusterPt, clusterPt_iff_nonempty, mem_closure_iff_nhds]
  refine ⟨fun hx t U hU ↦
    hx hU (Filter.mem_map.2 (eventually_atTop.2 ⟨t, fun s hs ↦ ⟨s, hs, rfl⟩⟩)),
    fun hx U hU V hV ↦ ?_⟩
  obtain ⟨t, ht⟩ := eventually_atTop.1 (Filter.mem_map.1 hV)
  obtain ⟨_, hyU, s, hs, rfl⟩ := hx t U hU
  exact ⟨γ s, hyU, ht s hs⟩

/-- The ω-limit set of any curve `γ : ℝ → X` in a topological space `X` is closed. -/
theorem isClosed_omegaLimitSet {X : Type*} [TopologicalSpace X] (γ : ℝ → X) :
    IsClosed (omegaLimitSet γ) :=
  (omegaLimitSet_eq_iInter_closure γ).symm ▸ isClosed_iInter fun _ ↦ isClosed_closure

/-- If `γ t → x` as `t → ∞`, then `x ∈ ODE.omegaLimitSet γ`. -/
theorem mem_omegaLimitSet_of_tendsto {X : Type*} [TopologicalSpace X] {γ : ℝ → X} {x : X}
    (h : Tendsto γ atTop (𝓝 x)) : x ∈ omegaLimitSet γ := h.mapClusterPt

/-- In a Hausdorff space, if `γ t → x` as `t → ∞`, then `ODE.omegaLimitSet γ = {x}`. -/
theorem omegaLimitSet_eq_singleton_of_tendsto {X : Type*} [TopologicalSpace X] [T2Space X]
    {γ : ℝ → X} {x : X} (h : Tendsto γ atTop (𝓝 x)) : omegaLimitSet γ = {x} := by
  ext y
  rw [mem_omegaLimitSet_iff, mem_singleton_iff]
  exact ⟨fun hy ↦ eq_of_nhds_neBot (ClusterPt.mono hy h).neBot, fun hy ↦ hy ▸ h.mapClusterPt⟩

/-- In a first-countable space, `x ∈ ODE.omegaLimitSet γ` iff there exists a sequence of times
`t k ≥ t₀` with `t k → ∞` and `γ (t k) → x`. -/
theorem mem_omegaLimitSet_iff_exists_seq_ge {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {γ : ℝ → X} {x : X} (t₀ : ℝ) :
    x ∈ omegaLimitSet γ ↔
      ∃ t : ℕ → ℝ, (∀ k, t₀ ≤ t k) ∧ Tendsto t atTop atTop ∧ Tendsto (γ ∘ t) atTop (𝓝 x) := by
  refine ⟨fun hx ↦ ?_, fun ⟨_, _, ht, hlim⟩ ↦ hlim.mapClusterPt.of_comp ht⟩
  obtain ⟨U, hU⟩ := exists_antitone_basis (𝓝 x)
  have hex : ∀ k : ℕ, ∃ s : ℝ, max t₀ (k : ℝ) ≤ s ∧ γ s ∈ U k := fun k ↦ by
    have hmem : x ∈ closure (γ '' Ici (max t₀ (k : ℝ))) := by
      rw [omegaLimitSet_eq_iInter_closure] at hx; exact mem_iInter.mp hx _
    obtain ⟨_, hyU, s, hs, rfl⟩ := mem_closure_iff_nhds.mp hmem (U k) (hU.mem k)
    exact ⟨s, hs, hyU⟩
  choose t ht_ge ht_mem using hex
  refine ⟨t, fun k ↦ (le_max_left _ _).trans (ht_ge k),
    tendsto_atTop_mono (fun k : ℕ ↦ (le_max_right t₀ (k : ℝ)).trans (ht_ge k))
      tendsto_natCast_atTop_atTop, ?_⟩
  rw [hU.tendsto_right_iff]
  exact fun k _ ↦ (eventually_ge_atTop k).mono fun n hn ↦ hU.antitone hn (ht_mem n)

/-- In a first-countable space, `x ∈ ODE.omegaLimitSet γ` iff there exists `t : ℕ → ℝ` with
`t k → ∞` and `γ (t k) → x`. -/
theorem mem_omegaLimitSet_iff_exists_seq {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {γ : ℝ → X} {x : X} :
    x ∈ omegaLimitSet γ ↔
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (γ ∘ t) atTop (𝓝 x) := by
  rw [mem_omegaLimitSet_iff_exists_seq_ge 0]
  refine ⟨fun ⟨t, _, ht, hlim⟩ ↦ ⟨t, ht, hlim⟩, fun ⟨t, ht, hlim⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (0 : ℝ)))
  exact ⟨fun k ↦ t (k + N), fun k ↦ hN (k + N) (Nat.le_add_left N k),
    ht.comp (tendsto_add_atTop_nat N), hlim.comp (tendsto_add_atTop_nat N)⟩

private lemma exists_subseq_tendsto_omegaLimitSet {X : Type*} [MetricSpace X] [ProperSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hbdd : Bornology.IsBounded (γ '' Ici t₀))
    {P : ℝ → Prop} (hP : ∀ T ≥ t₀, ∃ t ≥ T, P t) :
    ∃ x ∈ omegaLimitSet γ, ∃ t : ℕ → ℝ, (∀ k, P (t k)) ∧ Tendsto (γ ∘ t) atTop (𝓝 x) := by
  choose t ht_ge htP using fun k : ℕ ↦ hP (max t₀ (k : ℝ)) (le_max_left _ _)
  obtain ⟨x, _, σ, hσ, hlim⟩ := hbdd.isCompact_closure.tendsto_subseq (x := γ ∘ t) fun k ↦
    subset_closure ⟨t k, (le_max_left _ _).trans (ht_ge k), rfl⟩
  have ht_lim : Tendsto (t ∘ σ) atTop atTop :=
    (tendsto_atTop_mono (fun k : ℕ ↦ (le_max_right t₀ (k : ℝ)).trans (ht_ge k))
      tendsto_natCast_atTop_atTop).comp hσ.tendsto_atTop
  exact ⟨x, (mem_omegaLimitSet_iff_exists_seq).2 ⟨t ∘ σ, ht_lim, hlim⟩,
    t ∘ σ, fun k ↦ htP (σ k), hlim⟩

/-- For a curve `γ` bounded on `[t₀, ∞)` in a proper metric space, `ODE.omegaLimitSet γ` is
nonempty. -/
theorem nonempty_omegaLimitSet_of_isBounded {X : Type*} [MetricSpace X] [ProperSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hbdd : Bornology.IsBounded (γ '' Ici t₀)) :
    (omegaLimitSet γ).Nonempty := by
  obtain ⟨x, hx, _⟩ := exists_subseq_tendsto_omegaLimitSet hbdd (P := fun _ ↦ True)
    fun T _ ↦ ⟨T, le_rfl, trivial⟩
  exact ⟨x, hx⟩

/-- For a curve `γ` bounded on `[t₀, ∞)` in a proper metric space, `ODE.omegaLimitSet γ` is
compact. -/
theorem isCompact_omegaLimitSet_of_isBounded {X : Type*} [MetricSpace X] [ProperSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hbdd : Bornology.IsBounded (γ '' Ici t₀)) :
    IsCompact (omegaLimitSet γ) :=
  hbdd.isCompact_closure.of_isClosed_subset (isClosed_omegaLimitSet γ)
    ((omegaLimitSet_eq_iInter_closure γ).symm ▸ iInter_subset _ t₀)

/-- For a curve `γ` bounded on `[t₀, ∞)` in a proper metric space, the distance from `γ t` to
`ODE.omegaLimitSet γ` tends to `0` as `t → ∞`. -/
theorem tendsto_infDist_omegaLimitSet_zero_of_isBounded {X : Type*} [MetricSpace X] [ProperSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hbdd : Bornology.IsBounded (γ '' Ici t₀)) :
    Tendsto (fun t ↦ Metric.infDist (γ t) (omegaLimitSet γ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; by_contra hnot; push Not at hnot
  obtain ⟨x, hxΩ, t, ht_dist, hlim⟩ := exists_subseq_tendsto_omegaLimitSet hbdd
    (P := fun s ↦ ε ≤ Metric.infDist (γ s) (omegaLimitSet γ)) fun T _ ↦ by
      obtain ⟨s, hs, hd⟩ := hnot T
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hd
      exact ⟨s, hs, hd⟩
  have hdist_lim : Tendsto (fun j ↦ dist (γ (t j)) x) atTop (𝓝 0) := by
    simpa [dist_self] using hlim.dist (tendsto_const_nhds (x := x))
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hdist_lim ε hε
  have hlt : dist (γ (t J)) x < ε := by
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hJ J le_rfl
  linarith [Metric.infDist_le_dist_of_mem (x := γ (t J)) hxΩ, ht_dist J]

/-- For a continuous curve `γ` bounded on `[t₀, ∞)` in a proper metric space, `ODE.omegaLimitSet γ`
is connected. -/
theorem isConnected_omegaLimitSet_of_isBounded {X : Type*} [MetricSpace X] [ProperSpace X]
    {γ : ℝ → X} {t₀ : ℝ} (hcont : ContinuousOn γ (Ici t₀))
    (hbdd : Bornology.IsBounded (γ '' Ici t₀)) :
    IsConnected (omegaLimitSet γ) := by
  refine ⟨nonempty_omegaLimitSet_of_isBounded hbdd, fun U V hU hV hsub ⟨x, hxΩ, hxU⟩ ⟨y, hyΩ, hyV⟩ ↦
    ?_⟩
  by_contra hdisj
  have hnot : ∀ z ∈ omegaLimitSet γ, z ∈ U → z ∉ V := fun z hzΩ hzU hzV ↦ hdisj ⟨z, hzΩ, hzU, hzV⟩
  have hA_cl : IsClosed (omegaLimitSet γ ∩ U) :=
    (Set.ext fun z ↦ ⟨fun h ↦ ⟨h.1, hnot z h.1 h.2⟩,
      fun h ↦ ⟨h.1, (hsub h.1).resolve_right h.2⟩⟩ : omegaLimitSet γ ∩ U = omegaLimitSet γ \ V) ▸
      (isClosed_omegaLimitSet γ).sdiff hV
  have hB_cl : IsClosed (omegaLimitSet γ ∩ V) :=
    (Set.ext fun z ↦ ⟨fun h ↦ ⟨h.1, fun hU ↦ hnot z h.1 hU h.2⟩,
      fun h ↦ ⟨h.1, (hsub h.1).resolve_left h.2⟩⟩ : omegaLimitSet γ ∩ V = omegaLimitSet γ \ U) ▸
      (isClosed_omegaLimitSet γ).sdiff hU
  obtain ⟨U', V', hU'_open, hV'_open, hAU', hBV', hUV'_disj⟩ := normal_separation hA_cl hB_cl
    (Set.disjoint_left.mpr fun z h1 h2 ↦ hnot z h1.1 h1.2 h2.2)
  have hΩ_sub' : omegaLimitSet γ ⊆ U' ∪ V' := fun z hzΩ ↦
    (hsub hzΩ).elim (fun hzU ↦ Or.inl (hAU' ⟨hzΩ, hzU⟩)) (fun hzV ↦ Or.inr (hBV' ⟨hzΩ, hzV⟩))
  have hev : ∃ T ≥ t₀, ∀ t ≥ T, γ t ∈ U' ∪ V' := by
    by_contra hnot'; push Not at hnot'
    obtain ⟨z, hzΩ, t, ht_not, hlim⟩ := exists_subseq_tendsto_omegaLimitSet hbdd
      (P := fun s ↦ γ s ∉ U' ∪ V') hnot'
    obtain ⟨k, hk⟩ := (hlim.eventually ((hU'_open.union hV'_open).mem_nhds (hΩ_sub' hzΩ))).exists
    exact ht_not k hk
  obtain ⟨T, hT, hγ_in⟩ := hev
  have hhit : ∀ w ∈ omegaLimitSet γ, ∀ W, IsOpen W → w ∈ W → (γ '' Ici T ∩ W).Nonempty :=
    fun w hw W hW hwW ↦ by
      obtain ⟨z, hzW, hzT⟩ := mem_closure_iff_nhds.mp
        (mem_iInter.mp ((omegaLimitSet_eq_iInter_closure γ) ▸ hw) T) W (hW.mem_nhds hwW)
      exact ⟨z, hzT, hzW⟩
  obtain ⟨z, _, hzU', hzV'⟩ := (isPreconnected_Ici.image γ (hcont.mono (Ici_subset_Ici.mpr hT)))
    U' V' hU'_open hV'_open (by rintro _ ⟨t, ht, rfl⟩; exact hγ_in t ht)
    (hhit x hxΩ U' hU'_open (hAU' ⟨hxΩ, hxU⟩)) (hhit y hyΩ V' hV'_open (hBV' ⟨hyΩ, hyV⟩))
  exact Set.disjoint_left.mp hUV'_disj hzU' hzV'

end OmegaLimitSet

/-! ### 3. Scalar Power-Law Differential Inequality Decay Trichotomy -/

section PowerLawDecay

/-- Any nonnegative locally absolutely continuous function `σ` on `[t₀, ∞)` satisfying
`deriv σ t ≤ -α * (σ t) ^ q` a.e. with `α ≥ 0` is antitone on `[t₀, ∞)`. -/
theorem antitoneOn_of_ae_deriv_le_neg_mul_rpow {σ : ℝ → ℝ} {t₀ α q : ℝ}
    (hσ : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval σ a b)
    (hσ_nonneg : ∀ t ≥ t₀, 0 ≤ σ t) (hα : 0 ≤ α)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici t₀), deriv σ t ≤ -α * (σ t) ^ q) :
    AntitoneOn σ (Ici t₀) := by
  intro a ha b _ hab
  have hσac := hσ a b ha hab
  have hsub : Icc a b ⊆ Ici t₀ := fun _ hs ↦ ha.trans hs.1
  have hae : ∀ᵐ s ∂volume.restrict (Icc a b), deriv σ s ≤ 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hderiv,
      ae_restrict_mem measurableSet_Icc] with s hs hsmem
    exact hs.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα)
      (Real.rpow_nonneg (hσ_nonneg s (hsub hsmem)) q))
  have hle := intervalIntegral.integral_mono_ae_restrict hab hσac.intervalIntegrable_deriv
    intervalIntegrable_const hae
  rw [hσac.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hle; linarith

/-- Once a nonnegative locally absolutely continuous solution of `deriv σ t ≤ -α * (σ t) ^ q`
(`α ≥ 0`) vanishes at some `s ≥ t₀`, it remains identically zero for all `t ≥ s`. -/
theorem eq_zero_of_eq_zero_of_ae_deriv_le_neg_mul_rpow {σ : ℝ → ℝ} {t₀ α q s : ℝ}
    (hσ : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval σ a b)
    (hσ_nonneg : ∀ t ≥ t₀, 0 ≤ σ t) (hα : 0 ≤ α)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici t₀), deriv σ t ≤ -α * (σ t) ^ q)
    (hs : t₀ ≤ s) (hσs : σ s = 0) : ∀ t ≥ s, σ t = 0 :=
  have hanti := antitoneOn_of_ae_deriv_le_neg_mul_rpow hσ hσ_nonneg hα hderiv
  fun t ht ↦ le_antisymm ((hanti hs (hs.trans ht) ht).trans_eq hσs) (hσ_nonneg t (hs.trans ht))

private lemma inv_one_sub_mul_rpow_sub_le {σ : ℝ → ℝ} {t₀ t α q : ℝ} (ht : t₀ ≤ t)
    (h1q : 1 - q ≠ 0) (hσ : AbsolutelyContinuousOnInterval σ t₀ t)
    (hpos : ∀ s ∈ Icc t₀ t, 0 < σ s)
    (hderiv : ∀ᵐ s ∂volume.restrict (Ici t₀), deriv σ s ≤ -α * (σ s) ^ q) :
    (1 - q)⁻¹ * (σ t) ^ (1 - q) - (1 - q)⁻¹ * (σ t₀) ^ (1 - q) ≤ -α * (t - t₀) := by
  let ψ : ℝ → ℝ := fun s ↦ (1 - q)⁻¹ * (σ s) ^ (1 - q)
  have hψ_ac : AbsolutelyContinuousOnInterval ψ t₀ t :=
    hσ.comp_of_contDiffAt (φ := fun x : ℝ ↦ (1 - q)⁻¹ * x ^ (1 - q)) fun _ ⟨s, hs, hσs⟩ ↦
      hσs ▸ contDiffAt_const.mul
        (Real.contDiffAt_rpow_const_of_ne (hpos s (uIcc_of_le ht ▸ hs)).ne')
  have hdiff : ∀ᵐ s ∂volume.restrict (Icc t₀ t), DifferentiableAt ℝ σ s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact hσ.ae_differentiableAt.mono fun s hs hsmem ↦ hs (uIcc_of_le ht ▸ hsmem)
  have hae : ∀ᵐ s ∂volume.restrict (Icc t₀ t), deriv ψ s ≤ -α := by
    filter_upwards [hdiff, ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hs.1) hderiv,
      ae_restrict_mem measurableSet_Icc] with s hs hle hsmem
    have hs_pos := hpos s hsmem
    have h1 : HasDerivAt ψ ((1 - q)⁻¹ * ((1 - q) * (σ s) ^ ((1 - q) - 1) * deriv σ s)) s :=
      ((Real.hasDerivAt_rpow_const (p := 1 - q)
        (Or.inl hs_pos.ne')).comp s hs.hasDerivAt).const_mul (1 - q)⁻¹
    rw [h1.deriv, sub_sub_cancel_left, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h1q, one_mul]
    calc (σ s) ^ (-q) * deriv σ s ≤ (σ s) ^ (-q) * (-α * (σ s) ^ q) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos hs_pos _).le
      _ = -α * ((σ s) ^ (-q) * (σ s) ^ q) := by ring
      _ = -α := by rw [← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have hint := intervalIntegral.integral_mono_ae_restrict ht hψ_ac.intervalIntegrable_deriv
    intervalIntegrable_const hae
  rw [hψ_ac.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at hint
  linarith

/-- **Sublinear power-law decay (finite-time extinction).** If `σ` is nonnegative and locally
absolutely continuous on `[t₀, ∞)`, `α > 0`, `q < 1`, and `deriv σ t ≤ -α * (σ t) ^ q` a.e. on
`[t₀, ∞)`, then `σ t = 0` for all `t ≥ t₀ + (σ t₀) ^ (1 - q) / (α * (1 - q))`. -/
theorem eq_zero_of_ge_of_ae_deriv_le_neg_mul_rpow_lt_one {σ : ℝ → ℝ} {t₀ α q : ℝ}
    (hσ : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval σ a b)
    (hσ_nonneg : ∀ t ≥ t₀, 0 ≤ σ t) (hα : 0 < α) (hq : q < 1)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici t₀), deriv σ t ≤ -α * (σ t) ^ q)
    {t : ℝ} (ht : t₀ + (σ t₀) ^ (1 - q) / (α * (1 - q)) ≤ t) : σ t = 0 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hα1q : 0 < α * (1 - q) := mul_pos hα h1q
  have ht₀t : t₀ ≤ t := by
    linarith [div_nonneg (Real.rpow_nonneg (hσ_nonneg t₀ le_rfl) (1 - q)) hα1q.le]
  have hanti := antitoneOn_of_ae_deriv_le_neg_mul_rpow hσ hσ_nonneg hα.le hderiv
  by_contra hne
  have hσt_pos : 0 < σ t := lt_of_le_of_ne (hσ_nonneg t ht₀t) (Ne.symm hne)
  have hpos : ∀ s ∈ Icc t₀ t, 0 < σ s := fun _ hs ↦ hσt_pos.trans_le (hanti hs.1 ht₀t hs.2)
  have hbound := mul_le_mul_of_nonneg_left
    (inv_one_sub_mul_rpow_sub_le ht₀t h1q.ne' (hσ t₀ t le_rfl ht₀t) hpos hderiv) h1q.le
  rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h1q.ne', one_mul] at hbound
  have hprod_ge : (σ t₀) ^ (1 - q) ≤ (t - t₀) * (α * (1 - q)) := (div_le_iff₀ hα1q).mp (by linarith)
  linarith [Real.rpow_pos_of_pos hσt_pos (1 - q)]

/-- Existential finite-time extinction corollary in the sublinear power-law regime `q < 1`. -/
theorem exists_eq_zero_of_ae_deriv_le_neg_mul_rpow_lt_one {σ : ℝ → ℝ} {t₀ α q : ℝ}
    (hσ : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval σ a b)
    (hσ_nonneg : ∀ t ≥ t₀, 0 ≤ σ t) (hα : 0 < α) (hq : q < 1)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici t₀), deriv σ t ≤ -α * (σ t) ^ q) :
    ∃ T ≥ t₀, ∀ t ≥ T, σ t = 0 :=
  ⟨t₀ + (σ t₀) ^ (1 - q) / (α * (1 - q)), by
      have hα1q : 0 < α * (1 - q) := mul_pos hα (sub_pos.mpr hq)
      linarith [div_nonneg (Real.rpow_nonneg (hσ_nonneg t₀ le_rfl) (1 - q)) hα1q.le],
    fun _ ht ↦ eq_zero_of_ge_of_ae_deriv_le_neg_mul_rpow_lt_one hσ hσ_nonneg hα hq hderiv ht⟩

/-- **Linear power-law decay (exponential decay / Grönwall bound).** If `σ` is locally absolutely
continuous on `[t₀, ∞)` and satisfies `deriv σ t ≤ -α * σ t` a.e. on `[t₀, ∞)`, then
`σ t ≤ σ t₀ * Real.exp (-α * (t - t₀))` for all `t ≥ t₀`. -/
theorem le_mul_exp_of_ae_deriv_le_neg_mul {σ : ℝ → ℝ} {t₀ α : ℝ}
    (hσ : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval σ a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici t₀), deriv σ t ≤ -α * σ t)
    {t : ℝ} (ht : t₀ ≤ t) : σ t ≤ σ t₀ * Real.exp (-α * (t - t₀)) := by
  have hσac := hσ t₀ t le_rfl ht
  have hd_exp : ∀ s, HasDerivAt (fun u ↦ Real.exp (α * u)) (Real.exp (α * s) * α) s := fun s ↦ by
    simpa [mul_one] using ((hasDerivAt_id s).const_mul α).exp
  have hψ_ac := (ac_of_hasDerivAt hd_exp ((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).mul continuous_const) t₀ t).fun_mul hσac
  have hdiff : ∀ᵐ s ∂volume.restrict (Icc t₀ t), DifferentiableAt ℝ σ s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact hσac.ae_differentiableAt.mono fun s hs hsmem ↦ hs (uIcc_of_le ht ▸ hsmem)
  have hae : ∀ᵐ s ∂volume.restrict (Icc t₀ t),
      deriv (fun u ↦ Real.exp (α * u) * σ u) s ≤ 0 := by
    filter_upwards [hdiff, ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hs.1) hderiv]
      with s hs hle
    rw [((hd_exp s).fun_mul hs.hasDerivAt).deriv,
      show Real.exp (α * s) * α * σ s + Real.exp (α * s) * deriv σ s =
        Real.exp (α * s) * (deriv σ s + α * σ s) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hint := intervalIntegral.integral_mono_ae_restrict ht hψ_ac.intervalIntegrable_deriv
    intervalIntegrable_const hae
  rw [hψ_ac.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hint
  calc σ t = Real.exp (-α * t) * (Real.exp (α * t) * σ t) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (-α * t) * (Real.exp (α * t₀) * σ t₀) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = σ t₀ * Real.exp (-α * (t - t₀)) := by
        rw [mul_comm (Real.exp (α * t₀)), ← mul_assoc, mul_comm (Real.exp (-α * t)),
          mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Superlinear power-law decay (explicit polynomial bound).** If `σ` is nonnegative and locally
absolutely continuous on `[t₀, ∞)`, `α ≥ 0`, `q > 1`, `σ t₀ > 0`, and `deriv σ t ≤ -α * (σ t) ^ q`
a.e. on `[t₀, ∞)`, then for all `t ≥ t₀`,
`σ t ≤ ((σ t₀) ^ (1 - q) + α * (q - 1) * (t - t₀)) ^ (-(1 / (q - 1)))`. -/
theorem le_rpow_of_ae_deriv_le_neg_mul_rpow_gt_one {σ : ℝ → ℝ} {t₀ α q : ℝ}
    (hσ : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval σ a b)
    (hσ_nonneg : ∀ t ≥ t₀, 0 ≤ σ t) (hα : 0 ≤ α) (hq : 1 < q)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici t₀), deriv σ t ≤ -α * (σ t) ^ q)
    (hpos : 0 < σ t₀) {t : ℝ} (ht : t₀ ≤ t) :
    σ t ≤ ((σ t₀) ^ (1 - q) + α * (q - 1) * (t - t₀)) ^ (-(1 / (q - 1))) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hbase_pos : 0 < (σ t₀) ^ (1 - q) + α * (q - 1) * (t - t₀) := by
    linarith [Real.rpow_pos_of_pos hpos (1 - q),
      mul_nonneg (mul_nonneg hα hq1.le) (sub_nonneg.mpr ht)]
  rcases (hσ_nonneg t ht).eq_or_lt with hzero | hσt_pos
  · exact hzero ▸ Real.rpow_nonneg hbase_pos.le _
  · have hanti := antitoneOn_of_ae_deriv_le_neg_mul_rpow hσ hσ_nonneg hα hderiv
    have hall_pos : ∀ s ∈ Icc t₀ t, 0 < σ s := fun _ hs ↦ hσt_pos.trans_le (hanti hs.1 ht hs.2)
    have h1q : 1 - q ≠ 0 := by linarith
    have hbound := mul_le_mul_of_nonneg_left
      (inv_one_sub_mul_rpow_sub_le ht h1q (hσ t₀ t le_rfl ht) hall_pos hderiv) hq1.le
    rw [mul_sub, ← mul_assoc, ← mul_assoc, show (q - 1) * (1 - q)⁻¹ = -1 by field_simp; ring]
      at hbound
    have hge : (σ t₀) ^ (1 - q) + α * (q - 1) * (t - t₀) ≤ (σ t) ^ (1 - q) := by linarith
    have hrpow := Real.rpow_le_rpow_of_nonpos hbase_pos hge
      (neg_nonpos.mpr (div_nonneg zero_le_one hq1.le))
    have hcancel : ((σ t) ^ (1 - q)) ^ (-(1 / (q - 1))) = σ t := by
      rw [← Real.rpow_mul hσt_pos.le,
        show (1 - q) * -(1 / (q - 1)) = 1 by have := hq1.ne'; field_simp; ring, Real.rpow_one]
    rwa [hcancel] at hrpow

/-- **Unconditional polynomial decay in the superlinear regime `q > 1`.** Without requiring
`σ t₀ > 0`, there exist `c > 0` and `d > 0` such that `0 < c * t + d` and
`σ t ≤ (c * t + d) ^ (-(1 / (q - 1)))` for all `t ≥ t₀`. -/
theorem exists_polynomial_bound_of_ae_deriv_le_neg_mul_rpow_gt_one {σ : ℝ → ℝ} {t₀ α q : ℝ}
    (hσ : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval σ a b)
    (hσ_nonneg : ∀ t ≥ t₀, 0 ≤ σ t) (hα : 0 < α) (hq : 1 < q)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici t₀), deriv σ t ≤ -α * (σ t) ^ q) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ t ≥ t₀,
      0 < c * t + d ∧ σ t ≤ (c * t + d) ^ (-(1 / (q - 1))) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rcases (hσ_nonneg t₀ le_rfl).eq_or_lt with hzero | hpos
  · have hvan := eq_zero_of_eq_zero_of_ae_deriv_le_neg_mul_rpow hσ hσ_nonneg hα.le hderiv le_rfl
      hzero.symm
    refine ⟨1, max 1 (1 - t₀), zero_lt_one, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun t ht ↦ ?_⟩
    have hlin : 0 < 1 * t + max 1 (1 - t₀) := by linarith [le_max_right 1 (1 - t₀)]
    exact ⟨hlin, by rw [hvan t ht]; exact Real.rpow_nonneg hlin.le _⟩
  · set B : ℝ := (σ t₀) ^ (1 - q); set c₀ : ℝ := α * (q - 1)
    have hB : 0 < B := Real.rpow_pos_of_pos hpos _
    have hden : 0 < |t₀| + 1 := by linarith [abs_nonneg t₀]
    set c : ℝ := min c₀ (B / (2 * (|t₀| + 1)))
    have hc : 0 < c := lt_min (mul_pos hα hq1) (div_pos hB (by linarith))
    have hct₀ : c * |t₀| < B / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (abs_nonneg t₀)).trans_lt (by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) zero_lt_two]; nlinarith)
    refine ⟨c, B / 2, hc, half_pos hB, fun t ht ↦ ?_⟩
    have hlin : 0 < c * t + B / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ht hc.le,
        mul_le_mul_of_nonneg_left (neg_abs_le t₀) hc.le]
    have hle_base : c * t + B / 2 ≤ B + c₀ * (t - t₀) := by
      linarith [mul_le_mul_of_nonneg_right (min_le_left c₀ (B / (2 * (|t₀| + 1))))
        (sub_nonneg.mpr ht), mul_le_mul_of_nonneg_left (le_abs_self t₀) hc.le]
    exact ⟨hlin, (le_rpow_of_ae_deriv_le_neg_mul_rpow_gt_one hσ hσ_nonneg hα.le hq hderiv
      hpos ht).trans (Real.rpow_le_rpow_of_nonpos hlin hle_base
        (neg_nonpos.mpr (div_nonneg zero_le_one hq1.le)))⟩

/-- Algebraic exponent identity converting the Łojasiewicz superlinear exponent `q = θ / (1 - θ)`
for `θ ∈ (1 / 2, 1)` into the polynomial decay rate `-(1 - θ) / (2 * θ - 1)`. -/
theorem neg_inv_lojasiewicz_exponent_sub_one {θ : ℝ} (hθ : θ ∈ Ioo (1 / 2) 1) :
    -(1 / (θ / (1 - θ) - 1)) = -(1 - θ) / (2 * θ - 1) := by
  have h1 : 1 - θ ≠ 0 := by linarith [hθ.2]
  have h2 : 2 * θ - 1 ≠ 0 := by linarith [hθ.1]
  have h3 : θ / (1 - θ) - 1 ≠ 0 :=
    (show θ / (1 - θ) - 1 = (2 * θ - 1) / (1 - θ) by field_simp; ring) ▸ div_ne_zero h2 h1
  field_simp; ring

end PowerLawDecay

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
  simpa using (hasDerivAt_id t).fun_neg.exp

private lemma ac_exp_neg (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun u : ℝ ↦ Real.exp (-u)) a b :=
  ac_of_hasDerivAt hasDerivAt_exp_neg (Real.continuous_exp.comp continuous_neg).neg a b

private lemma integrableOn_exp_neg_Ici : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0

private lemma tendsto_add_two_pi_mul (c : ℝ) :
    Tendsto (fun k : ℕ ↦ c + (k : ℝ) * (2 * Real.pi)) atTop atTop :=
  tendsto_atTop_add_const_left atTop c
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))

/-- Positive active witness for `ODE.exists_tendsto_of_ae_deriv_le_integrableOn`. -/
theorem quasiFejer_integrable_active_witness :
    let F : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
    let G : ℝ → ℝ := fun t ↦ Real.exp (-t)
    (∀ a b, (0 : ℝ) ≤ a → a ≤ b → AbsolutelyContinuousOnInterval F a b) ∧
      BddBelow (F '' Ici 0) ∧ IntegrableOn G (Ici 0) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), deriv F t ≤ G t) ∧ ∃ L : ℝ, Tendsto F atTop (𝓝 L) := by
  intro F G
  have hd : ∀ t, HasDerivAt F (G t) t := fun t ↦ by
    convert (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_exp_neg t) using 1; simp [G]
  have hFac : ∀ a b, (0 : ℝ) ≤ a → a ≤ b → AbsolutelyContinuousOnInterval F a b :=
    fun a b _ _ ↦ ac_of_hasDerivAt hd (Real.continuous_exp.comp continuous_neg) a b
  have hF_bdd : BddBelow (F '' Ici 0) := ⟨0, by
    rintro _ ⟨t, ht, rfl⟩; dsimp [F]
    linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith [mem_Ici.mp ht])]⟩
  have hae : ∀ᵐ t ∂volume.restrict (Ici 0), deriv F t ≤ G t :=
    Eventually.of_forall fun t ↦ (hd t).deriv.le
  exact ⟨hFac, hF_bdd, integrableOn_exp_neg_Ici, hae,
    exists_tendsto_of_ae_deriv_le_integrableOn hFac hF_bdd integrableOn_exp_neg_Ici hae⟩

/-- Positive active witness for `ODE.tendsto_zero_of_memLp_ae_deriv_le_memLp`. -/
theorem quasiFejer_memLp_active_witness :
    let F : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let G : ℝ → ℝ := fun _ ↦ 0
    (∀ a b, (0 : ℝ) ≤ a → a ≤ b → AbsolutelyContinuousOnInterval F a b) ∧
      (∀ t ≥ (0 : ℝ), 0 ≤ F t) ∧ MemLp F 1 (volume.restrict (Ici 0)) ∧
      MemLp G ⊤ (volume.restrict (Ici 0)) ∧
      (∀ᵐ t ∂volume.restrict (Ici 0), deriv F t ≤ G t) ∧ Tendsto F atTop (𝓝 0) := by
  intro F G
  have hFp : MemLp F 1 (volume.restrict (Ici 0)) := memLp_one_iff_integrable.mpr
    integrableOn_exp_neg_Ici
  have hae : ∀ᵐ t ∂volume.restrict (Ici 0), deriv F t ≤ G t := Eventually.of_forall fun t ↦ by
    rw [(hasDerivAt_exp_neg t).deriv]; exact neg_nonpos.mpr (Real.exp_pos _).le
  exact ⟨fun a b _ _ ↦ ac_exp_neg a b, fun _ _ ↦ (Real.exp_pos _).le, hFp, MemLp.zero, hae,
    tendsto_zero_of_memLp_ae_deriv_le_memLp le_rfl ENNReal.one_ne_top le_top
      (fun a b _ _ ↦ ac_exp_neg a b) (fun _ _ ↦ (Real.exp_pos _).le) hFp MemLp.zero hae⟩

/-- Positive witness for `ODE.omegaLimitSet`: `t ↦ exp (-t)` has singleton ω-limit set `{0}`. -/
theorem omegaLimitSet_exp_neg_eq_singleton :
    omegaLimitSet (fun t : ℝ ↦ Real.exp (-t)) = {0} :=
  omegaLimitSet_eq_singleton_of_tendsto (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

/-- Positive nontrivial witness for `ODE.omegaLimitSet`: `Real.sin` has compact, connected ω-limit
set containing both `-1` and `1`. -/
theorem omegaLimitSet_sin_nontrivial :
    IsCompact (omegaLimitSet Real.sin) ∧ IsConnected (omegaLimitSet Real.sin) ∧
      (-1 : ℝ) ∈ omegaLimitSet Real.sin ∧ (1 : ℝ) ∈ omegaLimitSet Real.sin := by
  have hbdd : Bornology.IsBounded (Real.sin '' Ici 0) :=
    (Metric.isBounded_Icc (-1 : ℝ) 1).subset (by
      rintro _ ⟨t, _, rfl⟩; exact ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩)
  refine ⟨isCompact_omegaLimitSet_of_isBounded hbdd,
    isConnected_omegaLimitSet_of_isBounded Real.continuous_sin.continuousOn hbdd,
    (mem_omegaLimitSet_iff_exists_seq).2 ⟨_, tendsto_add_two_pi_mul (-(Real.pi / 2)), by
      simp [Function.comp_def, Real.sin_add_nat_mul_two_pi]⟩,
    (mem_omegaLimitSet_iff_exists_seq).2 ⟨_, tendsto_add_two_pi_mul (Real.pi / 2), by
      simp [Function.comp_def, Real.sin_add_nat_mul_two_pi]⟩⟩

/-- Exact sharpness witness for the sublinear regime `q = 1 / 2`, `α = 1`, `t₀ = 0`:
`σ t = (max (1 - t / 2) 0) ^ 2` vanishes identically for `t ≥ 2` and is positive on `[0, 2)`. -/
theorem powerLaw_sublinear_sharp_witness :
    let σ : ℝ → ℝ := fun t ↦ (max (1 - t / 2) 0) ^ 2
    (∀ a b, (0 : ℝ) ≤ a → a ≤ b → AbsolutelyContinuousOnInterval σ a b) ∧
      (∀ t ≥ (0 : ℝ), 0 ≤ σ t) ∧
      (∀ t ≠ (2 : ℝ), deriv σ t = -(1 : ℝ) * (σ t) ^ ((1 : ℝ) / 2)) ∧
      (∀ t ≥ (0 : ℝ) + (σ 0) ^ (1 - (1 : ℝ) / 2) / (1 * (1 - (1 : ℝ) / 2)), σ t = 0) ∧
      (∀ t ∈ Ico (0 : ℝ) 2, 0 < σ t) := by
  intro σ
  have hcm : Continuous (fun t : ℝ ↦ max (1 - t / 2) 0) :=
    (continuous_const.sub (continuous_id.div_const 2)).max continuous_const
  have hd : ∀ t ≠ (2 : ℝ), HasDerivAt σ (-max (1 - t / 2) 0) t := fun t ht ↦ by
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hev : σ =ᶠ[𝓝 t] fun u ↦ (1 - u / 2) ^ 2 :=
        Filter.mem_of_superset (Iio_mem_nhds hlt) fun u hu ↦ by
          simp [σ, max_eq_left (show 0 ≤ 1 - u / 2 by linarith [mem_Iio.mp hu])]
      have hlin : HasDerivAt (fun u ↦ 1 - u / 2) (-(1 / 2 : ℝ)) t := by
        convert (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).div_const 2) using 1; ring
      have h1 : HasDerivAt (fun u ↦ (1 - u / 2) ^ 2) (-(1 - t / 2)) t := by
        convert hlin.pow 2 using 1; ring
      rw [max_eq_left (by linarith)]; exact h1.congr_of_eventuallyEq hev
    · have hev : σ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset (Ioi_mem_nhds hgt) fun u hu ↦ by simp [σ]; linarith [mem_Ioi.mp hu]
      rw [max_eq_right (by linarith), neg_zero]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  have hσac : ∀ a b, (0 : ℝ) ≤ a → a ≤ b → AbsolutelyContinuousOnInterval σ a b := fun a b _ _ ↦
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := {(2 : ℝ)})
      (hcm.pow 2).continuousOn (countable_singleton 2) (fun t ht ↦ hd t ht.2)
      (hcm.neg.intervalIntegrable a b)
  have hderiv_eq : ∀ t ≠ (2 : ℝ), deriv σ t = -(1 : ℝ) * (σ t) ^ ((1 : ℝ) / 2) := fun t ht ↦ by
    rw [(hd t ht).deriv, neg_one_mul]; dsimp [σ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_max_right _ _)]; norm_num
  have hae : ∀ᵐ t ∂volume.restrict (Ici 0), deriv σ t ≤ -(1 : ℝ) * (σ t) ^ ((1 : ℝ) / 2) :=
    ae_restrict_of_ae <| (show ∀ᵐ t : ℝ, t ≠ (2 : ℝ) by simp [ae_iff]).mono fun t ht ↦
      (hderiv_eq t ht).le
  refine ⟨hσac, fun _ _ ↦ sq_nonneg _, hderiv_eq,
    fun t ht ↦ eq_zero_of_ge_of_ae_deriv_le_neg_mul_rpow_lt_one hσac (fun _ _ ↦ sq_nonneg _)
      zero_lt_one (by norm_num) hae ht, fun t ht ↦ by
        change 0 < (max (1 - t / 2) 0) ^ 2
        rw [max_eq_left (by linarith [ht.2])]; exact sq_pos_of_pos (by linarith [ht.2])⟩

/-- Exact sharpness witness for the linear regime `q = 1`, `α = 1`, `t₀ = 0`: `σ t = exp (-t)`. -/
theorem powerLaw_linear_sharp_witness :
    let σ : ℝ → ℝ := fun t ↦ Real.exp (-t)
    (∀ a b, (0 : ℝ) ≤ a → a ≤ b → AbsolutelyContinuousOnInterval σ a b) ∧
      (∀ t ≥ (0 : ℝ), deriv σ t = -(1 : ℝ) * σ t) ∧
      (∀ t ≥ (0 : ℝ), σ t = σ 0 * Real.exp (-(1 : ℝ) * (t - 0))) := by
  intro σ
  exact ⟨fun a b _ _ ↦ ac_exp_neg a b,
    fun t _ ↦ by rw [(hasDerivAt_exp_neg t).deriv]; simp [σ], fun t _ ↦ by simp [σ]⟩

/-- Exact sharpness witness for the superlinear regime `q = 2`, `α = 1`, `t₀ = 0`:
`σ t = (1 + t)⁻¹`. -/
theorem powerLaw_superlinear_sharp_witness :
    let σ : ℝ → ℝ := fun t ↦ (1 + t)⁻¹
    (∀ a b, (0 : ℝ) ≤ a → a ≤ b → AbsolutelyContinuousOnInterval σ a b) ∧
      (∀ t ≥ (0 : ℝ), 0 ≤ σ t) ∧
      (∀ t ≥ (0 : ℝ), deriv σ t = -(1 : ℝ) * (σ t) ^ (2 : ℝ)) ∧
      (∀ t ≥ (0 : ℝ),
        σ t = ((σ 0) ^ (1 - (2 : ℝ)) + 1 * (2 - 1) * (t - 0)) ^ (-(1 / ((2 : ℝ) - 1)))) := by
  intro σ
  have hpos : ∀ t ≥ (0 : ℝ), 0 < 1 + t := fun t ht ↦ by linarith
  have hlin : ∀ t, HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := fun t ↦ by
    convert (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t) using 1; ring
  have hd : ∀ t ≥ (0 : ℝ), HasDerivAt σ (-((1 + t) ^ 2)⁻¹) t := fun t ht ↦ by
    convert (hlin t).inv (hpos t ht).ne' using 1; ring
  refine ⟨fun a b ha hab ↦ (ac_of_hasDerivAt hlin continuous_const a b).inv
      fun t ht ↦ (hpos t (ha.trans (uIcc_of_le hab ▸ ht).1)).ne',
    fun t ht ↦ inv_nonneg.mpr (hpos t ht).le, fun t ht ↦ by
      rw [(hd t ht).deriv, neg_one_mul]; dsimp [σ]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow], fun t _ ↦ by
      dsimp [σ]
      rw [show ((1 + (0 : ℝ))⁻¹ ^ (1 - (2 : ℝ)) + 1 * (2 - 1) * (t - 0)) = 1 + t by norm_num,
        show -(1 / ((2 : ℝ) - 1)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]⟩

/-- Sharpness (negative) witness showing that `L¹` / `Lᵖ` integrability cannot be relaxed to an
`L^∞` upper derivative bound in `ODE.exists_tendsto_of_ae_deriv_le_integrableOn` or
`ODE.tendsto_zero_of_memLp_ae_deriv_le_memLp`. -/
theorem not_tendsto_sin_of_deriv_le_one :
    let F : ℝ → ℝ := fun t ↦ 1 + Real.sin t
    (∀ a b, (0 : ℝ) ≤ a → a ≤ b → AbsolutelyContinuousOnInterval F a b) ∧
      (∀ t ≥ (0 : ℝ), 0 ≤ F t) ∧ BddBelow (F '' Ici 0) ∧
      MemLp (fun _ : ℝ ↦ (1 : ℝ)) ⊤ (volume.restrict (Ici 0)) ∧
      (∀ t : ℝ, deriv F t ≤ 1) ∧ ¬ ∃ L : ℝ, Tendsto F atTop (𝓝 L) := by
  intro F
  have hd : ∀ t, HasDerivAt F (Real.cos t) t := fun t ↦ by
    convert (hasDerivAt_const t (1 : ℝ)).fun_add (Real.hasDerivAt_sin t) using 1; simp
  refine ⟨fun a b _ _ ↦ ac_of_hasDerivAt hd Real.continuous_cos a b,
    fun t _ ↦ by linarith [Real.neg_one_le_sin t],
    ⟨0, by rintro _ ⟨t, _, rfl⟩; linarith [Real.neg_one_le_sin t]⟩,
    memLp_top_const (1 : ℝ), fun t ↦ by rw [(hd t).deriv]; exact Real.cos_le_one t,
    fun ⟨L, hL⟩ ↦ ?_⟩
  have h1 : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 L) :=
    (hL.comp (tendsto_add_two_pi_mul (Real.pi / 2))).congr fun k ↦ by
      simp [F, Real.sin_add_nat_mul_two_pi]; norm_num
  have h2 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 L) :=
    (hL.comp (tendsto_add_two_pi_mul (-(Real.pi / 2)))).congr fun k ↦ by
      simp [F, Real.sin_add_nat_mul_two_pi]
  linarith [tendsto_nhds_unique h1 tendsto_const_nhds, tendsto_nhds_unique h2 tendsto_const_nhds]

end Witnesses

end ODE
