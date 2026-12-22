module

public import PaperLib.Probability.ExtremeValue.GarchVolatility.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# GARCH(1,1) Block Multivariate Regular Variation and Spectral Measure

Weighted scalar Breiman tail transfer
(`ProbabilityTheory.tendsto_setIntegral_mul_div_of_isRegularlyVarying`), spectral probability
measure normalization and integration
(`ProbabilityTheory.isProbabilityMeasure_garchSpectralMeasure`,
`ProbabilityTheory.integral_garchSpectralMeasure`), and multivariate regular variation of
GARCH(1,1) volatility blocks (`ProbabilityTheory.tendsto_garchBlock_div_tail`,
`ProbabilityTheory.tendsto_garchBlock_norm_div_tail`,
`ProbabilityTheory.tendsto_garchBlock_spectral`).

## Main declarations

- `ProbabilityTheory.tendsto_setIntegral_mul_div_of_isRegularlyVarying`,
- `ProbabilityTheory.isProbabilityMeasure_garchSpectralMeasure`,
- `ProbabilityTheory.integral_garchSpectralMeasure`,
- `ProbabilityTheory.tendsto_garchBlock_div_tail`,
- `ProbabilityTheory.tendsto_garchBlock_norm_div_tail`,
- `ProbabilityTheory.tendsto_garchBlock_spectral`.

## Source correspondence

Follows the GARCH(1,1) multivariate regular variation theory of Basrak–Davis–Mikosch (2002) and
Mikosch–Rezapour (2013) (`sec:garch-mrv-spectral`).

## References

* Mads Stehr, Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*,
  arXiv:2301.10113 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

section MultivariateRV

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma hasPotterBound_inv_tail_bound {f : ℝ → ℝ} {β δ : ℝ}
    (hf_pot : Asymptotics.HasPotterBound f (-β)) (hδ : 0 < δ) :
    ∃ A > 0, ∃ T > 0, (∀ t ≥ T, 0 < f t) ∧
      (∀ t ≥ T, ∀ y ≥ T,
        f y / f t ≤ A * (y / t) ^ (-β) * max ((y / t) ^ δ) ((y / t) ^ (-δ))) ∧
      (∀ t ≥ T, (f t)⁻¹ ≤ (A * T ^ (-β - δ) / f T) * t ^ (β + δ)) := by
  obtain ⟨A, hA, T, hT, hf_pos, hpot⟩ := hf_pot δ hδ
  refine ⟨A, hA, T, hT, hf_pos, hpot, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := hT.trans_le ht
  have hTt1 : T / t ≤ 1 := (div_le_one ht_pos).mpr ht
  have hTt_pos : 0 < T / t := div_pos hT ht_pos
  have hmax : max ((T / t) ^ δ) ((T / t) ^ (-δ)) = (T / t) ^ (-δ) :=
    max_eq_right <| (Real.rpow_le_one hTt_pos.le hTt1 hδ.le).trans
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hTt_pos hTt1 (neg_nonpos.mpr hδ.le))
  have h1 := hpot t ht T le_rfl
  rw [hmax, mul_assoc, ← Real.rpow_add hTt_pos, Real.div_rpow hT.le ht_pos.le,
    show -β + -δ = -β - δ by ring] at h1
  have h2 : f T ≤ A * (T ^ (-β - δ) * t ^ (β + δ)) * f t := by
    have hdiv := (div_le_iff₀ (hf_pos t ht)).mp h1
    refine hdiv.trans_eq ?_
    rw [div_eq_mul_inv (T ^ (-β - δ)), ← Real.rpow_neg ht_pos.le, show -(-β - δ) = β + δ by ring]
  have h3 : (f t)⁻¹ ≤ A * (T ^ (-β - δ) * t ^ (β + δ)) / f T := by
    rw [le_div_iff₀ (hf_pos T le_rfl)]
    exact (inv_mul_le_iff₀ (hf_pos t ht)).mpr (by linarith)
  exact h3.trans_eq (by ring)

private lemma tendsto_prob_rpow_div_rv_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℝ} (hW_meas : Measurable W) (hW_nn : ∀ ω, 0 ≤ W ω)
    {β γ : ℝ} (hβ : 0 < β) (hγ : β < γ) (hW_int : Integrable (fun ω ↦ (W ω) ^ γ) P)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_rv : Asymptotics.IsRegularlyVarying f (-β))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℝ ↦ P.real {ω | δ * t < W ω} / f t) atTop (𝓝 0) := by
  set ε₀ : ℝ := (γ - β) / 2
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  obtain ⟨A, hA, T, hT, hf_pos, _, hinv⟩ :=
    hasPotterBound_inv_tail_bound (δ := ε₀) (hf_rv.hasPotterBound hf_meas) hε₀
  set C : ℝ := (∫ ω, (W ω) ^ γ ∂P) * δ ^ (-γ) * (A * T ^ (-β - ε₀) / f T)
  have ht_lim : Tendsto (fun t : ℝ ↦ C * t ^ (β + ε₀ - γ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by dsimp [ε₀]; linarith :
      0 < -(β + ε₀ - γ))).const_mul C |>.congr fun t ↦ by congr 2; ring
  refine squeeze_zero' (eventually_atTop.mpr ⟨T, fun t ht ↦
    div_nonneg measureReal_nonneg (hf_pos t ht).le⟩) ?_ ht_lim
  filter_upwards [eventually_ge_atTop (max T 1)] with t ht
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht)
  have hmarkov : (δ * t) ^ γ * P.real {ω | δ * t < W ω} ≤ ∫ ω, (W ω) ^ γ ∂P := by
    have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P _))
      hW_int.integrableOn (measurableSet_lt measurable_const hW_meas)
      fun ω hω ↦ Real.rpow_le_rpow (mul_nonneg hδ.le ht_pos.le) (le_of_lt hω) (by linarith)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1.trans (setIntegral_le_integral hW_int (ae_of_all P fun ω ↦
      Real.rpow_nonneg (hW_nn ω) γ))
  have hprob_le : P.real {ω | δ * t < W ω} ≤ (∫ ω, (W ω) ^ γ ∂P) * δ ^ (-γ) * t ^ (-γ) := by
    refine ((le_div_iff₀' (Real.rpow_pos_of_pos (mul_pos hδ ht_pos) γ)).mpr hmarkov).trans_eq ?_
    rw [Real.mul_rpow hδ.le ht_pos.le, div_eq_mul_inv, mul_inv,
      ← Real.rpow_neg hδ.le, ← Real.rpow_neg ht_pos.le, mul_assoc]
  have hW_nn_int : 0 ≤ (∫ ω, (W ω) ^ γ ∂P) * δ ^ (-γ) * t ^ (-γ) :=
    mul_nonneg (mul_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hW_nn ω) γ)
      (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg ht_pos.le _)
  rw [div_eq_mul_inv]
  refine (mul_le_mul hprob_le (hinv t htT) (inv_nonneg.mpr (hf_pos t htT).le)
    hW_nn_int).trans_eq ?_
  have hpow : t ^ (-γ) * t ^ (β + ε₀) = t ^ (β + ε₀ - γ) := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  dsimp only [C]; rw [← hpow]; ring

private lemma potter_ratio_div_le {f : ℝ → ℝ} {β δ A T t r : ℝ} (hT : 0 < T)
    (htT : T ≤ t) (hr : 0 < r) (htR : T ≤ t / r)
    (hpot : ∀ x ≥ T, ∀ y ≥ T,
      f y / f x ≤ A * (y / x) ^ (-β) * max ((y / x) ^ δ) ((y / x) ^ (-δ))) :
    f (t / r) / f t ≤ A * r ^ β * max (r ^ (-δ)) (r ^ δ) := by
  have ht0 : 0 < t := hT.trans_le htT
  have h1 := hpot t htT (t / r) htR
  have hdiv : (t / r) / t = r⁻¹ := by field_simp [ht0.ne', hr.ne']
  rw [hdiv, Real.inv_rpow hr.le, Real.inv_rpow hr.le, Real.inv_rpow hr.le,
    ← Real.rpow_neg hr.le, neg_neg, ← Real.rpow_neg hr.le, ← Real.rpow_neg hr.le, neg_neg] at h1
  exact h1

/-- **Weighted scalar Breiman theorem**: if `X ≥ 0` has `-β`-regularly varying survival tail
`t ↦ P.real {t < X}`, `(R, G)` is independent of `X` with `R ≥ 0`, `R^γ ∈ L¹(P)` (`γ > β > 0`),
and `|G| ≤ B`, then `(∫_{t < X * R} G ∂P) / P.real {t < X} → ∫ R^β * G ∂P`. -/
theorem tendsto_setIntegral_mul_div_of_isRegularlyVarying {P : Measure Ω} [IsProbabilityMeasure P]
    {X R G : Ω → ℝ} (hX_meas : Measurable X) (_hX_nn : ∀ ω, 0 ≤ X ω)
    (hR_meas : Measurable R) (hR_nn : ∀ ω, 0 ≤ R ω)
    (hG_meas : Measurable G) {B : ℝ} (hG_bdd : ∀ ω, |G ω| ≤ B)
    (h_ind : IndepFun X (fun ω ↦ (R ω, G ω)) P)
    {β γ : ℝ} (hβ : 0 < β) (hγ : β < γ) (hR_int : Integrable (fun ω ↦ (R ω) ^ γ) P)
    (hrv : Asymptotics.IsRegularlyVarying (fun t ↦ P.real {ω | t < X ω}) (-β)) :
    Tendsto (fun t : ℝ ↦ (∫ ω in {ω | t < X ω * R ω}, G ω ∂P) / P.real {ω | t < X ω})
      atTop (𝓝 (∫ ω, (R ω) ^ β * G ω ∂P)) := by
  let f : ℝ → ℝ := fun t ↦ P.real {ω | t < X ω}
  have hf_anti : Antitone f := fun _ _ ht ↦ measureReal_mono fun _ hω ↦ lt_of_le_of_lt ht hω
  have hf_meas : Measurable f := hf_anti.measurable
  set B₀ : ℝ := max B 1
  have hB₀ : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hG_bdd' : ∀ ω, |G ω| ≤ B₀ := fun ω ↦ (hG_bdd ω).trans (le_max_left _ _)
  set δ : ℝ := min ((γ - β) / 2) (β / 2)
  have hδ : 0 < δ := lt_min (by linarith) (half_pos hβ)
  have hδ1 : β + δ < γ := by linarith [min_le_left ((γ - β) / 2) (β / 2)]
  have hδ2 : 0 ≤ β - δ := by linarith [min_le_right ((γ - β) / 2) (β / 2)]
  obtain ⟨A, hA, T, hT, hf_pos, hpot, _⟩ :=
    hasPotterBound_inv_tail_bound (δ := δ) (hrv.hasPotterBound hf_meas) hδ
  have hlim_int : Integrable (fun ω ↦ (R ω) ^ β * G ω) P := by
    refine ((integrable_const 1).add hR_int).const_mul B₀ |>.mono'
      ((hR_meas.pow_const β).mul hG_meas).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hR_nn ω) β)]
    exact (mul_le_mul (rpow_le_one_add_rpow (hR_nn ω) hβ.le hγ.le) (hG_bdd' ω) (abs_nonneg _)
      (add_nonneg zero_le_one (Real.rpow_nonneg (hR_nn ω) γ))).trans_eq (mul_comm _ B₀)
  have hrew (t : ℝ) (ht : 0 < t) :
      (∫ ω in {ω | t < X ω * R ω}, G ω ∂P) / f t =
        ∫ ω, (if 0 < R ω then G ω * (f (t / R ω) / f t) else 0) ∂P := by
    let Y : Ω → ℝ × ℝ := fun ω ↦ (R ω, G ω)
    let ψ : ℝ → ℝ × ℝ → ℝ := fun x rg ↦ if t < x * rg.1 then max (-B₀) (min B₀ rg.2) else 0
    have hY_meas : Measurable Y := hR_meas.prodMk hG_meas
    have hψ_meas : Measurable (Function.uncurry ψ) := Measurable.ite
      (measurableSet_lt measurable_const (measurable_fst.mul (measurable_fst.comp measurable_snd)))
      (measurable_const.max (measurable_const.min (measurable_snd.comp measurable_snd)))
      measurable_const
    have hψ_int : Integrable (Function.uncurry ψ) ((P.map X).prod (P.map Y)) :=
      Integrable.of_bound hψ_meas.aestronglyMeasurable B₀ (ae_of_all _ fun ⟨x, rg⟩ ↦ by
        rw [Real.norm_eq_abs]; dsimp [ψ]
        split_ifs
        · rw [abs_le]; refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        · simpa using hB₀.le)
    have hclamp (ω : Ω) : max (-B₀) (min B₀ (G ω)) = G ω := by
      have h1 := abs_le.mp (hG_bdd' ω)
      rw [min_eq_right h1.2, max_eq_right h1.1]
    have hmeas_lt : MeasurableSet {ω | t < X ω * R ω} :=
      measurableSet_lt measurable_const (hX_meas.mul hR_meas)
    have heq_lhs : ∫ ω in {ω | t < X ω * R ω}, G ω ∂P =
        ∫ ω, Function.uncurry ψ (X ω, Y ω) ∂P := by
      rw [← integral_indicator hmeas_lt]
      exact integral_congr_ae (ae_of_all P fun ω ↦ by
        dsimp only [Function.uncurry, ψ, Y]; by_cases hω : t < X ω * R ω <;> simp [hω, hclamp ω])
    have hprod := h_ind.map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable
    have hmap1 : ∫ ω, Function.uncurry ψ (X ω, Y ω) ∂P =
        ∫ ω, (∫ x : ℝ, ψ x (R ω, G ω) ∂(P.map X)) ∂P := by
      rw [← integral_map (hX_meas.prodMk hY_meas).aemeasurable hψ_meas.aestronglyMeasurable,
        hprod, integral_prod_symm (Function.uncurry ψ) hψ_int]
      simp only [Function.uncurry]
      exact integral_map hY_meas.aemeasurable
        hψ_meas.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
    have hinner (ω : Ω) : ∫ x : ℝ, ψ x (R ω, G ω) ∂(P.map X) =
        if 0 < R ω then G ω * f (t / R ω) else 0 := by
      by_cases hR0 : 0 < R ω
      · simp only [hR0, ↓reduceIte]
        have hind : (fun x ↦ ψ x (R ω, G ω)) = (Set.Ioi (t / R ω)).indicator (fun _ ↦ G ω) := by
          ext x; dsimp only [ψ]
          by_cases hx : t < x * R ω <;>
            simp [Set.indicator, Set.mem_Ioi, div_lt_iff₀ hR0, hx, hclamp ω]
        rw [hind, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
          Measure.real_def, Measure.map_apply hX_meas measurableSet_Ioi, mul_comm]
        rfl
      · have hr0 : R ω = 0 := le_antisymm (not_lt.mp hR0) (hR_nn ω)
        simp only [hR0, ↓reduceIte]; simp [ψ, hr0, ht.not_gt]
    rw [heq_lhs, hmap1]; simp_rw [hinner, ← integral_div]
    exact integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only; split_ifs <;> simp [mul_div_assoc])
  let F : ℝ → Ω → ℝ := fun t ω ↦ if 0 < R ω then G ω * (f (t / R ω) / f t) else 0
  rw [Metric.tendsto_atTop]; intro ε hε
  have htail_lim : Tendsto (fun M : ℝ ↦ B₀ * M ^ (β - γ) * (∫ ω, (R ω) ^ γ ∂P)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((tendsto_rpow_neg_atTop (by linarith :
      0 < -(β - γ))).const_mul B₀ |>.congr fun M ↦ by congr 2; ring).mul_const _
  have htail2_lim :
      Tendsto (fun M : ℝ ↦ B₀ * A * M ^ (β + δ - γ) * (∫ ω, (R ω) ^ γ ∂P)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((tendsto_rpow_neg_atTop (by linarith :
      0 < -(β + δ - γ))).const_mul (B₀ * A) |>.congr fun M ↦ by congr 2; ring).mul_const _
  obtain ⟨M, hM1, hM_t1, hM_t2⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((htail_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4))).and
      (htail2_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4))))).exists
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hM_lim1 : ∫ ω in {ω | M < R ω}, |(R ω) ^ β * G ω| ∂P < ε / 4 := by
    have h1 := setIntegral_mono_on hlim_int.abs.integrableOn
      (hR_int.const_mul (B₀ * M ^ (β - γ))).integrableOn
      (measurableSet_lt measurable_const hR_meas) fun ω (hω : M < R ω) ↦ ?_
    · refine h1.trans_lt ((setIntegral_le_integral (hR_int.const_mul (B₀ * M ^ (β - γ)))
        (ae_of_all P fun ω ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (hR_nn ω) γ))).trans_lt
        (by rw [integral_const_mul]; exact hM_t1))
    · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hR_nn ω) β)]
      have hpow : (R ω) ^ β ≤ M ^ (β - γ) * (R ω) ^ γ := by
        have hle := Real.rpow_le_rpow_of_nonpos hM_pos hω.le (by linarith : β - γ ≤ 0)
        have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (hM_pos.trans hω).le γ)
        rwa [← Real.rpow_add (hM_pos.trans hω), sub_add_cancel] at hmul
      exact (mul_le_mul hpow (hG_bdd' ω) (abs_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg (hR_nn ω) _))).trans_eq
        (by ring)
  let Φ : ℝ → Ω → ℝ := fun t ω ↦ {ω | R ω ≤ M}.indicator (F t) ω
  have hΦ_lim : Tendsto (fun t : ℝ ↦ ∫ ω, Φ t ω ∂P) atTop
      (𝓝 (∫ ω in {ω | R ω ≤ M}, (R ω) ^ β * G ω ∂P)) := by
    rw [← integral_indicator (measurableSet_le hR_meas measurable_const)]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ B₀ * A * (1 + M ^ (β + δ)))
      (Eventually.of_forall fun t ↦ (Measurable.indicator (Measurable.ite
        (measurableSet_lt measurable_const hR_meas)
        (hG_meas.mul ((hf_meas.comp (measurable_const.div hR_meas)).div_const _))
        measurable_const) (measurableSet_le hR_meas measurable_const)).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [eventually_ge_atTop (M * T)] with t ht
      refine ae_of_all P fun ω ↦ ?_; dsimp only [Φ, F]
      by_cases hRM : R ω ≤ M
      · rw [indicator_of_mem hRM]; split_ifs with hR0
        · have htR : T ≤ t / R ω := (le_div_iff₀ hR0).mpr
            ((mul_le_mul_of_nonneg_left hRM hT.le).trans (by linarith : T * M ≤ t))
          have hpot1 := potter_ratio_div_le hT (ht.trans' (by nlinarith)) hR0 htR hpot
          have hf_nn : 0 ≤ f (t / R ω) / f t :=
            div_nonneg (hf_pos _ htR).le (hf_pos t (ht.trans' (by nlinarith))).le
          have hmax_bd : (R ω) ^ β * max ((R ω) ^ (-δ)) ((R ω) ^ δ) ≤ 1 + M ^ (β + δ) := by
            rcases le_or_gt (R ω) 1 with hr1 | hr1
            · have hle : (R ω) ^ δ ≤ (R ω) ^ (-δ) :=
                (Real.rpow_le_one (hR_nn ω) hr1 hδ.le).trans
                  (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hR0 hr1 (neg_nonpos.mpr hδ.le))
              rw [max_eq_left hle, ← Real.rpow_add hR0]
              exact (Real.rpow_le_one (hR_nn ω) hr1 hδ2).trans
                (le_add_of_nonneg_right (by positivity))
            · rw [max_eq_right (Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith)),
                ← Real.rpow_add hR0]
              exact (Real.rpow_le_rpow (hR_nn ω) hRM (by positivity)).trans
                (le_add_of_nonneg_left zero_le_one)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nn]
          calc |G ω| * (f (t / R ω) / f t)
              ≤ B₀ * (A * ((R ω) ^ β * max ((R ω) ^ (-δ)) ((R ω) ^ δ))) :=
                mul_le_mul (hG_bdd' ω) (hpot1.trans_eq (by ring)) hf_nn hB₀.le
            _ ≤ B₀ * (A * (1 + M ^ (β + δ))) := by gcongr
            _ = B₀ * A * (1 + M ^ (β + δ)) := by ring
        · simp only [norm_zero]; positivity
      · rw [indicator_of_notMem hRM, norm_zero]; positivity
    · refine ae_of_all P fun ω ↦ ?_; change Tendsto (fun t ↦ {ω | R ω ≤ M}.indicator (F t) ω) _ _
      by_cases hRM : R ω ≤ M
      · simp only [Set.indicator_of_mem (show ω ∈ {ω | R ω ≤ M} from hRM)]; dsimp only [F]
        by_cases hR0 : 0 < R ω
        · simp only [hR0, ↓reduceIte]
          have hlim_c := hrv.2 (R ω)⁻¹ (inv_pos.mpr hR0)
          rw [Real.inv_rpow (hR_nn ω), Real.rpow_neg (hR_nn ω), inv_inv] at hlim_c
          simpa only [div_eq_mul_inv, mul_comm (R ω)⁻¹, mul_comm (G ω)] using hlim_c.const_mul (G ω)
        · have hr0 : R ω = 0 := le_antisymm (not_lt.mp hR0) (hR_nn ω)
          simp [hr0, Real.zero_rpow hβ.ne']
      · simp [hRM]
  have hF_int_of_ge : ∀ t ≥ T, Integrable (F t) P := fun t htT ↦
    Integrable.of_bound ((Measurable.ite (measurableSet_lt measurable_const hR_meas)
      (hG_meas.mul ((hf_meas.comp (measurable_const.div hR_meas)).div_const _))
      measurable_const).aestronglyMeasurable) (B₀ / f t) (ae_of_all P fun ω ↦ by
      dsimp only [F]; split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg measureReal_nonneg
          (hf_pos t htT).le)]
        exact (mul_le_mul (hG_bdd' ω) (div_le_div_of_nonneg_right
          (measureReal_mono (subset_univ _) |>.trans_eq probReal_univ) (hf_pos t htT).le)
          (div_nonneg measureReal_nonneg (hf_pos t htT).le) hB₀.le).trans_eq (by ring)
      · simpa using div_nonneg hB₀.le (hf_pos t htT).le)
  have houter_small : ∀ᶠ t in atTop, ∫ ω in {ω | M < R ω}, |F t ω| ∂P < ε / 2 := by
    have hbig := tendsto_prob_rpow_div_rv_zero hR_meas hR_nn hβ hγ hR_int hf_meas hrv
      (div_pos one_pos hT)
    filter_upwards [eventually_ge_atTop (max (M * T) 1),
      (hbig.const_mul B₀).eventually (Iio_mem_nhds (by rw [mul_zero]; positivity :
        B₀ * 0 < ε / 4))] with t ht1 ht_big
    have htT : T ≤ t := (le_max_left _ _).trans ht1 |>.trans' (le_mul_of_one_le_left hT.le hM1)
    have hF_int := hF_int_of_ge t htT
    have hsplit : {ω | M < R ω} = {ω | M < R ω ∧ R ω ≤ t / T} ∪ {ω | t / T < R ω} := by
      ext ω; simp only [mem_ofPred_eq, mem_union]; constructor
      · intro h; by_cases h2 : R ω ≤ t / T <;> [exact Or.inl ⟨h, h2⟩; exact Or.inr (not_le.mp h2)]
      · rintro (⟨h, _⟩ | h)
        · exact h
        · exact lt_of_le_of_lt ((le_div_iff₀ hT).mpr ((le_max_left _ _).trans ht1)) h
    rw [hsplit, setIntegral_union (Set.disjoint_left.mpr fun ω (h1 : M < R ω ∧ R ω ≤ t / T)
        (h2 : t / T < R ω) ↦ not_le.mpr h2 h1.2)
      (measurableSet_lt measurable_const hR_meas) hF_int.abs.integrableOn hF_int.abs.integrableOn]
    have hp1 : ∫ ω in {ω | M < R ω ∧ R ω ≤ t / T}, |F t ω| ∂P < ε / 4 := by
      refine (setIntegral_mono_on hF_int.abs.integrableOn
        (hR_int.const_mul (B₀ * A * M ^ (β + δ - γ))).integrableOn
        ((measurableSet_lt measurable_const hR_meas).inter
          (measurableSet_le hR_meas measurable_const))
        fun ω ⟨hRM, hRtT⟩ ↦ ?_).trans_lt ((setIntegral_le_integral
          (hR_int.const_mul (B₀ * A * M ^ (β + δ - γ)))
          (ae_of_all P fun ω ↦ mul_nonneg (by positivity) (Real.rpow_nonneg (hR_nn ω) γ))).trans_lt
          (by rw [integral_const_mul]; exact hM_t2))
      have hR_pos : 0 < R ω := hM_pos.trans hRM
      have htR : T ≤ t / R ω := (le_div_iff₀ hR_pos).mpr (by
        have h1 := mul_le_mul_of_nonneg_left hRtT hT.le
        rwa [mul_div_cancel₀ t hT.ne'] at h1)
      have hpot1 := potter_ratio_div_le hT htT hR_pos htR hpot
      rw [max_eq_right (Real.rpow_le_rpow_of_exponent_le (hM1.trans hRM.le) (by linarith))] at hpot1
      have hpow_g : (R ω) ^ (β + δ) ≤ M ^ (β + δ - γ) * (R ω) ^ γ := by
        have hle := Real.rpow_le_rpow_of_nonpos hM_pos hRM.le (by linarith : β + δ - γ ≤ 0)
        have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hR_pos.le γ)
        rwa [← Real.rpow_add hR_pos, sub_add_cancel] at hmul
      dsimp only [F]; simp only [hR_pos, ↓reduceIte]
      rw [abs_mul, abs_of_nonneg (div_nonneg (hf_pos _ htR).le (hf_pos t htT).le)]
      calc |G ω| * (f (t / R ω) / f t)
          ≤ B₀ * (A * (R ω) ^ (β + δ)) := mul_le_mul (hG_bdd' ω) (hpot1.trans_eq <| by
            rw [mul_assoc, ← Real.rpow_add hR_pos]) (div_nonneg (hf_pos _ htR).le (hf_pos t htT).le)
            hB₀.le
        _ ≤ B₀ * (A * (M ^ (β + δ - γ) * (R ω) ^ γ)) := by gcongr
        _ = B₀ * A * M ^ (β + δ - γ) * (R ω) ^ γ := by ring
    have hp2 : ∫ ω in {ω | t / T < R ω}, |F t ω| ∂P < ε / 4 := by
      have h1 : ∫ ω in {ω | t / T < R ω}, |F t ω| ∂P ≤
          ∫ _ in {ω | t / T < R ω}, (B₀ / f t) ∂P :=
        setIntegral_mono_on hF_int.abs.integrableOn (integrableOn_const (hs := measure_ne_top P _))
          (measurableSet_lt measurable_const hR_meas) fun ω _ ↦ by
          dsimp only [F]; split_ifs
          · rw [abs_mul, abs_of_nonneg (div_nonneg measureReal_nonneg (hf_pos t htT).le)]
            exact (mul_le_mul (hG_bdd' ω) (div_le_div_of_nonneg_right
              (measureReal_mono (subset_univ _) |>.trans_eq probReal_univ) (hf_pos t htT).le)
              (div_nonneg measureReal_nonneg (hf_pos t htT).le) hB₀.le).trans_eq (by ring)
          · simpa using div_nonneg hB₀.le (hf_pos t htT).le
      rw [setIntegral_const, smul_eq_mul, mul_comm, div_mul_eq_mul_div, mul_div_assoc] at h1
      refine h1.trans_lt ?_
      have hset : {ω | t / T < R ω} = {ω | 1 / T * t < R ω} := by
        ext ω; simp only [mem_ofPred_eq]; rw [show t / T = 1 / T * t by ring]
      rwa [hset]
    linarith
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop T,
    eventually_atTop.mpr (Metric.tendsto_atTop.mp hΦ_lim (ε / 4) (by positivity)),
    houter_small] with t ht_pos htT hΦ_close hout
  rw [Real.dist_eq, hrew t ht_pos]
  rw [Real.dist_eq] at hΦ_close
  have hM_le_m : MeasurableSet {ω | R ω ≤ M} := measurableSet_le hR_meas measurable_const
  have hcompl_eq : {ω | R ω ≤ M}ᶜ = {ω | M < R ω} := by ext ω; simp
  rw [← integral_add_compl hM_le_m (hF_int_of_ge t htT), hcompl_eq,
    ← integral_indicator hM_le_m, ← integral_add_compl hM_le_m hlim_int, hcompl_eq]
  have htail_F : |∫ ω in {ω | M < R ω}, F t ω ∂P| < ε / 2 := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (f := F t)).trans_lt
        (by simpa only [Real.norm_eq_abs] using hout)
  have htail_lim_bd : |∫ ω in {ω | M < R ω}, (R ω) ^ β * G ω ∂P| < ε / 4 := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (f := fun ω ↦ (R ω) ^ β * G ω)).trans_lt
        (by simpa only [Real.norm_eq_abs] using hM_lim1)
  change |((∫ ω, Φ t ω ∂P) + ∫ ω in {ω | M < R ω}, F t ω ∂P) -
      ((∫ ω in {ω | R ω ≤ M}, (R ω) ^ β * G ω ∂P) +
        ∫ ω in {ω | M < R ω}, (R ω) ^ β * G ω ∂P)| < ε
  have htri := abs_add_le ((∫ ω, Φ t ω ∂P) - ∫ ω in {ω | R ω ≤ M}, (R ω) ^ β * G ω ∂P)
    ((∫ ω in {ω | M < R ω}, F t ω ∂P) - ∫ ω in {ω | M < R ω}, (R ω) ^ β * G ω ∂P)
  have htri2 := abs_sub (∫ ω in {ω | M < R ω}, F t ω ∂P)
    (∫ ω in {ω | M < R ω}, (R ω) ^ β * G ω ∂P)
  rw [show (∫ ω, Φ t ω ∂P) + ∫ ω in {ω | M < R ω}, F t ω ∂P -
      (∫ ω in {ω | R ω ≤ M}, (R ω) ^ β * G ω ∂P +
        ∫ ω in {ω | M < R ω}, (R ω) ^ β * G ω ∂P) =
      ((∫ ω, Φ t ω ∂P) - ∫ ω in {ω | R ω ≤ M}, (R ω) ^ β * G ω ∂P) +
        ((∫ ω in {ω | M < R ω}, F t ω ∂P) -
          ∫ ω in {ω | M < R ω}, (R ω) ^ β * G ω ∂P) by ring]
  linarith

/-- Probability instance for `ProbabilityTheory.garchSpectralMeasure`. -/
theorem isProbabilityMeasure_garchSpectralMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {α₁ β₁ α : ℝ} (hα : 0 < α) {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) {m : ℕ}
    (hR_int : Integrable (fun ω ↦ ‖garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * α)) P) :
    IsProbabilityMeasure (garchSpectralMeasure α₁ β₁ α ξ P m) := by
  let R := garchScaleVec α₁ β₁ ξ m
  set Z : ℝ := ∫ ω, ‖R ω‖ ^ (2 * α) ∂P
  have hZ_ge : 1 ≤ Z := by
    have h1 : ∫ _ : Ω, (1 : ℝ) ∂P ≤ Z := integral_mono (integrable_const 1) hR_int fun ω ↦
      Real.one_le_rpow (one_le_norm_garchScaleVec α₁ β₁ ξ m ω) (by linarith)
    simpa [Measure.real] using h1
  have hZ_pos : 0 < Z := zero_lt_one.trans_le hZ_ge
  have hg_meas : Measurable (fun ω ↦ ‖R ω‖⁻¹ • R ω) :=
    (measurable_garchScaleVec α₁ β₁ hξ_meas m).norm.inv.smul
      (measurable_garchScaleVec α₁ β₁ hξ_meas m)
  refine ⟨?_⟩
  rw [garchSpectralMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply hg_meas MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hR_int (ae_of_all P fun ω ↦
      Real.rpow_nonneg (norm_nonneg _) _),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le), inv_mul_cancel₀ hZ_pos.ne', ENNReal.ofReal_one]

/-- Integration formula against `ProbabilityTheory.garchSpectralMeasure` for any measurable test
function `φ : (Fin (2 * m + 1) → ℝ) → ℝ`. -/
theorem integral_garchSpectralMeasure {P : Measure Ω}
    {α₁ β₁ α : ℝ} {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) {m : ℕ}
    (hR_int : Integrable (fun ω ↦ ‖garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * α)) P)
    {φ : (Fin (2 * m + 1) → ℝ) → ℝ} (hφ_meas : Measurable φ) :
    ∫ θ, φ θ ∂(garchSpectralMeasure α₁ β₁ α ξ P m) =
      (∫ ω, ‖garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * α) ∂P)⁻¹ *
        ∫ ω, ‖garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * α) *
          φ (‖garchScaleVec α₁ β₁ ξ m ω‖⁻¹ • garchScaleVec α₁ β₁ ξ m ω) ∂P := by
  let R := garchScaleVec α₁ β₁ ξ m
  let g : Ω → Fin (2 * m + 1) → ℝ := fun ω ↦ ‖R ω‖⁻¹ • R ω
  have hg_meas : Measurable g :=
    (measurable_garchScaleVec α₁ β₁ hξ_meas m).norm.inv.smul
      (measurable_garchScaleVec α₁ β₁ hξ_meas m)
  let w : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (‖R ω‖ ^ (2 * α))
  have hw_meas : Measurable w :=
    ((measurable_garchScaleVec α₁ β₁ hξ_meas m).norm.pow_const _).ennreal_ofReal
  have : IsFiniteMeasure (P.withDensity w) := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable hR_int.1
      (ae_of_all P fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).mpr hR_int)
  rw [garchSpectralMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal
    (inv_nonneg.mpr (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)),
    smul_eq_mul, integral_map hg_meas.aemeasurable hφ_meas.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (ae_of_all P fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1; refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  simp [w, g, R, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _), smul_eq_mul]

private lemma norm_unit_sub_unit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} (hv : 0 < ‖v‖) (huv : ‖u - v‖ < ‖v‖) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ / ‖v‖ := by
  have h1 : ‖v‖ - ‖u‖ ≤ ‖u - v‖ := (norm_sub_norm_le v u).trans_eq (norm_sub_rev v u)
  have hu : 0 < ‖u‖ := by linarith
  have heq : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = ‖v‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • u := by
    rw [smul_sub, sub_smul]; abel
  have h2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u‖ = |‖v‖ - ‖u‖| / ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, show ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) by
      field_simp [hu.ne', hv.ne'], abs_div, abs_mul, abs_of_pos hu, abs_of_pos hv]
    field_simp [hu.ne', hv.ne']
  calc ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖
      ≤ ‖‖v‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • u‖ := by rw [heq]; exact norm_add_le _ _
    _ = ‖u - v‖ / ‖v‖ + |‖v‖ - ‖u‖| / ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), inv_mul_eq_div, h2]
    _ ≤ ‖u - v‖ / ‖v‖ + ‖u - v‖ / ‖v‖ := by
        gcongr; exact (abs_norm_sub_norm_le v u).trans_eq (norm_sub_rev v u)
    _ = 2 * ‖u - v‖ / ‖v‖ := by ring

/-- **Multivariate regular variation for GARCH(1,1) blocks (following Basrak–Davis–Mikosch (2002)
and Mikosch–Rezapour (2013))**: for every `x > 0` and every bounded continuous function
`φ : (Fin (2 * m + 1) → ℝ) → ℝ`,
`(∫_{x * t < ‖Z^m‖} φ(Z^m / ‖Z^m‖) ∂P) / P.real {t < Z₀} → x^{-2α} E[‖R^m‖^{2α} φ(R^m / ‖R^m‖)]`.
-/
theorem tendsto_garchBlock_div_tail {P : Measure Ω} {α₀ α₁ β₁ α κ₀ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hα : 0 < α) (hκ₀ : α < κ₀)
    {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
    (haesum : ∀ᵐ ω ∂P, ∀ v : ℤ, Summable (fun k : ℕ ↦
      ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ)) ω))
    (hrv : Asymptotics.IsRegularlyVarying
      (fun t ↦ P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω}) (-(2 * α)))
    (m : ℕ) {x : ℝ} (hx : 0 < x)
    {φ : (Fin (2 * m + 1) → ℝ) → ℝ} (hφ_cont : Continuous φ)
    {B : ℝ} (hφ_bdd : ∀ θ, |φ θ| ≤ B) :
    Tendsto (fun t : ℝ ↦
        (∫ ω in {ω | x * t < ‖garchBlock α₀ α₁ β₁ ξ m ω‖},
          φ (‖garchBlock α₀ α₁ β₁ ξ m ω‖⁻¹ • garchBlock α₀ α₁ β₁ ξ m ω) ∂P) /
          P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω})
      atTop (𝓝 (x ^ (-(2 * α)) *
        ∫ ω, ‖garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * α) *
          φ (‖garchScaleVec α₁ β₁ ξ m ω‖⁻¹ • garchScaleVec α₁ β₁ ξ m ω) ∂P)) := by
  have := hξ_ind.isProbabilityMeasure
  let X := garchVol α₀ α₁ β₁ ξ (-(m : ℤ))
  let R := garchScaleVec α₁ β₁ ξ m
  let Z := garchBlock α₀ α₁ β₁ ξ m
  let E : Ω → ℝ := fun ω ↦ ‖fun k : Fin (2 * m + 1) ↦ Real.sqrt (garchResidVec α₀ α₁ β₁ ξ m ω k)‖
  have hX_meas : Measurable X := measurable_garchVol α₀ hα₁ hβ₁.le hξ_meas _
  have hR_meas : Measurable R := measurable_garchScaleVec α₁ β₁ hξ_meas m
  have hZ_meas : Measurable Z := measurable_garchBlock α₀ hα₁ hβ₁.le hξ_meas m
  have hE_meas : Measurable E := (measurable_pi_iff.mpr fun k ↦
    ((measurable_pi_iff.mp (measurable_garchResidVec α₀ α₁ β₁ hξ_meas m)) k).sqrt).norm
  have hX_eq_f (t : ℝ) : P.real {ω | t < X ω} = P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω} := by
    have hid := (identDistrib_garchVol_shift α₀ hα₁ hβ₁.le hξ_ind hξ_id (-(m : ℤ))).comp
      (measurable_pi_apply (0 : ℤ))
    simp only [Measure.real]
    congr 1
    simpa [X, Set.preimage, Set.mem_Ioi] using hid.measure_mem_eq measurableSet_Ioi
  have hrvX : Asymptotics.IsRegularlyVarying (fun t ↦ P.real {ω | t < X ω}) (-(2 * α)) := by
    simpa only [hX_eq_f] using hrv
  have hf_meas : Measurable (fun t ↦ P.real {ω | t < X ω}) :=
    Antitone.measurable fun _ _ ht ↦ measureReal_mono fun _ hω ↦ lt_of_le_of_lt ht hω
  obtain ⟨hR_int, hE_int⟩ :=
    integrable_norm_garchScale_and_resid_rpow α₀ hα₀.le hα₁ hβ₁ hξ_meas hξ_ind hξ_id
      (by linarith : 0 < κ₀) hA_int m
  have h_ind_base := indepFun_garchVol_neg_scale_resid α₀ hα₁ hβ₁.le hξ_meas hξ_ind m
  let G₀ : Ω → ℝ := fun ω ↦ φ (‖R ω‖⁻¹ • R ω)
  have hG₀_meas : Measurable G₀ := hφ_cont.measurable.comp (hR_meas.norm.inv.smul hR_meas)
  have h_ind_R : IndepFun X (fun ω ↦ (‖R ω‖, G₀ ω)) P := h_ind_base.comp measurable_id
    (measurable_fst.norm.prodMk
      (hφ_cont.measurable.comp (measurable_fst.norm.inv.smul measurable_fst)))
  have h_breiman (y : ℝ) (hy : 0 < y) (G : Ω → ℝ) (hG_m : Measurable G)
      (h_ind_G : IndepFun X (fun ω ↦ (‖R ω‖, G ω)) P) {B₁ : ℝ} (hG_b : ∀ ω, |G ω| ≤ B₁) :
      Tendsto (fun t ↦ (∫ ω in {ω | y * t < X ω * ‖R ω‖}, G ω ∂P) / P.real {ω | t < X ω})
        atTop (𝓝 (y ^ (-(2 * α)) * ∫ ω, ‖R ω‖ ^ (2 * α) * G ω ∂P)) := by
    have heq_set (t : ℝ) : {ω | y * t < X ω * ‖R ω‖} = {ω | t < X ω * (y⁻¹ * ‖R ω‖)} := by
      ext ω; simp only [mem_ofPred_eq]
      have hmul : X ω * (y⁻¹ * ‖R ω‖) = (X ω * ‖R ω‖) / y := by ring
      rw [hmul, lt_div_iff₀ hy, mul_comm]
    simp_rw [heq_set]
    have h_ind' : IndepFun X (fun ω ↦ (y⁻¹ * ‖R ω‖, G ω)) P :=
      h_ind_G.comp measurable_id ((measurable_fst.const_mul y⁻¹).prodMk measurable_snd)
    have hR'_int : Integrable (fun ω ↦ (y⁻¹ * ‖R ω‖) ^ (2 * κ₀)) P := by
      simpa [Real.mul_rpow (inv_nonneg.mpr hy.le) (norm_nonneg _)] using
        hR_int.const_mul (y⁻¹ ^ (2 * κ₀))
    have hlim := tendsto_setIntegral_mul_div_of_isRegularlyVarying hX_meas
      (fun ω ↦ garchVol_nonneg _ _ _ _ _ _) (hR_meas.norm.const_mul y⁻¹)
      (fun ω ↦ mul_nonneg (inv_nonneg.mpr hy.le) (norm_nonneg _)) hG_m hG_b h_ind'
      (by linarith : 0 < 2 * α) (by linarith : 2 * α < 2 * κ₀) hR'_int hrvX
    have hlim_eq : ∫ ω, (y⁻¹ * ‖R ω‖) ^ (2 * α) * G ω ∂P =
        y ^ (-(2 * α)) * ∫ ω, ‖R ω‖ ^ (2 * α) * G ω ∂P := by
      simp_rw [Real.mul_rpow (inv_nonneg.mpr hy.le) (norm_nonneg _), Real.inv_rpow hy.le,
        ← Real.rpow_neg hy.le, mul_assoc, integral_const_mul]
    rwa [hlim_eq] at hlim
  set L_R : ℝ := ∫ ω, ‖R ω‖ ^ (2 * α) ∂P
  have hL_R_pos : 0 < L_R := by
    have h1 : ∫ _ : Ω, (1 : ℝ) ∂P ≤ L_R := integral_mono (integrable_const 1)
      ((integrable_rpow_of_mem_Icc hR_meas.norm (fun _ ↦ norm_nonneg _) hR_int
        ⟨by linarith, by linarith⟩)) fun ω ↦
      Real.one_le_rpow (one_le_norm_garchScaleVec α₁ β₁ ξ m ω) (by linarith)
    exact zero_lt_one.trans_le (by simpa [Measure.real] using h1)
  set B₀ : ℝ := max B 1
  have hB₀ : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hφ_bdd' : ∀ θ, |φ θ| ≤ B₀ := fun θ ↦ (hφ_bdd θ).trans (le_max_left _ _)
  rw [Metric.tendsto_atTop]; intro ε hε
  set ε_sph : ℝ := ε / (4 * (x ^ (-(2 * α)) * L_R + 1))
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_sphere (0 : Fin (2 * m + 1) → ℝ) 1).uniformContinuousOn_of_continuous
      hφ_cont.continuousOn) ε_sph (by positivity)
  have hpow_cont : ContinuousAt (fun y : ℝ ↦ y ^ (-(2 * α))) x :=
    Real.continuousAt_rpow_const x (-(2 * α)) (Or.inl hx.ne')
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp (hpow_cont.eventually
    (Metric.ball_mem_nhds (x ^ (-(2 * α))) (by positivity : 0 < ε / (16 * B₀ * L_R))))
  set δ : ℝ := min (x / 2) (min (δ₁ / 2) (x * η / 4))
  have hδ : 0 < δ := lt_min (half_pos hx) (lt_min (half_pos hδ₁) (by positivity))
  have hxmδ : 0 < x - δ := by linarith [min_le_left (x / 2) (min (δ₁ / 2) (x * η / 4))]
  have h_breiman_main := h_breiman x hx G₀ hG₀_meas h_ind_R (fun ω ↦ hφ_bdd' _)
  have h_ind_one : IndepFun X (fun ω ↦ (‖R ω‖, (1 : ℝ))) P :=
    h_ind_base.comp measurable_id (measurable_fst.norm.prodMk measurable_const)
  have h_breiman_lo := h_breiman (x - δ) hxmδ (fun _ ↦ 1) measurable_const h_ind_one
    (B₁ := 1) (fun _ ↦ by norm_num)
  have h_breiman_hi := h_breiman (x + δ) (by linarith) (fun _ ↦ 1) measurable_const h_ind_one
    (B₁ := 1) (fun _ ↦ by norm_num)
  have h_breiman_x1 := h_breiman x hx (fun _ ↦ 1) measurable_const h_ind_one
    (B₁ := 1) (fun _ ↦ by norm_num)
  have h_E_zero := tendsto_prob_rpow_div_rv_zero hE_meas (fun _ ↦ norm_nonneg _)
    (by linarith : 0 < 2 * α) (by linarith : 2 * α < 2 * κ₀) hE_int hf_meas hrvX hδ
  have hsymm_lim : Tendsto (fun t ↦
      B₀ * (P.real {ω | (x - δ) * t < X ω * ‖R ω‖} / P.real {ω | t < X ω} -
        P.real {ω | (x + δ) * t < X ω * ‖R ω‖} / P.real {ω | t < X ω}))
      atTop (𝓝 (B₀ * (((x - δ) ^ (-(2 * α)) - (x + δ) ^ (-(2 * α))) * L_R))) := by
    have hsub := (h_breiman_lo.sub h_breiman_hi).const_mul B₀
    have hlim_eq : B₀ * ((x - δ) ^ (-(2 * α)) * ∫ ω, ‖R ω‖ ^ (2 * α) * 1 ∂P -
        (x + δ) ^ (-(2 * α)) * ∫ ω, ‖R ω‖ ^ (2 * α) * 1 ∂P) =
        B₀ * (((x - δ) ^ (-(2 * α)) - (x + δ) ^ (-(2 * α))) * L_R) := by
      simp only [mul_one, L_R]; ring
    rw [hlim_eq] at hsub
    refine hsub.congr fun t ↦ ?_
    simp [Measure.real]
  have hsymm_bd : B₀ * (((x - δ) ^ (-(2 * α)) - (x + δ) ^ (-(2 * α))) * L_R) < ε / 4 := by
    have hδ_le : δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have d1 := hball (show x - δ ∈ Metric.ball x δ₁ by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
    have d2 := hball (show x + δ ∈ Metric.ball x δ₁ by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    simp only [mem_ofPred_eq, Real.dist_eq] at d1 d2
    have hdiff_lt : (x - δ) ^ (-(2 * α)) - (x + δ) ^ (-(2 * α)) < ε / (8 * B₀ * L_R) := by
      have hhalf : ε / (16 * B₀ * L_R) + ε / (16 * B₀ * L_R) = ε / (8 * B₀ * L_R) := by ring
      linarith [(abs_lt.mp d1).2, (abs_lt.mp d2).1]
    calc B₀ * (((x - δ) ^ (-(2 * α)) - (x + δ) ^ (-(2 * α))) * L_R)
        < B₀ * ((ε / (8 * B₀ * L_R)) * L_R) := by gcongr
      _ = ε / 8 := by field_simp [hB₀.ne', hL_R_pos.ne']
      _ < ε / 4 := by linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((hrvX.1).and (eventually_gt_atTop (0 : ℝ)))
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_gt_atTop (max T₀ 0),
    eventually_atTop.mpr (Metric.tendsto_atTop.mp h_breiman_main (ε / 4) (by positivity)),
    hsymm_lim.eventually (Iio_mem_nhds hsymm_bd),
    h_breiman_x1.eventually (Iio_mem_nhds (by simp only [mul_one]; linarith :
      x ^ (-(2 * α)) * ∫ ω, ‖R ω‖ ^ (2 * α) * 1 ∂P < x ^ (-(2 * α)) * L_R + 1)),
    (h_E_zero.const_mul (2 * B₀)).eventually (Iio_mem_nhds (by rw [mul_zero]; positivity :
      2 * B₀ * 0 < ε / 4))] with t ht ht_main ht_symm ht_x1 ht_E
  have htT₀ : T₀ ≤ t := ((le_max_left T₀ 0).trans_lt ht).le
  have ht_pos : 0 < t := (le_max_right T₀ 0).trans_lt ht
  have hft_pos : 0 < P.real {ω | t < X ω} := (hT₀ t htT₀).1
  rw [hX_eq_f t] at hft_pos
  have h_ae_pert := ae_norm_garchBlock_sub_smul_le hα₀.le hα₁ hβ₁.le haesum m
  let hZ_ind : Ω → ℝ := fun ω ↦ {ω | x * t < ‖Z ω‖}.indicator (fun ω ↦ φ (‖Z ω‖⁻¹ • Z ω)) ω
  let hR_ind : Ω → ℝ := fun ω ↦ {ω | x * t < X ω * ‖R ω‖}.indicator G₀ ω
  let S_E : Set Ω := {ω | δ * t < E ω}
  let S_X : Set Ω := {ω | x * t < X ω * ‖R ω‖}
  let S_D : Set Ω := {ω | (x - δ) * t < X ω * ‖R ω‖} \ {ω | (x + δ) * t < X ω * ‖R ω‖}
  have hS_E : MeasurableSet S_E := measurableSet_lt measurable_const hE_meas
  have hS_X : MeasurableSet S_X := measurableSet_lt measurable_const (hX_meas.mul hR_meas.norm)
  have hS_D : MeasurableSet S_D :=
    (measurableSet_lt measurable_const (hX_meas.mul hR_meas.norm)).diff
      (measurableSet_lt measurable_const (hX_meas.mul hR_meas.norm))
  have hZ_int : Integrable hZ_ind P := Integrable.of_bound
    (((hφ_cont.measurable.comp (hZ_meas.norm.inv.smul hZ_meas)).indicator
      (measurableSet_lt measurable_const hZ_meas.norm)).aestronglyMeasurable) B₀
    (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp [hZ_ind]
      by_cases hω : x * t < ‖Z ω‖
      · rw [indicator_of_mem hω]; exact hφ_bdd' _
      · rw [indicator_of_notMem hω, abs_zero]; exact hB₀.le)
  have hR_ind_int : Integrable hR_ind P := Integrable.of_bound
    ((hG₀_meas.indicator hS_X).aestronglyMeasurable) B₀ (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp [hR_ind]
      by_cases hω : x * t < X ω * ‖R ω‖
      · rw [indicator_of_mem hω]; exact hφ_bdd' _
      · rw [indicator_of_notMem hω, abs_zero]; exact hB₀.le)
  let maj : Ω → ℝ := fun ω ↦
    S_E.indicator (fun _ ↦ 2 * B₀) ω + S_X.indicator (fun _ ↦ ε_sph) ω +
      S_D.indicator (fun _ ↦ B₀) ω
  have hmaj_int : Integrable maj P :=
    ((integrableOn_const (hs := measure_ne_top P S_E)).integrable_indicator hS_E).add
      ((integrableOn_const (hs := measure_ne_top P S_X)).integrable_indicator hS_X) |>.add
      ((integrableOn_const (hs := measure_ne_top P S_D)).integrable_indicator hS_D)
  have hpt : ∀ᵐ ω ∂P, |hZ_ind ω - hR_ind ω| ≤ maj ω := by
    filter_upwards [h_ae_pert] with ω hω_pert
    have hm1 : 0 ≤ S_E.indicator (fun _ ↦ 2 * B₀) ω :=
      indicator_nonneg (fun _ _ ↦ by positivity) _
    have hm2 : 0 ≤ S_X.indicator (fun _ ↦ ε_sph) ω :=
      indicator_nonneg (fun _ _ ↦ by positivity) _
    have hm3 : 0 ≤ S_D.indicator (fun _ ↦ B₀) ω := indicator_nonneg (fun _ _ ↦ hB₀.le) _
    by_cases hE_big : δ * t < E ω
    · have h1 : |hZ_ind ω - hR_ind ω| ≤ 2 * B₀ := (abs_sub _ _).trans <| by
        have hz_b : |hZ_ind ω| ≤ B₀ := by
          dsimp [hZ_ind]
          by_cases h : x * t < ‖Z ω‖
          · rw [indicator_of_mem h]; exact hφ_bdd' _
          · rw [indicator_of_notMem h, abs_zero]; exact hB₀.le
        have hr_b : |hR_ind ω| ≤ B₀ := by
          dsimp [hR_ind]
          by_cases h : x * t < X ω * ‖R ω‖
          · rw [indicator_of_mem h]; exact hφ_bdd' _
          · rw [indicator_of_notMem h, abs_zero]; exact hB₀.le
        linarith
      dsimp only [maj]; rw [indicator_of_mem hE_big]; linarith
    · push Not at hE_big
      have hdiff_norm : ‖Z ω - X ω • R ω‖ ≤ δ * t := hω_pert.trans hE_big
      have hX_pos : 0 < X ω := lt_of_lt_of_le (Real.sqrt_pos.mpr hα₀)
        (Real.sqrt_le_sqrt (garchSqSeries_ge hα₀.le hα₁ hβ₁.le ξ _ ω))
      have hR_pos : 0 < ‖R ω‖ := zero_lt_one.trans_le (one_le_norm_garchScaleVec α₁ β₁ ξ m ω)
      have hXR_norm : ‖X ω • R ω‖ = X ω * ‖R ω‖ := by
        rw [norm_smul, Real.norm_of_nonneg hX_pos.le]
      have hXR_unit : ‖X ω • R ω‖⁻¹ • (X ω • R ω) = ‖R ω‖⁻¹ • R ω := by
        rw [hXR_norm, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hX_pos.ne', mul_one]
      have hnorm_diff_abs : |‖Z ω‖ - X ω * ‖R ω‖| ≤ δ * t := by
        rw [← hXR_norm]; exact (abs_norm_sub_norm_le _ _).trans hdiff_norm
      by_cases hZ_gt : x * t < ‖Z ω‖ <;> by_cases hXR_gt : x * t < X ω * ‖R ω‖
      · dsimp only [hZ_ind, hR_ind, G₀]; rw [indicator_of_mem hZ_gt, indicator_of_mem hXR_gt]
        have huv : ‖Z ω - X ω • R ω‖ < ‖X ω • R ω‖ := by
          rw [hXR_norm]
          have h1 : δ * t < x * t := mul_lt_mul_of_pos_right
            (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hx)) ht_pos
          linarith
        have hunit := norm_unit_sub_unit_le (hXR_norm ▸ mul_pos hX_pos hR_pos) huv
        rw [hXR_unit, hXR_norm] at hunit
        have hη_lt : ‖‖Z ω‖⁻¹ • Z ω - ‖R ω‖⁻¹ • R ω‖ < η := by
          have h1 : 2 * ‖Z ω - X ω • R ω‖ / (X ω * ‖R ω‖) ≤ 2 * (δ * t) / (x * t) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hXR_gt.le
          have h2 : 2 * (δ * t) / (x * t) = 2 * δ / x := by field_simp [ht_pos.ne', hx.ne']
          have h3 : 2 * δ / x ≤ η / 2 := by
            have hd3 : δ ≤ x * η / 4 := (min_le_right _ _).trans (min_le_right _ _)
            rw [div_le_iff₀ hx]; linarith
          linarith
        have hZ_sph : ‖Z ω‖⁻¹ • Z ω ∈ Metric.sphere (0 : Fin (2 * m + 1) → ℝ) 1 := by
          simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos (lt_trans (by positivity) hZ_gt),
            inv_mul_cancel₀ (lt_trans (by positivity) hZ_gt).ne']
        have hR_sph : ‖R ω‖⁻¹ • R ω ∈ Metric.sphere (0 : Fin (2 * m + 1) → ℝ) 1 := by
          simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos hR_pos, inv_mul_cancel₀ hR_pos.ne']
        have hdist := huc (‖Z ω‖⁻¹ • Z ω) hZ_sph (‖R ω‖⁻¹ • R ω) hR_sph hη_lt
        rw [Real.dist_eq] at hdist
        dsimp only [maj]; rw [Set.indicator_of_mem (s := S_X) hXR_gt]; linarith
      · have hmemD : ω ∈ S_D :=
          ⟨by change (x - δ) * t < X ω * ‖R ω‖
              rw [sub_mul]; linarith [(abs_le.mp hnorm_diff_abs).2],
           by change ¬((x + δ) * t < X ω * ‖R ω‖)
              rw [add_mul]; linarith [not_lt.mp hXR_gt, mul_nonneg hδ.le ht_pos.le]⟩
        have hbd : |hZ_ind ω - hR_ind ω| ≤ B₀ := by
          dsimp [hZ_ind, hR_ind]; rw [indicator_of_mem hZ_gt, indicator_of_notMem hXR_gt, sub_zero]
          exact hφ_bdd' _
        dsimp only [maj]; rw [Set.indicator_of_mem (s := S_D) hmemD]; linarith
      · have hmemD : ω ∈ S_D :=
          ⟨by change (x - δ) * t < X ω * ‖R ω‖; rw [sub_mul]; linarith [mul_nonneg hδ.le ht_pos.le],
           by change ¬((x + δ) * t < X ω * ‖R ω‖)
              rw [add_mul]; linarith [not_lt.mp hZ_gt, (abs_le.mp hnorm_diff_abs).1]⟩
        have hbd : |hZ_ind ω - hR_ind ω| ≤ B₀ := by
          dsimp [hZ_ind, hR_ind]
          rw [indicator_of_notMem hZ_gt, indicator_of_mem hXR_gt, zero_sub, abs_neg]
          exact hφ_bdd' _
        dsimp only [maj]; rw [Set.indicator_of_mem (s := S_D) hmemD]; linarith
      · dsimp [hZ_ind, hR_ind]; rw [indicator_of_notMem hZ_gt, indicator_of_notMem hXR_gt, sub_self,
          abs_zero]; linarith
  have hint_diff : |∫ ω, hZ_ind ω ∂P - ∫ ω, hR_ind ω ∂P| ≤ ∫ ω, maj ω ∂P := by
    rw [← integral_sub hZ_int hR_ind_int]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae (hZ_int.sub hR_ind_int).norm
      hmaj_int hpt)
  have hmaj_eq : ∫ ω, maj ω ∂P =
      2 * B₀ * P.real S_E + ε_sph * P.real S_X + B₀ * P.real S_D := by
    have hi1 : Integrable (fun ω ↦ S_E.indicator (fun _ ↦ 2 * B₀) ω) P :=
      (integrableOn_const (hs := measure_ne_top P S_E)).integrable_indicator hS_E
    have hi2 : Integrable (fun ω ↦ S_X.indicator (fun _ ↦ ε_sph) ω) P :=
      (integrableOn_const (hs := measure_ne_top P S_X)).integrable_indicator hS_X
    have hi3 : Integrable (fun ω ↦ S_D.indicator (fun _ ↦ B₀) ω) P :=
      (integrableOn_const (hs := measure_ne_top P S_D)).integrable_indicator hS_D
    have hi12 : Integrable
        (fun ω ↦ S_E.indicator (fun _ ↦ 2 * B₀) ω + S_X.indicator (fun _ ↦ ε_sph) ω) P :=
      hi1.add hi2
    dsimp only [maj]
    rw [integral_add hi12 hi3, integral_add hi1 hi2,
      integral_indicator hS_E, integral_indicator hS_X, integral_indicator hS_D,
      setIntegral_const, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_comm (P.real S_E), mul_comm (P.real S_X), mul_comm (P.real S_D)]
  have hS_D_eq : P.real S_D =
      P.real {ω | (x - δ) * t < X ω * ‖R ω‖} - P.real {ω | (x + δ) * t < X ω * ‖R ω‖} := by
    have hsub : {ω | (x + δ) * t < X ω * ‖R ω‖} ⊆ {ω | (x - δ) * t < X ω * ‖R ω‖} := by
      intro ω (hω : (x + δ) * t < X ω * ‖R ω‖)
      change (x - δ) * t < X ω * ‖R ω‖
      rw [sub_mul]; rw [add_mul] at hω; linarith [mul_nonneg hδ.le ht_pos.le]
    exact measureReal_sdiff hsub (measurableSet_lt measurable_const (hX_meas.mul hR_meas.norm))
      (measure_ne_top P _)
  have hdiv_diff : |(∫ ω, hZ_ind ω ∂P) / P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω} -
      (∫ ω, hR_ind ω ∂P) / P.real {ω | t < X ω}| ≤
      (2 * B₀ * (P.real S_E / P.real {ω | t < X ω})) +
        (ε_sph * (P.real S_X / P.real {ω | t < X ω})) +
        (B₀ * (P.real S_D / P.real {ω | t < X ω})) := by
    rw [hX_eq_f t, ← sub_div, abs_div, abs_of_pos hft_pos, div_le_iff₀ hft_pos]
    refine hint_diff.trans ?_
    rw [hmaj_eq]; have : ∀ a b : ℝ, a / P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω} *
        P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω} = a := fun a _ ↦
      div_mul_cancel₀ _ hft_pos.ne'
    linarith [mul_add (2 * B₀ * (P.real S_E / P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω}) +
      ε_sph * (P.real S_X / P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω}))
      (B₀ * (P.real S_D / P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω}))
      (P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω}),
      show (2 * B₀ * (P.real S_E / P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω}) +
        ε_sph * (P.real S_X / P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω}) +
        B₀ * (P.real S_D / P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω})) *
        P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω} =
        2 * B₀ * P.real S_E + ε_sph * P.real S_X + B₀ * P.real S_D by
        field_simp [hft_pos.ne']]
  have ht_x1' : P.real S_X / P.real {ω | t < X ω} < x ^ (-(2 * α)) * L_R + 1 := by
    simpa [S_X, Measure.real] using ht_x1
  have h2 : ε_sph * (P.real S_X / P.real {ω | t < X ω}) < ε / 4 := by
    calc ε_sph * (P.real S_X / P.real {ω | t < X ω})
        < ε_sph * (x ^ (-(2 * α)) * L_R + 1) :=
          mul_lt_mul_of_pos_left ht_x1' (by positivity)
      _ = ε / 4 := by dsimp only [ε_sph]; field_simp [(by positivity :
          0 < x ^ (-(2 * α)) * L_R + 1).ne']
  have h1 : 2 * B₀ * (P.real S_E / P.real {ω | t < X ω}) < ε / 4 := by
    simpa [mul_assoc] using ht_E
  have h3 : B₀ * (P.real S_D / P.real {ω | t < X ω}) < ε / 4 := by
    rw [hS_D_eq, sub_div]; exact ht_symm
  rw [Real.dist_eq] at ht_main ⊢
  have hZ_eq : ∫ ω in {ω | x * t < ‖Z ω‖}, φ (‖Z ω‖⁻¹ • Z ω) ∂P = ∫ ω, hZ_ind ω ∂P :=
    (integral_indicator (measurableSet_lt measurable_const hZ_meas.norm)).symm
  have hR_eq : ∫ ω in {ω | x * t < X ω * ‖R ω‖}, G₀ ω ∂P = ∫ ω, hR_ind ω ∂P :=
    (integral_indicator hS_X).symm
  rw [hZ_eq]
  rw [hR_eq] at ht_main
  have htri := abs_add_le
    ((∫ ω, hZ_ind ω ∂P) / P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω} -
      (∫ ω, hR_ind ω ∂P) / P.real {ω | t < X ω})
    ((∫ ω, hR_ind ω ∂P) / P.real {ω | t < X ω} -
      x ^ (-(2 * α)) * ∫ ω, ‖R ω‖ ^ (2 * α) * G₀ ω ∂P)
  rw [show (∫ ω, hZ_ind ω ∂P) / P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω} -
      x ^ (-(2 * α)) * ∫ ω, ‖R ω‖ ^ (2 * α) * G₀ ω ∂P =
      ((∫ ω, hZ_ind ω ∂P) / P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω} -
        (∫ ω, hR_ind ω ∂P) / P.real {ω | t < X ω}) +
      ((∫ ω, hR_ind ω ∂P) / P.real {ω | t < X ω} -
        x ^ (-(2 * α)) * ∫ ω, ‖R ω‖ ^ (2 * α) * G₀ ω ∂P) by ring]
  linarith

/-- Norm-tail asymptotic `P.real {t < ‖Z^m‖} / P.real {t < Z₀} → E[‖R^m‖ ^ (2 * α)]`. -/
theorem tendsto_garchBlock_norm_div_tail {P : Measure Ω} {α₀ α₁ β₁ α κ₀ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hα : 0 < α) (hκ₀ : α < κ₀)
    {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
    (haesum : ∀ᵐ ω ∂P, ∀ v : ℤ, Summable (fun k : ℕ ↦
      ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ)) ω))
    (hrv : Asymptotics.IsRegularlyVarying
      (fun t ↦ P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω}) (-(2 * α))) (m : ℕ) :
    Tendsto (fun t : ℝ ↦ P.real {ω | t < ‖garchBlock α₀ α₁ β₁ ξ m ω‖} /
        P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω})
      atTop (𝓝 (∫ ω, ‖garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * α) ∂P)) := by
  simpa [setIntegral_const, Measure.real] using tendsto_garchBlock_div_tail hα₀ hα₁ hβ₁ hα hκ₀
    hξ_meas hξ_ind hξ_id hA_int haesum hrv m one_pos (φ := fun _ ↦ (1 : ℝ)) continuous_const
    (B := 1) (fun _ ↦ by norm_num)

/-- Normalized spectral limit
`(∫_{x * t < ‖Z^m‖} φ(Z^m / ‖Z^m‖) ∂P) / P.real {t < ‖Z^m‖} → x^{-2α} ∫ φ ∂Θ^m`. -/
theorem tendsto_garchBlock_spectral {P : Measure Ω} {α₀ α₁ β₁ α κ₀ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hβ₁ : 0 < β₁) (hα : 0 < α) (hκ₀ : α < κ₀)
    {ξ : ℤ → Ω → ℝ} (hξ_meas : ∀ u, Measurable (ξ u)) (hξ_ind : iIndepFun ξ P)
    (hξ_id : ∀ u w, IdentDistrib (ξ u) (ξ w) P P)
    (hA_int : Integrable (fun ω ↦ (garchFactor α₁ β₁ ξ 0 ω) ^ κ₀) P)
    (haesum : ∀ᵐ ω ∂P, ∀ v : ℤ, Summable (fun k : ℕ ↦
      ∏ j ∈ Finset.range (k + 1), garchFactor α₁ β₁ ξ (v - 1 - (j : ℤ)) ω))
    (hrv : Asymptotics.IsRegularlyVarying
      (fun t ↦ P.real {ω | t < garchVol α₀ α₁ β₁ ξ 0 ω}) (-(2 * α)))
    (m : ℕ) {x : ℝ} (hx : 0 < x)
    {φ : (Fin (2 * m + 1) → ℝ) → ℝ} (hφ_cont : Continuous φ)
    {B : ℝ} (hφ_bdd : ∀ θ, |φ θ| ≤ B) :
    Tendsto (fun t : ℝ ↦
        (∫ ω in {ω | x * t < ‖garchBlock α₀ α₁ β₁ ξ m ω‖},
          φ (‖garchBlock α₀ α₁ β₁ ξ m ω‖⁻¹ • garchBlock α₀ α₁ β₁ ξ m ω) ∂P) /
          P.real {ω | t < ‖garchBlock α₀ α₁ β₁ ξ m ω‖})
      atTop (𝓝 (x ^ (-(2 * α)) * ∫ θ, φ θ ∂(garchSpectralMeasure α₁ β₁ α ξ P m))) := by
  have := hξ_ind.isProbabilityMeasure
  obtain ⟨hR_int, _⟩ := integrable_norm_garchScale_and_resid_rpow α₀ hα₀.le hα₁ hβ₁ hξ_meas
    hξ_ind hξ_id (by linarith) hA_int m
  have hR_int2α : Integrable (fun ω ↦ ‖garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * α)) P :=
    integrable_rpow_of_mem_Icc (measurable_garchScaleVec α₁ β₁ hξ_meas m).norm
      (fun _ ↦ norm_nonneg _) hR_int ⟨by linarith, by linarith⟩
  set L_R : ℝ := ∫ ω, ‖garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * α) ∂P
  have hL_R_pos : 0 < L_R := by
    have h1 : ∫ _ : Ω, (1 : ℝ) ∂P ≤ L_R := integral_mono (integrable_const 1) hR_int2α fun ω ↦
      Real.one_le_rpow (one_le_norm_garchScaleVec α₁ β₁ ξ m ω) (by linarith)
    exact zero_lt_one.trans_le (by simpa [Measure.real] using h1)
  have hdiv := (tendsto_garchBlock_div_tail hα₀ hα₁ hβ₁ hα hκ₀ hξ_meas hξ_ind hξ_id hA_int
    haesum hrv m hx hφ_cont hφ_bdd).div (tendsto_garchBlock_norm_div_tail hα₀ hα₁ hβ₁ hα hκ₀
      hξ_meas hξ_ind hξ_id hA_int haesum hrv m) hL_R_pos.ne'
  rw [integral_garchSpectralMeasure hξ_meas hR_int2α hφ_cont.measurable]
  have hlim_eq : x ^ (-(2 * α)) *
      (∫ ω, ‖garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * α) *
        φ (‖garchScaleVec α₁ β₁ ξ m ω‖⁻¹ • garchScaleVec α₁ β₁ ξ m ω) ∂P) / L_R =
      x ^ (-(2 * α)) * (L_R⁻¹ * ∫ ω, ‖garchScaleVec α₁ β₁ ξ m ω‖ ^ (2 * α) *
        φ (‖garchScaleVec α₁ β₁ ξ m ω‖⁻¹ • garchScaleVec α₁ β₁ ξ m ω) ∂P) := by ring
  rw [← hlim_eq]
  refine hdiv.congr' ?_
  filter_upwards [hrv.1, (tendsto_garchBlock_norm_div_tail hα₀ hα₁ hβ₁ hα hκ₀ hξ_meas hξ_ind hξ_id
    hA_int haesum hrv m).eventually (Ioi_mem_nhds (by linarith : L_R / 2 < L_R))] with t ht1 ht2
  have ht_pos : 0 < P.real {ω | t < ‖garchBlock α₀ α₁ β₁ ξ m ω‖} := by
    by_contra! hle
    have h0 : P.real {ω | t < ‖garchBlock α₀ α₁ β₁ ξ m ω‖} = 0 := le_antisymm hle measureReal_nonneg
    rw [h0, zero_div] at ht2; linarith
  dsimp only [Pi.div_apply]
  field_simp [ht1.ne', ht_pos.ne']

end MultivariateRV

end ProbabilityTheory
