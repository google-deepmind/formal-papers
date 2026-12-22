module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WholeLineMartingale
import PaperLib.Probability.SingularSPDE.WholeLineSHE.DuhamelCutoff
import PaperLib.Probability.SingularSPDE.WholeLineSHE.DuhamelMollify
import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MartingaleNoise
import PaperLib.Probability.SingularSPDE.WholeLineSHE.NarrowWedgeLaw
import PaperLib.Probability.SingularSPDE.WholeLineSHE.PosMartingale
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift

/-!
# Narrow-Wedge Bertini–Giacomin Martingale Problem to Mild SHE Equivalence

This module completes weak-to-mild equivalence and path-law uniqueness for the narrow-wedge
Bertini–Giacomin martingale problem (`narrowWedgeSheMartingale_law_unique`) and re-exports
`wholeLineSheMartingale_law_unique` from `WholeLineMartingale`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace ProbabilityTheory

/-! ### 1. Narrow-Wedge Analytic Helpers -/

section NarrowWedgeHelpers

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma integrableOn_Ioo_prod_rpow_neg_half {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (√((t - s) * s))⁻¹) (Ioo 0 t) volume := by
  obtain ⟨hsub, hid⟩ := integrableOn_Ioo_rpow_neg_half ht
  have hdom : IntegrableOn (fun s : ℝ ↦
      (√(t / 2))⁻¹ * ((t - s) ^ (-(1 / 2 : ℝ)) + s ^ (-(1 / 2 : ℝ)))) (Ioo 0 t) volume :=
    (hsub.add hid).const_mul _
  refine hdom.mono'
    ((((continuous_const.sub continuous_id).mul
      continuous_id).sqrt.measurable.inv).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hs_pos : 0 < s := hs.1
  have hts_pos : 0 < t - s := sub_pos.mpr hs.2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.sqrt_mul hts_pos.le, mul_inv]
  have hr1 : (√(t - s))⁻¹ = (t - s) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hts_pos.le, ← Real.sqrt_eq_rpow]
  have hr2 : (√s)⁻¹ = s ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hs_pos.le, ← Real.sqrt_eq_rpow]
  rw [hr1, hr2]
  by_cases hle : s ≤ t / 2
  · have hge : t / 2 ≤ t - s := by linarith
    have hinv : (t - s) ^ (-(1 / 2 : ℝ)) ≤ (√(t / 2))⁻¹ := by
      rw [← hr1]; exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt hge)
    have hnn1 : 0 ≤ (t - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hts_pos.le _
    have hnn2 : 0 ≤ s ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hs_pos.le _
    calc (t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))
        ≤ (√(t / 2))⁻¹ * s ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hinv hnn2
      _ ≤ (√(t / 2))⁻¹ * ((t - s) ^ (-(1 / 2 : ℝ)) + s ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hnn1) (by positivity)
  · have hge : t / 2 ≤ s := le_of_not_ge hle
    have hinv : s ^ (-(1 / 2 : ℝ)) ≤ (√(t / 2))⁻¹ := by
      rw [← hr2]; exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt hge)
    have hnn1 : 0 ≤ (t - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hts_pos.le _
    have hnn2 : 0 ≤ s ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hs_pos.le _
    calc (t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))
        ≤ (t - s) ^ (-(1 / 2 : ℝ)) * (√(t / 2))⁻¹ := mul_le_mul_of_nonneg_left hinv hnn1
      _ = (√(t / 2))⁻¹ * (t - s) ^ (-(1 / 2 : ℝ)) := mul_comm _ _
      _ ≤ (√(t / 2))⁻¹ * ((t - s) ^ (-(1 / 2 : ℝ)) + s ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnn2) (by positivity)

private lemma sq_setIntegral_Icc_le {A : ℝ} (hA : 0 < A) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ y in Icc (-A) A, f y) ^ 2 ≤ (2 * A) * ∫ y in Icc (-A) A, (f y) ^ 2 := by
  have hint_abs : IntegrableOn (fun y ↦ |f y|) (Icc (-A) A) volume :=
    hf.abs.continuousOn.integrableOn_Icc
  have hint_sq : IntegrableOn (fun y ↦ (f y) ^ 2) (Icc (-A) A) volume :=
    (hf.pow 2).continuousOn.integrableOn_Icc
  set M : ℝ := ∫ y in Icc (-A) A, (f y) ^ 2
  have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have habs_le : ∫ y in Icc (-A) A, |f y| ≤ √((2 * A) * M) := by
    set u : ℝ := √(M / (2 * A))
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (M / (2 * A))) with hu0 | hu_pos
    · have hM0 : M = 0 := by
        have hsq := Real.sq_sqrt (div_nonneg hM_nn (by positivity : 0 ≤ 2 * A))
        rw [← hu0, zero_pow two_ne_zero] at hsq
        exact (div_eq_zero_iff.mp hsq.symm).resolve_right (by positivity)
      have hae0 := (setIntegral_eq_zero_iff_of_nonneg_ae
        (.of_forall fun _ ↦ sq_nonneg _) hint_sq).mp hM0
      have h0 : ∫ y in Icc (-A) A, |f y| = 0 :=
        integral_eq_zero_of_ae (hae0.mono fun y hy ↦ by simp [sq_eq_zero_iff.mp hy])
      rw [h0, hM0, mul_zero, Real.sqrt_zero]
    · have hpt : ∀ y, 2 * u * |f y| ≤ u ^ 2 + (f y) ^ 2 := fun y ↦ by
        have := sq_nonneg (u - |f y|); rw [sub_sq, sq_abs] at this; linarith
      have hint := setIntegral_mono_on (hint_abs.const_mul (2 * u))
        ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hint_sq)
        measurableSet_Icc fun y _ ↦ hpt y
      simp only [Pi.add_apply] at hint
      rw [integral_const_mul, integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hint_sq, setIntegral_const, Measure.real_def, Real.volume_Icc,
        show A - -A = 2 * A by ring, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hint
      have husq : u ^ 2 = M / (2 * A) :=
        Real.sq_sqrt (div_nonneg hM_nn (by positivity : 0 ≤ 2 * A))
      have h2Au : (2 * A) * u ^ 2 = M := by
        rw [husq]; field_simp [(by positivity : (2 * A) ≠ 0)]
      have hle1 : ∫ y in Icc (-A) A, |f y| ≤ M / u := by
        rw [le_div_iff₀ hu_pos]; nlinarith
      refine hle1.trans (le_of_eq ?_)
      rw [show M / u = √((2 * A) * M) by
        dsimp only [u]
        rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * A), Real.sqrt_div hM_nn]
        have h1 : √(2 * A) ≠ 0 := by positivity
        have h2 : √M ≠ 0 := by
          intro h0; have : u = 0 := by
            dsimp only [u]; rw [Real.sqrt_div hM_nn, h0, zero_div]
          linarith
        have hsqM : √M ^ 2 = M := Real.sq_sqrt hM_nn
        field_simp [h1, h2]; nlinarith [hsqM]]
  have h1 : |∫ y in Icc (-A) A, f y| ≤ √((2 * A) * M) :=
    abs_integral_le_integral_abs.trans habs_le
  calc (∫ y in Icc (-A) A, f y) ^ 2
      = |∫ y in Icc (-A) A, f y| ^ 2 := (sq_abs _).symm
    _ ≤ (√((2 * A) * M)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (2 * A) * M := Real.sq_sqrt (by positivity)

private lemma memLp_lineSpatialPairing_of_bdd {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → C(ℝ, ℝ)} (hFm : Measurable F) {M : ℝ} (hM : 0 ≤ M)
    (hFbd : ∀ y : ℝ, MemLp (fun om ↦ F om y) 2 μ ∧ ∫ om, (F om y) ^ 2 ∂μ ≤ M)
    {φ : ℝ → ℝ} (hφc : Continuous φ) (hsupp : HasCompactSupport φ) :
    MemLp (fun om ↦ lineSpatialPairing (F om) φ) 2 μ := by
  obtain ⟨R, hR_pos, hR0⟩ := exists_support_radius hsupp
  obtain ⟨B, hB⟩ := hφc.bounded_above_of_compact_support hsupp
  let B0 : ℝ := max B 0
  have hmeas_p : Measurable (fun p : ℝ × Ω ↦ F p.2 p.1 * φ p.1) :=
    ((continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
      ((hFm.comp measurable_snd).prodMk measurable_fst)).mul (hφc.measurable.comp measurable_fst)
  have hpair_eq : ∀ om, lineSpatialPairing (F om) φ = ∫ y in Icc (-R) R, F om y * φ y := fun om ↦ by
    rw [lineSpatialPairing_def, ← integral_indicator measurableSet_Icc]
    congr 1; ext y
    by_cases hy : y ∈ Icc (-R) R
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, hR0 y (lt_of_not_ge fun h ↦ hy (abs_le.mp h)), mul_zero]
  have hmeas : Measurable (fun om ↦ lineSpatialPairing (F om) φ) := by
    have heq : (fun om ↦ lineSpatialPairing (F om) φ) = fun om ↦ ∫ y,
        ((Icc (-R) R ×ˢ (univ : Set Ω)).indicator fun p : ℝ × Ω ↦ F p.2 p.1 * φ p.1) (y, om) := by
      ext om; rw [hpair_eq om, ← integral_indicator measurableSet_Icc]
      congr 1; ext y; by_cases hy : y ∈ Icc (-R) R <;> simp [hy]
    rw [heq]
    exact (hmeas_p.indicator
      (measurableSet_Icc.prod MeasurableSet.univ)).stronglyMeasurable.integral_prod_left'.measurable
  have hlint : ∫⁻ om, ENNReal.ofReal ((lineSpatialPairing (F om) φ) ^ 2) ∂μ ≤
      ENNReal.ofReal ((2 * R) ^ 2 * B0 ^ 2 * M) := by
    have hpt : ∀ om, ENNReal.ofReal ((lineSpatialPairing (F om) φ) ^ 2) ≤
        ENNReal.ofReal ((2 * R) * B0 ^ 2) *
          ∫⁻ y in Icc (-R) R, ENNReal.ofReal ((F om y) ^ 2) := fun om ↦ by
      rw [hpair_eq om]
      have hsq1 := sq_setIntegral_Icc_le (by linarith : 0 < R) ((F om).continuous.mul hφc)
      have hsq2 : ∫ y in Icc (-R) R, (F om y * φ y) ^ 2 ≤
          B0 ^ 2 * ∫ y in Icc (-R) R, (F om y) ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (((F om).continuous.mul hφc).pow 2).continuousOn.integrableOn_Icc
          (((F om).continuous.pow 2).continuousOn.integrableOn_Icc.const_mul _)
          measurableSet_Icc fun y _ ↦ ?_
        have hφ_le : |φ y| ≤ B0 := (by simpa [Real.norm_eq_abs] using hB y : |φ y| ≤ B).trans
          (le_max_left _ _)
        have hφ_sq : φ y ^ 2 ≤ B0 ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hφ_le 2
        calc (F om y * φ y) ^ 2 = φ y ^ 2 * (F om y) ^ 2 := by ring
          _ ≤ B0 ^ 2 * (F om y) ^ 2 := mul_le_mul_of_nonneg_right hφ_sq (sq_nonneg _)
      have hle : (∫ y in Icc (-R) R, F om y * φ y) ^ 2 ≤
          ((2 * R) * B0 ^ 2) * ∫ y in Icc (-R) R, (F om y) ^ 2 := by
        calc _ ≤ (2 * R) * (B0 ^ 2 * ∫ y in Icc (-R) R, (F om y) ^ 2) :=
              hsq1.trans (mul_le_mul_of_nonneg_left hsq2 (by positivity))
          _ = _ := by ring
      have hFsq : IntegrableOn (fun y ↦ (F om y) ^ 2) (Icc (-R) R) volume :=
        ((F om).continuous.pow 2).continuousOn.integrableOn_Icc
      refine (ENNReal.ofReal_le_ofReal hle).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity),
        ofReal_integral_eq_lintegral_ofReal hFsq (.of_forall fun _ ↦ sq_nonneg _)]
    have hsw : AEMeasurable
        (Function.uncurry fun (om : Ω) (y : ℝ) ↦ ENNReal.ofReal ((F om y) ^ 2))
        (μ.prod (volume.restrict (Icc (-R) R))) :=
      ((((continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
        ((hFm.comp measurable_fst).prodMk measurable_snd)).pow_const 2).ennreal_ofReal).aemeasurable
    calc ∫⁻ om, ENNReal.ofReal ((lineSpatialPairing (F om) φ) ^ 2) ∂μ
        ≤ ∫⁻ om, (ENNReal.ofReal ((2 * R) * B0 ^ 2) *
            ∫⁻ y in Icc (-R) R, ENNReal.ofReal ((F om y) ^ 2)) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal ((2 * R) * B0 ^ 2) *
            ∫⁻ om, (∫⁻ y in Icc (-R) R, ENNReal.ofReal ((F om y) ^ 2)) ∂μ :=
          lintegral_const_mul _ (Measurable.lintegral_prod_left
            (((continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
              ((hFm.comp measurable_snd).prodMk measurable_fst)).pow_const 2 |>.ennreal_ofReal))
      _ = ENNReal.ofReal ((2 * R) * B0 ^ 2) *
            ∫⁻ y in Icc (-R) R, ∫⁻ om, ENNReal.ofReal ((F om y) ^ 2) ∂μ := by
          congr 1; exact lintegral_lintegral_swap hsw
      _ ≤ ENNReal.ofReal ((2 * R) * B0 ^ 2) * ∫⁻ _ in Icc (-R) R, ENNReal.ofReal M := by
          gcongr with y
          rw [← ofReal_integral_eq_lintegral_ofReal (hFbd y).1.integrable_sq
            (.of_forall fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hFbd y).2
      _ = ENNReal.ofReal ((2 * R) ^ 2 * B0 ^ 2 * M) := by
          rw [setLIntegral_const, Real.volume_Icc, show R - -R = 2 * R by ring,
            ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  exact memLp_two_of_lintegral_sq_le hmeas.aestronglyMeasurable
    (hlint.trans_lt ENNReal.ofReal_lt_top)

end NarrowWedgeHelpers

/-! ### 3. Narrow-Wedge Martingale Problem to Mild SHE and Law Uniqueness -/

section NarrowWedgeMartingaleToMild

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma duhamel_nw_init_L1 {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ_meas : Measurable Z)
    (hZ_bd : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ M * lineHeatKernel α s.val y ^ 2)
    (hZ_unif : ∀ (s : Ioc (0 : ℝ) T) {r : ℝ}, 0 < r → r ≤ s.val → ∀ y : ℝ,
      MemLp (fun om ↦ Z om s y) 2 μ ∧
      ∫ om, (Z om s y) ^ 2 ∂μ ≤ (M * (2 * Real.pi * α * r)⁻¹) * Real.exp (0 * |y|))
    (hZ_trace : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ ↦ if h : t ∈ Ioc (0 : ℝ) T then
          ∫ om, (lineSpatialPairing (Z om ⟨t, h⟩) φ - φ 0) ^ 2 ∂μ else 0) (𝓝[>] 0) (𝓝 0))
    (t : Ioc (0 : ℝ) T) (x δ : ℝ) (hδ : 0 < δ) :
    let aseq : ℕ → ℝ := fun n ↦ t.val / ((n : ℝ) + 2)
    have ha_pos : ∀ n, 0 < aseq n := fun n ↦ by
      have : 0 < t.val := t.property.1; dsimp only [aseq]; positivity
    have ha_lt : ∀ n, aseq n < t.val := fun n ↦ by
      have : 0 < t.val := t.property.1; dsimp only [aseq]; rw [div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
    Tendsto (fun n ↦ ∫ om,
      |(∫ y, Z om ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.property.2⟩ y *
          lineHeatKernel α (t.val + δ - aseq n) (x - y)) -
        lineHeatKernel α (t.val + δ) x| ∂μ) atTop (𝓝 0) := by
  intro aseq ha_pos ha_lt
  have ht_pos : 0 < t.val := t.property.1
  have ha_tend : Tendsto aseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcs_nw : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      ∫ om, |Z om s y| ∂μ ≤ √M * lineHeatKernel α s.val y := fun s y ↦ by
    have hle := (integral_abs_le_sqrt_integral_sq (hZ_bd s y).1).trans
      (Real.sqrt_le_sqrt (hZ_bd s y).2)
    rwa [Real.sqrt_mul hM, Real.sqrt_sq (lineHeatKernel_nonneg _ _ _)] at hle
  have hbdd_L1 : ∀ (s : Ioc (0 : ℝ) T) {g : ℝ → ℝ} {B : ℝ} (_hB : 0 ≤ B),
      Measurable g → (∀ y, |g y| ≤ B) →
      Integrable (Function.uncurry fun (y : ℝ) (om : Ω) ↦ Z om s y * g y)
        ((volume : Measure ℝ).prod μ) ∧
      ∫ om, |∫ y, Z om s y * g y| ∂μ ≤ B * √M := fun s g B hB hgm hgB ↦ by
    have hmeas_p : Measurable (Function.uncurry fun (y : ℝ) (om : Ω) ↦ Z om s y * g y) :=
      ((continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
        ((((continuous_eval_const s).measurable.comp hZ_meas).comp measurable_snd).prodMk
          measurable_fst)).mul (hgm.comp measurable_fst)
    have hlint : ∫⁻ q : ℝ × Ω, ENNReal.ofReal ‖Z q.2 s q.1 * g q.1‖
        ∂((volume : Measure ℝ).prod μ) ≤ ENNReal.ofReal (B * √M) := by
      have hm' : AEMeasurable (fun q : ℝ × Ω ↦ ENNReal.ofReal ‖Z q.2 s q.1 * g q.1‖)
          ((volume : Measure ℝ).prod μ) := hmeas_p.norm.ennreal_ofReal.aemeasurable
      rw [lintegral_prod _ hm']
      have hinner : ∀ y : ℝ, ∫⁻ om, ENNReal.ofReal ‖Z om s y * g y‖ ∂μ ≤
          ENNReal.ofReal (B * √M * lineHeatKernel α s.val y) := fun y ↦ by
        have hi := ((hZ_bd s y).1.integrable one_le_two).abs.mul_const |g y|
        have heq : (fun om ↦ ENNReal.ofReal ‖Z om s y * g y‖) =
            fun om ↦ ENNReal.ofReal (|Z om s y| * |g y|) := by
          ext om; rw [Real.norm_eq_abs, abs_mul]
        rw [heq, ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ by positivity),
          integral_mul_const]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (∫ om, |Z om s y| ∂μ) * |g y|
            ≤ (√M * lineHeatKernel α s.val y) * B :=
              mul_le_mul (hcs_nw s y) (hgB y) (abs_nonneg _)
                (mul_nonneg (Real.sqrt_nonneg _) (lineHeatKernel_nonneg _ _ _))
          _ = B * √M * lineHeatKernel α s.val y := by ring
      calc ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ‖Z om s y * g y‖ ∂μ
          ≤ ∫⁻ y : ℝ, ENNReal.ofReal (B * √M * lineHeatKernel α s.val y) := lintegral_mono hinner
        _ = ENNReal.ofReal (B * √M * ∫ y, lineHeatKernel α s.val y) := by
            rw [← integral_const_mul, ← ofReal_integral_eq_lintegral_ofReal
              ((integrable_lineHeatKernel hα s.property.1).const_mul _)
              (.of_forall fun y ↦ mul_nonneg (by positivity) (lineHeatKernel_nonneg _ _ _))]
        _ = ENNReal.ofReal (B * √M) := by rw [integral_lineHeatKernel hα s.property.1, mul_one]
    have hint : Integrable (Function.uncurry fun (y : ℝ) (om : Ω) ↦ Z om s y * g y)
        ((volume : Measure ℝ).prod μ) := by
      refine ⟨hmeas_p.aestronglyMeasurable, ?_⟩
      rw [← hasFiniteIntegral_norm_iff,
        hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ norm_nonneg _)]
      exact hlint.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hint, ?_⟩
    calc ∫ om, |∫ y, Z om s y * g y| ∂μ
        ≤ ∫ om, (∫ y, |Z om s y * g y|) ∂μ :=
          integral_mono hint.integral_prod_right.abs hint.abs.integral_prod_right
            fun _ ↦ abs_integral_le_integral_abs
      _ = ∫ y, ∫ om, |Z om s y * g y| ∂μ := (integral_integral_swap hint.abs).symm
      _ ≤ ∫ y, B * √M * lineHeatKernel α s.val y := by
          refine integral_mono hint.abs.integral_prod_left
            ((integrable_lineHeatKernel hα s.property.1).const_mul _) fun y ↦ ?_
          have heq : (fun om ↦ |Z om s y * g y|) = fun om ↦ |Z om s y| * |g y| := by
            ext om; exact abs_mul _ _
          rw [heq, integral_mul_const]
          calc (∫ om, |Z om s y| ∂μ) * |g y|
              ≤ (√M * lineHeatKernel α s.val y) * B :=
                mul_le_mul (hcs_nw s y) (hgB y) (abs_nonneg _)
                  (mul_nonneg (Real.sqrt_nonneg _) (lineHeatKernel_nonneg _ _ _))
            _ = _ := by ring
      _ = B * √M := by rw [integral_const_mul, integral_lineHeatKernel hα s.property.1, mul_one]
  let pref : ℝ := √M * (2 * Real.pi * α * (t.val + δ)) ^ (-(1 / 2 : ℝ))
  have hexp_tend : Tendsto
      (fun R : ℝ ↦ pref * Real.exp (-((R - |x|) ^ 2) / (2 * α * (t.val + δ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ (R - |x|) ^ 2 / (2 * α * (t.val + δ))) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_id.atTop_add tendsto_const_nhds)).atTop_div_const (by positivity)
    have h2 : Tendsto (fun R : ℝ ↦ Real.exp (-((R - |x|) ^ 2) / (2 * α * (t.val + δ))))
        atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
      refine this.congr fun R ↦ ?_; dsimp only [Function.comp_apply]; rw [neg_div]
    simpa using h2.const_mul pref
  obtain ⟨R, hR_ge1, hR_ge_x, hR_eps⟩ : ∃ R : ℝ, 1 ≤ R ∧ |x| + 1 ≤ R ∧
      pref * Real.exp (-((R - |x|) ^ 2) / (2 * α * (t.val + δ))) < ε / 3 := by
    have hev1 : ∀ᶠ R : ℝ in atTop, 1 ≤ R := eventually_ge_atTop 1
    have hev2 : ∀ᶠ R : ℝ in atTop, |x| + 1 ≤ R := eventually_ge_atTop (|x| + 1)
    have hev3 : ∀ᶠ R : ℝ in atTop,
        pref * Real.exp (-((R - |x|) ^ 2) / (2 * α * (t.val + δ))) < ε / 3 :=
      hexp_tend.eventually (gt_mem_nhds (by positivity))
    exact (hev1.and (hev2.and hev3)).exists
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  let φ : ℝ → ℝ := truncHeatPhi α t.val δ x R 0
  have hφ_cd : ContDiff ℝ ∞ φ := truncHeatPhi_contDiff_y hα (by positivity)
  have hφ_supp : HasCompactSupport φ := by
    have : φ = fun y ↦ cutoffChi R y * lineHeatKernel α (t.val + δ) (x - y) := by
      ext y; dsimp only [φ]; rw [truncHeatPhi_def, sub_zero]
    rw [this]; exact (cutoffChi_hasCompactSupport hR_pos).mul_right
  have hφ0 : φ 0 = lineHeatKernel α (t.val + δ) x := by
    dsimp only [φ]; rw [truncHeatPhi_def, cutoffChi_zero, one_mul, sub_zero, sub_zero]
  obtain ⟨L, hL_nn, hL⟩ := abs_lineHeatKernel_sub_le_of_ge hα hδ
  have hP1_tend : Tendsto (fun n ↦ (L * aseq n) * √M) atTop (𝓝 0) := by
    simpa using (ha_tend.const_mul L).mul_const (√M)
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hP1_tend) (ε / 3) (by positivity)
  have htr := hZ_trace φ hφ_cd hφ_supp
  have ha_within : Tendsto aseq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_tend (.of_forall fun n ↦ ha_pos n)
  have hP3_sq : Tendsto (fun n ↦ ∫ om, (lineSpatialPairing (Z om
      ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.property.2⟩) φ - φ 0) ^ 2 ∂μ) atTop (𝓝 0) := by
    refine (htr.comp ha_within).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [dite_eq_left ⟨ha_pos n, (ha_lt n).le.trans t.property.2⟩]
  have hP3_L1 : Tendsto (fun n ↦ ∫ om, |lineSpatialPairing (Z om
      ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.property.2⟩) φ - φ 0| ∂μ) atTop (𝓝 0) := by
    have hmem : ∀ n, MemLp (fun om : Ω ↦ lineSpatialPairing (Z om
        ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.property.2⟩) φ - φ 0) 2 μ := fun n ↦
      (memLp_lineSpatialPairing_of_bdd ((continuous_eval_const _).measurable.comp hZ_meas)
        (by positivity : 0 ≤ M * (2 * Real.pi * α * aseq n)⁻¹)
        (fun y ↦ by
          have h := hZ_unif ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.property.2⟩ (ha_pos n) le_rfl y
          simpa [zero_mul, Real.exp_zero, mul_one] using h)
        hφ_cd.continuous hφ_supp).sub (memLp_const _)
    exact tendsto_L1_of_tendsto_L2 hmem hP3_sq
  obtain ⟨N3, hN3⟩ := (Metric.tendsto_atTop.mp hP3_L1) (ε / 3) (by positivity)
  obtain ⟨Bφ, hBφ_bd⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_supp
  refine ⟨max N1 N3, fun n hn ↦ ?_⟩
  let sn : Ioc (0 : ℝ) T := ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.property.2⟩
  let g1 : ℝ → ℝ := fun y ↦ lineHeatKernel α (t.val + δ - aseq n) (x - y) -
    lineHeatKernel α (t.val + δ) (x - y)
  let g2 : ℝ → ℝ := fun y ↦ lineHeatKernel α (t.val + δ) (x - y) - φ y
  have hg1_m : Measurable g1 :=
    ((measurable_lineHeatKernel α).comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
      ((measurable_lineHeatKernel α).comp
        (measurable_const.prodMk (measurable_const.sub measurable_id)))
  have hg1_bd : ∀ y, |g1 y| ≤ L * aseq n := fun y ↦ by
    have h := hL (t.val + δ - aseq n) (t.val + δ) (x - y) (x - y)
      (by linarith [ha_lt n]) (by linarith)
    rw [sub_self, abs_zero, add_zero, show (t.val + δ - aseq n) - (t.val + δ) = -aseq n by ring,
      abs_neg, abs_of_pos (ha_pos n)] at h
    exact h
  have hg2_m : Measurable g2 :=
    ((measurable_lineHeatKernel α).comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
      hφ_cd.continuous.measurable
  let B2 : ℝ := (2 * Real.pi * α * (t.val + δ)) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-((R - |x|) ^ 2) / (2 * α * (t.val + δ)))
  have hg2_bd : ∀ y, |g2 y| ≤ B2 := fun y ↦ by
    have heq : g2 y = (1 - cutoffChi R y) * lineHeatKernel α (t.val + δ) (x - y) := by
      dsimp only [g2, φ]; rw [truncHeatPhi_def, sub_zero]; ring
    rw [heq, abs_mul, abs_of_nonneg (by linarith [cutoffChi_le_one R y]),
      abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
    by_cases hy : |y| ≤ R
    · rw [cutoffChi_eq_one_of_abs_le hR_pos hy, sub_self, zero_mul]; positivity
    · have hgt : R < |y| := not_le.mp hy
      have hxy : R - |x| ≤ |x - y| := by
        have : |y| - |x| ≤ |x - y| := by
          have := abs_sub_abs_le_abs_sub y x; rw [abs_sub_comm] at this; exact this
        linarith
      have hK_le : lineHeatKernel α (t.val + δ) (x - y) ≤ B2 := by
        rw [lineHeatKernel_of_pos hα (by positivity)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        rw [neg_div, neg_div, neg_le_neg_iff]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [← sq_abs (x - y)]
        exact pow_le_pow_left₀ (by linarith) hxy 2
      calc (1 - cutoffChi R y) * lineHeatKernel α (t.val + δ) (x - y)
          ≤ 1 * B2 := mul_le_mul (by linarith [cutoffChi_nonneg R y]) hK_le
              (lineHeatKernel_nonneg _ _ _) zero_le_one
        _ = B2 := one_mul _
  have hB1 := hbdd_L1 sn (by positivity) hg1_m hg1_bd
  have hB2 := hbdd_L1 sn (by positivity) hg2_m hg2_bd
  have hBφ := hbdd_L1 sn (le_max_right Bφ 0) hφ_cd.continuous.measurable fun y ↦
    (by simpa [Real.norm_eq_abs] using hBφ_bd y : |φ y| ≤ Bφ).trans (le_max_left _ _)
  have hG_int : Integrable (fun om ↦ ∫ y, Z om sn y *
      lineHeatKernel α (t.val + δ - aseq n) (x - y)) μ :=
    (integrable_pairing_heatKernel (F := fun om ↦ Z om sn) hα (by linarith [ha_lt n])
      (by positivity) le_rfl x ((continuous_eval_const sn).measurable.comp hZ_meas)
      (fun y ↦ hZ_unif sn (ha_pos n) le_rfl y)).integral_prod_right
  have hae_split : ∀ᵐ om ∂μ,
      |(∫ y, Z om sn y * lineHeatKernel α (t.val + δ - aseq n) (x - y)) -
        lineHeatKernel α (t.val + δ) x| ≤
      |∫ y, Z om sn y * g1 y| + |∫ y, Z om sn y * g2 y| +
      |lineSpatialPairing (Z om sn) φ - φ 0| := by
    filter_upwards [hB1.1.prod_left_ae, hB2.1.prod_left_ae, hBφ.1.prod_left_ae] with om h1 h2 h3
    have h1' : Integrable (fun y ↦ Z om sn y * g1 y) := h1
    have h2' : Integrable (fun y ↦ Z om sn y * g2 y) := h2
    have h3' : Integrable (fun y ↦ Z om sn y * φ y) := h3
    have h12 : Integrable (fun y ↦ Z om sn y * g1 y + Z om sn y * g2 y) := h1'.add h2'
    have hsum : (∫ y, Z om sn y * lineHeatKernel α (t.val + δ - aseq n) (x - y)) -
        lineHeatKernel α (t.val + δ) x =
        (∫ y, Z om sn y * g1 y) + (∫ y, Z om sn y * g2 y) +
        (lineSpatialPairing (Z om sn) φ - φ 0) := by
      rw [lineSpatialPairing_def, hφ0, ← integral_add h1' h2',
        show (∫ y, (Z om sn y * g1 y + Z om sn y * g2 y)) +
            ((∫ y, Z om sn y * φ y) - lineHeatKernel α (t.val + δ) x) =
          ((∫ y, (Z om sn y * g1 y + Z om sn y * g2 y)) + ∫ y, Z om sn y * φ y) -
            lineHeatKernel α (t.val + δ) x by ring,
        ← integral_add h12 h3']
      congr 2 with y; dsimp only [g1, g2]; ring
    rw [hsum]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hI1_int : Integrable (fun om ↦ |∫ y, Z om sn y * g1 y|) μ := hB1.1.integral_prod_right.abs
  have hI2_int : Integrable (fun om ↦ |∫ y, Z om sn y * g2 y|) μ := hB2.1.integral_prod_right.abs
  have hI3_int : Integrable (fun om ↦ |lineSpatialPairing (Z om sn) φ - φ 0|) μ :=
    (hBφ.1.integral_prod_right.sub (integrable_const _)).abs
  have hI12 : Integrable (fun om ↦ |∫ y, Z om sn y * g1 y| + |∫ y, Z om sn y * g2 y|) μ :=
    hI1_int.add hI2_int
  have htot : ∫ om, |(∫ y, Z om sn y * lineHeatKernel α (t.val + δ - aseq n) (x - y)) -
        lineHeatKernel α (t.val + δ) x| ∂μ ≤
      (L * aseq n) * √M + B2 * √M + ∫ om, |lineSpatialPairing (Z om sn) φ - φ 0| ∂μ := by
    calc _ ≤ ∫ om, (|∫ y, Z om sn y * g1 y| + |∫ y, Z om sn y * g2 y| +
            |lineSpatialPairing (Z om sn) φ - φ 0|) ∂μ :=
          integral_mono_ae ((hG_int.sub (integrable_const _)).abs)
            (hI12.add hI3_int) hae_split
      _ = (∫ om, |∫ y, Z om sn y * g1 y| ∂μ) + (∫ om, |∫ y, Z om sn y * g2 y| ∂μ) +
            ∫ om, |lineSpatialPairing (Z om sn) φ - φ 0| ∂μ := by
          rw [integral_add hI12 hI3_int, integral_add hI1_int hI2_int]
      _ ≤ _ := add_le_add (add_le_add hB1.2 hB2.2) le_rfl
  have hlt1 : (L * aseq n) * √M < ε / 3 := by
    have h := hN1 n (le_of_max_le_left hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hlt2 : B2 * √M < ε / 3 := by
    have : B2 * √M = pref * Real.exp (-((R - |x|) ^ 2) / (2 * α * (t.val + δ))) := by
      dsimp only [B2, pref]; ring
    rw [this]; exact hR_eps
  have hlt3 : ∫ om, |lineSpatialPairing (Z om sn) φ - φ 0| ∂μ < ε / 3 := by
    have h := hN3 n (le_of_max_le_right hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  linarith

private lemma duhamel_nw_zero_mollified {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T α lam M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ_meas : Measurable Z)
    (hZ_mart : IsPosTimeSheMartingale μ ℱ T α lam Z)
    (hRep : ∀ (a b : ℝ) (ha : 0 < a) (_ : a ≤ b) (hb : b ≤ T) (φ : ℝ → ℝ)
      (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ),
      let H : ℝ × ℝ → Ω → ℝ := fun z om ↦
        if h : z.1 ∈ Ioc a b then lam * Z om ⟨z.1, ha.trans h.1, h.2.trans hb⟩ z.2 * φ z.2 else 0
      IsLinePredictableWalshIntegrand μ ℱ T H ∧ shePosLinearMartingale α a Z φ b =ᵐ[μ] J H)
    (hZ_bd : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ M * lineHeatKernel α s.val y ^ 2)
    (hZ_unif : ∀ (s : Ioc (0 : ℝ) T) {r : ℝ}, 0 < r → r ≤ s.val → ∀ y : ℝ,
      MemLp (fun om ↦ Z om s y) 2 μ ∧
      ∫ om, (Z om s y) ^ 2 ∂μ ≤ (M * (2 * Real.pi * α * r)⁻¹) * Real.exp (0 * |y|))
    (hZ_trace : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ ↦ if h : t ∈ Ioc (0 : ℝ) T then
          ∫ om, (lineSpatialPairing (Z om ⟨t, h⟩) φ - φ 0) ^ 2 ∂μ else 0) (𝓝[>] 0) (𝓝 0))
    (t : Ioc (0 : ℝ) T) (x δ : ℝ) (hδ : 0 < δ) :
    let Hδ : ℝ × ℝ → Ω → ℝ := fun z om ↦
      if h : z.1 ∈ Ioo 0 t.val then
        lam * Z om ⟨z.1, h.1, h.2.le.trans t.property.2⟩ z.2 *
          lineHeatKernel α (t.val + δ - z.1) (x - z.2)
      else 0
    IsLinePredictableWalshIntegrand μ ℱ T Hδ ∧
    Integrable (fun om ↦ ∫ y, Z om t y * lineHeatKernel α δ (x - y)) μ ∧
    (fun om ↦ (∫ y, Z om t y * lineHeatKernel α δ (x - y)) -
      lineHeatKernel α (t.val + δ) x) =ᵐ[μ] J Hδ := by
  intro Hδ
  let ν := posHalfLineSpaceTimeMeasure
  have ht_pos : 0 < t.val := t.property.1
  let aseq : ℕ → ℝ := fun n ↦ t.val / ((n : ℝ) + 2)
  have ha_pos : ∀ n, 0 < aseq n := fun n ↦ by dsimp only [aseq]; positivity
  have ha_lt : ∀ n, aseq n < t.val := fun n ↦ by
    dsimp only [aseq]; rw [div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
  have ha_tend : Tendsto aseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Hn : ℕ → ℝ × ℝ → Ω → ℝ := fun n z om ↦
    if h : z.1 ∈ Ioc (aseq n) t.val then
      lam * Z om ⟨z.1, (ha_pos n).trans h.1, h.2.trans t.property.2⟩ z.2 *
        lineHeatKernel α (t.val + δ - z.1) (x - z.2)
    else 0
  have hduh : ∀ n, IsLinePredictableWalshIntegrand μ ℱ T (Hn n) ∧
      Integrable (fun om ↦ ∫ y, Z om t y * lineHeatKernel α δ (x - y)) μ ∧
      Integrable (fun om ↦ ∫ y, Z om ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.property.2⟩ y *
        lineHeatKernel α (t.val + δ - aseq n) (x - y)) μ ∧
      (fun om ↦ (∫ y, Z om t y * lineHeatKernel α δ (x - y)) -
        ∫ y, Z om ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.property.2⟩ y *
          lineHeatKernel α (t.val + δ - aseq n) (x - y)) =ᵐ[μ] J (Hn n) := fun n ↦
    duhamel_posTime_mollified hα hJ hZ_mart hRep (ha_pos n) (ha_lt n).le t.property.2 hδ
      (by positivity) le_rfl (fun s hs _ y ↦ hZ_unif s (ha_pos n) hs y)
  let K_nw : ℝ := lam ^ 2 * M * (√(t.val + δ) / (2 * √(Real.pi * α))) *
      lineHeatKernel α (t.val + δ) x ^ 2
  have hK_nw_nn : 0 ≤ K_nw := by positivity
  have hdom_s :
      IntegrableOn (fun s : ℝ ↦ K_nw * (√((t.val + δ - s) * s))⁻¹) (Ioo 0 t.val) volume := by
    refine ((integrableOn_Ioo_rpow_neg_half ht_pos).2.const_mul (K_nw * (√δ)⁻¹)).mono'
      (measurable_const.mul
        (((continuous_const.sub continuous_id).mul
          continuous_id).sqrt.measurable.inv)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hts : δ ≤ t.val + δ - s := by linarith [hs.2]
    rw [Real.sqrt_mul (by linarith [hs.2, hδ] : 0 ≤ t.val + δ - s), mul_inv,
      Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow]
    have hinv : (√(t.val + δ - s))⁻¹ ≤ (√δ)⁻¹ := inv_anti₀ (by positivity) (Real.sqrt_le_sqrt hts)
    calc K_nw * ((√(t.val + δ - s))⁻¹ * (√s)⁻¹)
        ≤ K_nw * ((√δ)⁻¹ * (√s)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (by positivity)) hK_nw_nn
      _ = _ := by ring
  have hHδ_meas : Measurable (Function.uncurry Hδ) := by
    let Zs : (ℝ × ℝ) × Ω → ℝ := fun q ↦
      if h : q.1.1 ∈ Ioo 0 t.val then Z q.2 ⟨q.1.1, h.1, h.2.le.trans t.property.2⟩ q.1.2 else 0
    have hZs_m : Measurable Zs := by
      let ιn : ℕ → ℝ → Ioc (0 : ℝ) T := fun k s ↦
        ⟨max (t.val / ((k : ℝ) + 2)) (min t.val s),
          lt_of_lt_of_le (by positivity) (le_max_left _ _),
          max_le (by
            have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            have : t.val / ((k : ℝ) + 2) ≤ t.val := by rw [div_le_iff₀ (by positivity)]; nlinarith
            exact this.trans t.property.2) ((min_le_left _ _).trans t.property.2)⟩
      let Zsn : ℕ → (ℝ × ℝ) × Ω → ℝ := fun k q ↦
        if q.1.1 ∈ Ioo (t.val / ((k : ℝ) + 2)) t.val then Z q.2 (ιn k q.1.1) q.1.2 else 0
      refine measurable_of_tendsto_metrizable (f := Zsn) (fun k ↦ ?_)
        (tendsto_pi_nhds.mpr fun q ↦ ?_)
      · have hι : Continuous (ιn k) := by fun_prop
        have hval : Measurable (fun q : (ℝ × ℝ) × Ω ↦ Z q.2 (ιn k q.1.1) q.1.2) :=
          (continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
            (((continuous_eval (X := Ioc (0 : ℝ) T) (Y := C(ℝ, ℝ))).measurable.comp
              ((hZ_meas.comp measurable_snd).prodMk
                (hι.measurable.comp (measurable_fst.comp measurable_fst)))).prodMk
              (measurable_snd.comp measurable_fst))
        exact hval.ite (measurableSet_Ioo.preimage (measurable_fst.comp measurable_fst))
          measurable_const
      · dsimp only [Zs, Zsn]
        by_cases hq : q.1.1 ∈ Ioo 0 t.val
        · rw [dite_eq_left hq]
          obtain ⟨N, hN⟩ := exists_nat_gt (t.val / q.1.1)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
          have hlt : t.val / ((k : ℝ) + 2) < q.1.1 := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 : t.val < (N : ℝ) * q.1.1 := (div_lt_iff₀ hq.1).mp hN
            have h2 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            nlinarith [hq.1]
          rw [ite_eq_left ⟨hlt, hq.2⟩]
          congr 2; ext; dsimp only [ιn]; rw [min_eq_right hq.2.le, max_eq_right hlt.le]
        · rw [dite_eq_right hq]
          refine tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ ↦ ?_
          refine ite_eq_right fun hm ↦ hq ⟨lt_trans (by positivity) hm.1, hm.2⟩
    have hK : Measurable (fun q : (ℝ × ℝ) × Ω ↦
        lineHeatKernel α (t.val + δ - q.1.1) (x - q.1.2)) :=
      (measurable_lineHeatKernel α).comp
        ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
          (measurable_const.sub (measurable_snd.comp measurable_fst)))
    have heq : Function.uncurry Hδ = fun q ↦
        lam * Zs q * lineHeatKernel α (t.val + δ - q.1.1) (x - q.1.2) := by
      ext q; dsimp only [Function.uncurry, Hδ, Zs]
      by_cases h : q.1.1 ∈ Ioo 0 t.val
      · rw [dite_eq_left h, dite_eq_left h]
      · rw [dite_eq_right h, dite_eq_right h]; simp
    rw [heq]; exact (measurable_const.mul hZs_m).mul hK
  have hHδ_lp : MemLp (Function.uncurry Hδ) 2 (ν.prod μ) := by
    have hlint : ∫⁻ q, ENNReal.ofReal ((Hδ q.1 q.2) ^ 2) ∂(ν.prod μ) ≤
        ENNReal.ofReal (∫ s in Ioo 0 t.val, K_nw * (√((t.val + δ - s) * s))⁻¹) := by
      have hm : AEMeasurable (fun q : (ℝ × ℝ) × Ω ↦ ENNReal.ofReal ((Hδ q.1 q.2) ^ 2))
          (ν.prod μ) := (hHδ_meas.pow_const 2).ennreal_ofReal.aemeasurable
      rw [lintegral_prod _ hm]
      dsimp only [ν]
      rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hm.lintegral_prod_right']
      have hsy : ∀ s ∈ Ioi (0 : ℝ), ∀ y : ℝ,
          ∫⁻ om, ENNReal.ofReal ((Hδ (s, y) om) ^ 2) ∂μ ≤
            (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal (lam ^ 2 * M *
              (lineHeatKernel α (t.val + δ - s) (x - y) ^ 2 *
                lineHeatKernel α s y ^ 2))) s := fun s _ y ↦ by
        by_cases hs : s ∈ Ioo 0 t.val
        · rw [indicator_of_mem hs]
          have hZs := hZ_bd ⟨s, hs.1, hs.2.le.trans t.property.2⟩ y
          have hsq : (fun om ↦ (Hδ (s, y) om) ^ 2) = fun om ↦
              (lam ^ 2 * lineHeatKernel α (t.val + δ - s) (x - y) ^ 2) *
                (Z om ⟨s, hs.1, hs.2.le.trans t.property.2⟩ y) ^ 2 := by
            ext om; dsimp only [Hδ]; rw [dite_eq_left hs]; ring
          rw [← ofReal_integral_eq_lintegral_ofReal
            (by rw [hsq]; exact hZs.1.integrable_sq.const_mul _)
            (.of_forall fun _ ↦ sq_nonneg _), hsq, integral_const_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (lam ^ 2 * lineHeatKernel α (t.val + δ - s) (x - y) ^ 2) *
                ∫ om, (Z om ⟨s, hs.1, hs.2.le.trans t.property.2⟩ y) ^ 2 ∂μ
              ≤ (lam ^ 2 * lineHeatKernel α (t.val + δ - s) (x - y) ^ 2) *
                  (M * lineHeatKernel α s y ^ 2) :=
                mul_le_mul_of_nonneg_left hZs.2 (by positivity)
            _ = _ := by ring
        · rw [indicator_of_notMem hs]; simp_rw [Hδ, dite_eq_right hs]; simp
      calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((Hδ (s, y) om) ^ 2) ∂μ
          ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal
              (lam ^ 2 * M * (lineHeatKernel α (t.val + δ - s) (x - y) ^ 2 *
                lineHeatKernel α s y ^ 2))) s :=
            setLIntegral_mono' measurableSet_Ioi fun s hs ↦ lintegral_mono fun y ↦ hsy s hs y
        _ = ∫⁻ s in Ioo 0 t.val, ENNReal.ofReal (K_nw * (√((t.val + δ - s) * s))⁻¹) := by
            have hinner : ∀ s, ∫⁻ y : ℝ, (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal
                (lam ^ 2 * M * (lineHeatKernel α (t.val + δ - s) (x - y) ^ 2 *
                  lineHeatKernel α s y ^ 2))) s =
                (Ioo 0 t.val).indicator (fun s ↦
                  ENNReal.ofReal (K_nw * (√((t.val + δ - s) * s))⁻¹)) s := fun s ↦ by
              by_cases hs : s ∈ Ioo 0 t.val
              · simp_rw [indicator_of_mem hs]
                rw [← ofReal_integral_eq_lintegral_ofReal
                  ((integrable_lineHeatKernel_sq_mul_sq hα hs.1
                    (by linarith [hs.2, hδ]) x).const_mul _)
                  (.of_forall fun _ ↦ by positivity),
                  integral_const_mul,
                  integral_lineHeatKernel_sq_mul_sq hα hs.1 (by linarith [hs.2, hδ]) x]
                congr 1; dsimp only [K_nw]; ring
              · simp_rw [indicator_of_notMem hs]; rw [lintegral_zero]
            simp_rw [hinner]
            rw [lintegral_indicator measurableSet_Ioo,
              Measure.restrict_restrict measurableSet_Ioo,
              inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
        _ = ENNReal.ofReal (∫ s in Ioo 0 t.val, K_nw * (√((t.val + δ - s) * s))⁻¹) :=
            (ofReal_integral_eq_lintegral_ofReal hdom_s (.of_forall fun _ ↦ by positivity)).symm
    exact memLp_two_of_lintegral_sq_le hHδ_meas.aestronglyMeasurable
      (hlint.trans_lt ENNReal.ofReal_lt_top)
  have hHn_tend : Tendsto (fun n ↦ ∫ q, (Hn n q.1 q.2 - Hδ q.1 q.2) ^ 2 ∂(ν.prod μ))
      atTop (𝓝 0) := by
    have htail_tend : Tendsto (fun n ↦ ∫ s in Ioo 0 t.val,
        (Ioo 0 (aseq n)).indicator (fun s ↦ K_nw * (√((t.val + δ - s) * s))⁻¹) s)
        atTop (𝓝 0) := by
      have h : Tendsto (fun n ↦ ∫ s in Ioo 0 t.val,
          (Ioo 0 (aseq n)).indicator (fun s ↦ K_nw * (√((t.val + δ - s) * s))⁻¹) s)
          atTop (𝓝 (∫ _ in Ioo 0 t.val, (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence
          (fun s ↦ K_nw * (√((t.val + δ - s) * s))⁻¹)
          (fun n ↦ hdom_s.1.indicator measurableSet_Ioo) hdom_s
          (fun n ↦ .of_forall fun s ↦ by
            by_cases h : s ∈ Ioo 0 (aseq n)
            · rw [indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            · rw [indicator_of_notMem h, norm_zero]; positivity) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hev : ∀ᶠ n in atTop, aseq n < s := ha_tend.eventually (gt_mem_nhds hs.1)
        exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦
          (indicator_of_notMem (s := Ioo 0 (aseq n)) (fun hm ↦ not_lt.mpr hm.2.le hn) _).symm)
      rwa [integral_zero] at h
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) htail_tend
    have hdiff_lp : MemLp (fun q : (ℝ × ℝ) × Ω ↦ Hn n q.1 q.2 - Hδ q.1 q.2) 2 (ν.prod μ) :=
      (hduh n).1.memLp.sub hHδ_lp
    have hlint : ∫⁻ q, ENNReal.ofReal ((Hn n q.1 q.2 - Hδ q.1 q.2) ^ 2) ∂(ν.prod μ) ≤
        ENNReal.ofReal (∫ s in Ioo 0 t.val,
          (Ioo 0 (aseq n)).indicator (fun s ↦ K_nw * (√((t.val + δ - s) * s))⁻¹) s) := by
      have hm : AEMeasurable (fun q : (ℝ × ℝ) × Ω ↦
          ENNReal.ofReal ((Hn n q.1 q.2 - Hδ q.1 q.2) ^ 2)) (ν.prod μ) :=
        (hdiff_lp.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
      rw [lintegral_prod _ hm]
      dsimp only [ν]
      rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hm.lintegral_prod_right']
      have hsy : ∀ s ∈ Ioi (0 : ℝ), s ≠ aseq n → s ≠ t.val → ∀ y : ℝ,
          ∫⁻ om, ENNReal.ofReal ((Hn n (s, y) om - Hδ (s, y) om) ^ 2) ∂μ ≤
            (Ioo 0 (aseq n)).indicator (fun s ↦ ENNReal.ofReal (lam ^ 2 * M *
              (lineHeatKernel α (t.val + δ - s) (x - y) ^ 2 *
                lineHeatKernel α s y ^ 2))) s := fun s _ hna hnt y ↦ by
        by_cases hs : s ∈ Ioo 0 (aseq n)
        · rw [indicator_of_mem hs]
          have hs_t : s ∈ Ioo 0 t.val := ⟨hs.1, hs.2.trans (ha_lt n)⟩
          have hs_not : s ∉ Ioc (aseq n) t.val := fun h ↦ not_lt.mpr hs.2.le h.1
          have hZs := hZ_bd ⟨s, hs_t.1, hs_t.2.le.trans t.property.2⟩ y
          have hsq : (fun om ↦ (Hn n (s, y) om - Hδ (s, y) om) ^ 2) = fun om ↦
              (lam ^ 2 * lineHeatKernel α (t.val + δ - s) (x - y) ^ 2) *
                (Z om ⟨s, hs_t.1, hs_t.2.le.trans t.property.2⟩ y) ^ 2 := by
            ext om; dsimp only [Hn, Hδ]
            rw [dite_eq_right hs_not, dite_eq_left hs_t]; ring
          rw [← ofReal_integral_eq_lintegral_ofReal
            (by rw [hsq]; exact hZs.1.integrable_sq.const_mul _)
            (.of_forall fun _ ↦ sq_nonneg _), hsq, integral_const_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (lam ^ 2 * lineHeatKernel α (t.val + δ - s) (x - y) ^ 2) *
                ∫ om, (Z om ⟨s, hs_t.1, hs_t.2.le.trans t.property.2⟩ y) ^ 2 ∂μ
              ≤ (lam ^ 2 * lineHeatKernel α (t.val + δ - s) (x - y) ^ 2) *
                  (M * lineHeatKernel α s y ^ 2) :=
                mul_le_mul_of_nonneg_left hZs.2 (by positivity)
            _ = _ := by ring
        · rw [indicator_of_notMem hs]
          have h0 : ∀ om, (Hn n (s, y) om - Hδ (s, y) om) ^ 2 = 0 := fun om ↦ by
            dsimp only [Hn, Hδ]
            by_cases hst : s ∈ Ioo 0 t.val
            · have hsn : s ∈ Ioc (aseq n) t.val :=
                ⟨lt_of_le_of_ne (le_of_not_gt fun hlt ↦ hs ⟨hst.1, hlt⟩) hna.symm, hst.2.le⟩
              rw [dite_eq_left hsn, dite_eq_left hst, sub_self, zero_pow two_ne_zero]
            · have hsn : s ∉ Ioc (aseq n) t.val := fun h ↦
                hst ⟨(ha_pos n).trans h.1, lt_of_le_of_ne h.2 hnt⟩
              rw [dite_eq_right hsn, dite_eq_right hst, sub_self, zero_pow two_ne_zero]
          simp [h0]
      have hae_s : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
          s ∈ Ioi (0 : ℝ) ∧ s ≠ aseq n ∧ s ≠ t.val := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (aseq n))),
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t.val))] with s h1 h2 h3
        exact ⟨h1, h2, h3⟩
      calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ,
              ∫⁻ om, ENNReal.ofReal ((Hn n (s, y) om - Hδ (s, y) om) ^ 2) ∂μ
          ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, (Ioo 0 (aseq n)).indicator (fun s ↦ ENNReal.ofReal
              (lam ^ 2 * M * (lineHeatKernel α (t.val + δ - s) (x - y) ^ 2 *
                lineHeatKernel α s y ^ 2))) s :=
            lintegral_mono_ae (hae_s.mono fun s hs ↦ lintegral_mono fun y ↦
              hsy s hs.1 hs.2.1 hs.2.2 y)
        _ = ∫⁻ s in Ioo 0 t.val, ENNReal.ofReal
              ((Ioo 0 (aseq n)).indicator (fun s ↦ K_nw * (√((t.val + δ - s) * s))⁻¹) s) := by
            have hinner : ∀ s, ∫⁻ y : ℝ, (Ioo 0 (aseq n)).indicator (fun s ↦ ENNReal.ofReal
                (lam ^ 2 * M * (lineHeatKernel α (t.val + δ - s) (x - y) ^ 2 *
                  lineHeatKernel α s y ^ 2))) s =
                (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal
                  ((Ioo 0 (aseq n)).indicator
                    (fun s ↦ K_nw * (√((t.val + δ - s) * s))⁻¹) s)) s := fun s ↦ by
              by_cases h1 : s ∈ Ioo 0 (aseq n)
              · have h2 : s ∈ Ioo 0 t.val := ⟨h1.1, h1.2.trans (ha_lt n)⟩
                simp_rw [indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem h1]
                rw [← ofReal_integral_eq_lintegral_ofReal
                  ((integrable_lineHeatKernel_sq_mul_sq hα h1.1
                    (by linarith [h2.2, hδ]) x).const_mul _)
                  (.of_forall fun _ ↦ by positivity),
                  integral_const_mul,
                  integral_lineHeatKernel_sq_mul_sq hα h1.1 (by linarith [h2.2, hδ]) x]
                congr 1; dsimp only [K_nw]; ring
              · simp_rw [indicator_of_notMem h1]
                by_cases h2 : s ∈ Ioo 0 t.val
                · rw [indicator_of_mem h2, indicator_of_notMem h1, ENNReal.ofReal_zero,
                    lintegral_zero]
                · rw [indicator_of_notMem h2, lintegral_zero]
            simp_rw [hinner]
            rw [lintegral_indicator measurableSet_Ioo,
              Measure.restrict_restrict measurableSet_Ioo,
              inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
        _ = ENNReal.ofReal (∫ s in Ioo 0 t.val,
              (Ioo 0 (aseq n)).indicator (fun s ↦ K_nw * (√((t.val + δ - s) * s))⁻¹) s) :=
            (ofReal_integral_eq_lintegral_ofReal (hdom_s.indicator measurableSet_Ioo)
              (.of_forall fun s ↦ by
                by_cases h : s ∈ Ioo 0 (aseq n)
                · rw [indicator_of_mem h]; positivity
                · simp [indicator_of_notMem h])).symm
    have hof := ofReal_integral_eq_lintegral_ofReal hdiff_lp.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)
    exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioo fun s _ ↦ by
      by_cases h : s ∈ Ioo 0 (aseq n)
      · rw [indicator_of_mem h]; positivity
      · simp [indicator_of_notMem h])).mp (hof.symm ▸ hlint)
  have hHδ_pred : IsLinePredictableWalshIntegrand μ ℱ T Hδ :=
    isLinePredictableWalshIntegrand_of_tendsto_L2 (fun n ↦ (hduh n).1) hHδ_lp hHn_tend
  have hJH_L1 : Tendsto (fun n ↦ ∫ om, |J (Hn n) om - J Hδ om| ∂μ) atTop (𝓝 0) :=
    tendsto_L1_of_tendsto_L2
      (fun n ↦ (hJ.isometry _ (hduh n).1).1.sub (hJ.isometry _ hHδ_pred).1)
      (hJ.tendsto_L2 (fun n ↦ (hduh n).1) hHδ_pred hHn_tend)
  have hinit_L1 := duhamel_nw_init_L1 hα hM hZ_meas hZ_bd hZ_unif hZ_trace t x δ hδ
  have hZt_int : Integrable (fun om ↦ ∫ y, Z om t y * lineHeatKernel α δ (x - y)) μ := (hduh 0).2.1
  refine ⟨hHδ_pred, hZt_int, ?_⟩
  refine ae_eq_of_tendsto_L1 (fun n ↦ (hduh n).2.2.2)
    (fun n ↦ (((hZt_int.sub (hduh n).2.2.1).sub (hZt_int.sub (integrable_const _))).abs))
    (fun n ↦ (((hJ.isometry _ (hduh n).1).1.sub (hJ.isometry _ hHδ_pred).1).integrable
      one_le_two).abs)
    (((hZt_int.sub (integrable_const _)).sub ((hJ.isometry _ hHδ_pred).1.integrable
      one_le_two)).abs) ?_ hJH_L1
  refine hinit_L1.congr fun n ↦ ?_
  refine integral_congr_ae (.of_forall fun om ↦ ?_)
  have heq : (∫ y, Z om t y * lineHeatKernel α δ (x - y)) -
      (∫ y, Z om ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.property.2⟩ y *
        lineHeatKernel α (t.val + δ - aseq n) (x - y)) -
      ((∫ y, Z om t y * lineHeatKernel α δ (x - y)) - lineHeatKernel α (t.val + δ) x) =
      -((∫ y, Z om ⟨aseq n, ha_pos n, (ha_lt n).le.trans t.property.2⟩ y *
          lineHeatKernel α (t.val + δ - aseq n) (x - y)) -
        lineHeatKernel α (t.val + δ) x) := by ring
  dsimp only; rw [heq, abs_neg]

private lemma mild_nw_Hn_tendsto_L2 {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T α lam M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_bd : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ M * lineHeatKernel α s.val y ^ 2)
    (t : Ioc (0 : ℝ) T) (x : ℝ)
    {δseq : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δseq n) (hδ_le : ∀ n, δseq n ≤ 1)
    (hδ_tend : Tendsto δseq atTop (𝓝 0))
    {Hn : ℕ → ℝ × ℝ → Ω → ℝ}
    (hHn_def : ∀ n z om, Hn n z om =
      if h : z.1 ∈ Ioo 0 t.val then
        lam * Z om ⟨z.1, h.1, h.2.le.trans t.property.2⟩ z.2 *
          lineHeatKernel α (t.val + δseq n - z.1) (x - z.2)
      else 0)
    (hHn_lp : ∀ n, MemLp (Function.uncurry (Hn n)) 2 (posHalfLineSpaceTimeMeasure.prod μ))
    (hH0_lp : MemLp (Function.uncurry (lineNarrowWedgeMildIntegrand α lam Z t x)) 2
      (posHalfLineSpaceTimeMeasure.prod μ)) :
    Tendsto (fun n ↦ ∫ q, (Hn n q.1 q.2 - lineNarrowWedgeMildIntegrand α lam Z t x q.1 q.2) ^ 2
      ∂(posHalfLineSpaceTimeMeasure.prod μ)) atTop (𝓝 0) := by
  let ν := posHalfLineSpaceTimeMeasure
  let H0 := lineNarrowWedgeMildIntegrand α lam Z t x
  have ht_pos : 0 < t.val := t.property.1
  let In : ℕ → ℝ → ℝ := fun n s ↦ ∫ y : ℝ,
    lam ^ 2 * M * (lineHeatKernel α (t.val + δseq n - s) (x - y) -
      lineHeatKernel α (t.val - s) (x - y)) ^ 2 * lineHeatKernel α s y ^ 2
  let K_dom : ℝ := 4 * lam ^ 2 * M * (√(t.val + 1) / (2 * √(Real.pi * α))) *
      ((2 * Real.pi * α * t.val) ^ (-(1 / 2 : ℝ))) ^ 2
  have hIn_le : ∀ n, ∀ s ∈ Ioo 0 t.val, In n s ≤ K_dom * (√((t.val - s) * s))⁻¹ := fun n s hs ↦ by
    have hts : 0 < t.val - s := sub_pos.mpr hs.2
    have hi1 := (integrable_lineHeatKernel_sq_mul_sq (t := t.val + δseq n) hα hs.1
      (by linarith [hs.2, hδ_pos n]) x).const_mul (2 * (lam ^ 2 * M))
    have hi2 := (integrable_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 x).const_mul (2 * (lam ^ 2 * M))
    have hpt : ∀ y, lam ^ 2 * M * (lineHeatKernel α (t.val + δseq n - s) (x - y) -
          lineHeatKernel α (t.val - s) (x - y)) ^ 2 * lineHeatKernel α s y ^ 2 ≤
        2 * (lam ^ 2 * M) * (lineHeatKernel α (t.val + δseq n - s) (x - y) ^ 2 *
          lineHeatKernel α s y ^ 2) +
        2 * (lam ^ 2 * M) * (lineHeatKernel α (t.val - s) (x - y) ^ 2 *
          lineHeatKernel α s y ^ 2) := fun y ↦ by
      have hsq : (lineHeatKernel α (t.val + δseq n - s) (x - y) -
          lineHeatKernel α (t.val - s) (x - y)) ^ 2 ≤
          2 * lineHeatKernel α (t.val + δseq n - s) (x - y) ^ 2 +
          2 * lineHeatKernel α (t.val - s) (x - y) ^ 2 := by
        nlinarith [sq_nonneg (lineHeatKernel α (t.val + δseq n - s) (x - y) +
          lineHeatKernel α (t.val - s) (x - y))]
      have := mul_le_mul_of_nonneg_left hsq
        (by positivity : 0 ≤ lam ^ 2 * M * lineHeatKernel α s y ^ 2)
      linarith
    have hIy : Integrable (fun y ↦ lam ^ 2 * M *
        (lineHeatKernel α (t.val + δseq n - s) (x - y) -
          lineHeatKernel α (t.val - s) (x - y)) ^ 2 * lineHeatKernel α s y ^ 2) :=
      (hi1.add hi2).mono' (((measurable_const.mul ((((measurable_lineHeatKernel α).comp
        (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
        ((measurable_lineHeatKernel α).comp
          (measurable_const.prodMk (measurable_const.sub measurable_id)))).pow_const 2)).mul
        (((measurable_lineHeatKernel α).comp
          (measurable_const.prodMk measurable_id)).pow_const 2)).aestronglyMeasurable)
        (.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt y)
    have hb : ∀ r : ℝ, t.val ≤ r → r ≤ t.val + 1 →
        (√r / (2 * √(Real.pi * α) * √((r - s) * s))) * lineHeatKernel α r x ^ 2 ≤
          (√(t.val + 1) / (2 * √(Real.pi * α))) *
            ((2 * Real.pi * α * t.val) ^ (-(1 / 2 : ℝ))) ^ 2 * (√((t.val - s) * s))⁻¹ :=
      fun r hr1 hr2 ↦ by
        have hrp : 0 < r := ht_pos.trans_le hr1
        have hG : lineHeatKernel α r x ^ 2 ≤ ((2 * Real.pi * α * t.val) ^ (-(1 / 2 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _) ((lineHeatKernel_le hα hrp x).trans
            (Real.rpow_le_rpow_of_nonpos (by positivity)
              (mul_le_mul_of_nonneg_left hr1 (by positivity)) (by norm_num))) 2
        have hsr : √((t.val - s) * s) ≤ √((r - s) * s) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hs.1.le)
        have hs_pos : 0 < s := hs.1
        have hfrac : √r / (2 * √(Real.pi * α) * √((r - s) * s)) ≤
            (√(t.val + 1) / (2 * √(Real.pi * α))) * (√((t.val - s) * s))⁻¹ := by
          rw [div_mul_eq_div_div, div_eq_mul_inv (√r / _)]
          exact mul_le_mul (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hr2) (by positivity))
            (inv_anti₀ (by positivity) hsr) (by positivity) (by positivity)
        calc _ ≤ ((√(t.val + 1) / (2 * √(Real.pi * α))) * (√((t.val - s) * s))⁻¹) *
              ((2 * Real.pi * α * t.val) ^ (-(1 / 2 : ℝ))) ^ 2 :=
            mul_le_mul hfrac hG (sq_nonneg _) (by positivity)
          _ = _ := by ring
    calc In n s
        ≤ ∫ y, (2 * (lam ^ 2 * M) * (lineHeatKernel α (t.val + δseq n - s) (x - y) ^ 2 *
              lineHeatKernel α s y ^ 2) +
            2 * (lam ^ 2 * M) * (lineHeatKernel α (t.val - s) (x - y) ^ 2 *
              lineHeatKernel α s y ^ 2)) := integral_mono hIy (hi1.add hi2) hpt
      _ = 2 * (lam ^ 2 * M) * (∫ y, lineHeatKernel α (t.val + δseq n - s) (x - y) ^ 2 *
              lineHeatKernel α s y ^ 2) +
            2 * (lam ^ 2 * M) * (∫ y, lineHeatKernel α (t.val - s) (x - y) ^ 2 *
              lineHeatKernel α s y ^ 2) := by
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
      _ = 2 * (lam ^ 2 * M) * ((√(t.val + δseq n) /
              (2 * √(Real.pi * α) * √((t.val + δseq n - s) * s))) *
              lineHeatKernel α (t.val + δseq n) x ^ 2) +
            2 * (lam ^ 2 * M) * ((√t.val / (2 * √(Real.pi * α) * √((t.val - s) * s))) *
              lineHeatKernel α t.val x ^ 2) := by
          rw [integral_lineHeatKernel_sq_mul_sq hα hs.1 (by linarith [hs.2, hδ_pos n]) x,
            integral_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 x]
      _ ≤ 2 * (lam ^ 2 * M) * ((√(t.val + 1) / (2 * √(Real.pi * α))) *
              ((2 * Real.pi * α * t.val) ^ (-(1 / 2 : ℝ))) ^ 2 * (√((t.val - s) * s))⁻¹) +
            2 * (lam ^ 2 * M) * ((√(t.val + 1) / (2 * √(Real.pi * α))) *
              ((2 * Real.pi * α * t.val) ^ (-(1 / 2 : ℝ))) ^ 2 * (√((t.val - s) * s))⁻¹) :=
          add_le_add (mul_le_mul_of_nonneg_left
              (hb _ (by linarith [hδ_pos n]) (by linarith [hδ_le n])) (by positivity))
            (mul_le_mul_of_nonneg_left (hb _ le_rfl (by linarith)) (by positivity))
      _ = K_dom * (√((t.val - s) * s))⁻¹ := by dsimp only [K_dom]; ring
  have hIn_tend_s : ∀ s ∈ Ioo 0 t.val, Tendsto (fun n ↦ In n s) atTop (𝓝 0) := fun s hs ↦ by
    have hts : 0 < t.val - s := sub_pos.mpr hs.2
    let Bs : ℝ := lam ^ 2 * M * (4 * ((2 * Real.pi * α * (t.val - s)) ^ (-(1 / 2 : ℝ))) ^ 2)
    have h : Tendsto (fun n ↦ In n s) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun y ↦ Bs * lineHeatKernel α s y ^ 2)
        (fun n ↦ (((measurable_const.mul ((((measurable_lineHeatKernel α).comp
          (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
          ((measurable_lineHeatKernel α).comp
            (measurable_const.prodMk (measurable_const.sub measurable_id)))).pow_const 2)).mul
          (((measurable_lineHeatKernel α).comp
            (measurable_const.prodMk measurable_id)).pow_const 2)).aestronglyMeasurable))
        ((integrable_lineHeatKernel_sq hα hs.1 0).congr (.of_forall fun y ↦ by
          dsimp only; rw [zero_sub, lineHeatKernel_of_pos hα hs.1 (-y),
            lineHeatKernel_of_pos hα hs.1 y, neg_sq]) |>.const_mul Bs)
        (fun n ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h1 : lineHeatKernel α (t.val + δseq n - s) (x - y) ≤
            (2 * Real.pi * α * (t.val - s)) ^ (-(1 / 2 : ℝ)) :=
          (lineHeatKernel_le hα (by linarith [hδ_pos n]) _).trans
            (Real.rpow_le_rpow_of_nonpos (by positivity)
              (mul_le_mul_of_nonneg_left (by linarith [hδ_pos n]) (by positivity)) (by norm_num))
        have h2 : lineHeatKernel α (t.val - s) (x - y) ≤
            (2 * Real.pi * α * (t.val - s)) ^ (-(1 / 2 : ℝ)) := lineHeatKernel_le hα hts _
        have hdiff : (lineHeatKernel α (t.val + δseq n - s) (x - y) -
            lineHeatKernel α (t.val - s) (x - y)) ^ 2 ≤
            4 * ((2 * Real.pi * α * (t.val - s)) ^ (-(1 / 2 : ℝ))) ^ 2 := by
          have habs : |lineHeatKernel α (t.val + δseq n - s) (x - y) -
              lineHeatKernel α (t.val - s) (x - y)| ≤
              2 * (2 * Real.pi * α * (t.val - s)) ^ (-(1 / 2 : ℝ)) := by
            rw [abs_le]; constructor <;>
              linarith [lineHeatKernel_nonneg α (t.val + δseq n - s) (x - y),
                lineHeatKernel_nonneg α (t.val - s) (x - y)]
          calc _ = |lineHeatKernel α (t.val + δseq n - s) (x - y) -
                  lineHeatKernel α (t.val - s) (x - y)| ^ 2 := (sq_abs _).symm
            _ ≤ (2 * (2 * Real.pi * α * (t.val - s)) ^ (-(1 / 2 : ℝ))) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = _ := by ring
        calc lam ^ 2 * M * (lineHeatKernel α (t.val + δseq n - s) (x - y) -
                lineHeatKernel α (t.val - s) (x - y)) ^ 2 * lineHeatKernel α s y ^ 2
            ≤ lam ^ 2 * M * (4 * ((2 * Real.pi * α * (t.val - s)) ^ (-(1 / 2 : ℝ))) ^ 2) *
                lineHeatKernel α s y ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (by positivity))
                (sq_nonneg _)
          _ = Bs * lineHeatKernel α s y ^ 2 := rfl
      · have hKr : Tendsto (fun n ↦ lineHeatKernel α (t.val + δseq n - s) (x - y))
            atTop (𝓝 (lineHeatKernel α (t.val - s) (x - y))) :=
          (tendsto_lineHeatKernel_r hα hts (x - y)).comp
            (by simpa [add_sub_right_comm] using (tendsto_const_nhds (x := t.val - s)).add hδ_tend)
        have hsub0 : Tendsto (fun n ↦ (lineHeatKernel α (t.val + δseq n - s) (x - y) -
            lineHeatKernel α (t.val - s) (x - y)) ^ 2) atTop (𝓝 0) := by
          simpa using (hKr.sub
            (tendsto_const_nhds (x := lineHeatKernel α (t.val - s) (x - y)))).pow 2
        simpa using (hsub0.const_mul (lam ^ 2 * M)).mul_const (lineHeatKernel α s y ^ 2)
    rwa [integral_zero] at h
  have hIn_tend_int : Tendsto (fun n ↦ ∫ s in Ioo 0 t.val, In n s) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ ∫ s in Ioo 0 t.val, In n s) atTop
        (𝓝 (∫ _ in Ioo 0 t.val, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun s ↦ K_dom * (√((t.val - s) * s))⁻¹) (fun n ↦ ?_)
        ((integrableOn_Ioo_prod_rpow_neg_half ht_pos).const_mul K_dom) (fun n ↦ ?_) ?_
      · have hm_sy : Measurable (fun p : ℝ × ℝ ↦ lam ^ 2 * M *
            (lineHeatKernel α (t.val + δseq n - p.1) (x - p.2) -
              lineHeatKernel α (t.val - p.1) (x - p.2)) ^ 2 * lineHeatKernel α p.1 p.2 ^ 2) :=
          (measurable_const.mul ((((measurable_lineHeatKernel α).comp
            ((measurable_const.sub measurable_fst).prodMk
              (measurable_const.sub measurable_snd))).sub
            ((measurable_lineHeatKernel α).comp
              ((measurable_const.sub measurable_fst).prodMk
                (measurable_const.sub measurable_snd)))).pow_const 2)).mul
            (((measurable_lineHeatKernel α).comp
              (measurable_fst.prodMk measurable_snd)).pow_const 2)
        exact (hm_sy.aestronglyMeasurable
          (μ := (volume.restrict (Ioo 0 t.val)).prod volume)).integral_prod_right'
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
        exact hIn_le n s hs
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hIn_tend_s s hs
    rwa [integral_zero] at h
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hIn_tend_int
  have hdiff_lp : MemLp (fun q : (ℝ × ℝ) × Ω ↦ Hn n q.1 q.2 - H0 q.1 q.2) 2 (ν.prod μ) :=
    (hHn_lp n).sub hH0_lp
  have hlint : ∫⁻ q, ENNReal.ofReal ((Hn n q.1 q.2 - H0 q.1 q.2) ^ 2) ∂(ν.prod μ) ≤
      ENNReal.ofReal (∫ s in Ioo 0 t.val, In n s) := by
    have hm : AEMeasurable (fun q : (ℝ × ℝ) × Ω ↦
        ENNReal.ofReal ((Hn n q.1 q.2 - H0 q.1 q.2) ^ 2)) (ν.prod μ) :=
      (hdiff_lp.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
    rw [lintegral_prod _ hm]
    dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hm.lintegral_prod_right']
    have hsy : ∀ s ∈ Ioi (0 : ℝ), ∀ y : ℝ,
        ∫⁻ om, ENNReal.ofReal ((Hn n (s, y) om - H0 (s, y) om) ^ 2) ∂μ ≤
          (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal (lam ^ 2 * M *
            (lineHeatKernel α (t.val + δseq n - s) (x - y) -
              lineHeatKernel α (t.val - s) (x - y)) ^ 2 * lineHeatKernel α s y ^ 2)) s :=
      fun s _ y ↦ by
        by_cases hs : s ∈ Ioo 0 t.val
        · rw [indicator_of_mem hs]
          have hZs := hZ_bd ⟨s, hs.1, hs.2.le.trans t.property.2⟩ y
          have hs' : 0 < s ∧ s < t.val := hs
          have hsq : (fun om ↦ (Hn n (s, y) om - H0 (s, y) om) ^ 2) = fun om ↦
              (lam ^ 2 * (lineHeatKernel α (t.val + δseq n - s) (x - y) -
                lineHeatKernel α (t.val - s) (x - y)) ^ 2) *
                (Z om ⟨s, hs.1, hs.2.le.trans t.property.2⟩ y) ^ 2 := by
            ext om; rw [hHn_def n (s, y) om]; dsimp only [H0]
            rw [lineNarrowWedgeMildIntegrand_def]; dsimp only
            rw [dite_eq_left hs, dite_eq_left hs']; ring
          rw [← ofReal_integral_eq_lintegral_ofReal
            (by rw [hsq]; exact hZs.1.integrable_sq.const_mul _)
            (.of_forall fun _ ↦ sq_nonneg _), hsq, integral_const_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (lam ^ 2 * (lineHeatKernel α (t.val + δseq n - s) (x - y) -
                  lineHeatKernel α (t.val - s) (x - y)) ^ 2) *
                ∫ om, (Z om ⟨s, hs.1, hs.2.le.trans t.property.2⟩ y) ^ 2 ∂μ
              ≤ (lam ^ 2 * (lineHeatKernel α (t.val + δseq n - s) (x - y) -
                  lineHeatKernel α (t.val - s) (x - y)) ^ 2) *
                  (M * lineHeatKernel α s y ^ 2) :=
                mul_le_mul_of_nonneg_left hZs.2 (by positivity)
            _ = _ := by ring
        · rw [indicator_of_notMem hs]
          have hns' : ¬(0 < s ∧ s < t.val) := hs
          have h0 : ∀ om, (Hn n (s, y) om - H0 (s, y) om) ^ 2 = 0 := fun om ↦ by
            rw [hHn_def n (s, y) om]; dsimp only [H0]; rw [lineNarrowWedgeMildIntegrand_def]
            dsimp only
            rw [dite_eq_right hs, dite_eq_right hns', sub_self, zero_pow two_ne_zero]
          simp [h0]
    have hIn_int_s : IntegrableOn (In n) (Ioo 0 t.val) volume := by
      have hm_sy : Measurable (fun p : ℝ × ℝ ↦ lam ^ 2 * M *
          (lineHeatKernel α (t.val + δseq n - p.1) (x - p.2) -
            lineHeatKernel α (t.val - p.1) (x - p.2)) ^ 2 * lineHeatKernel α p.1 p.2 ^ 2) :=
        (measurable_const.mul ((((measurable_lineHeatKernel α).comp
          ((measurable_const.sub measurable_fst).prodMk
            (measurable_const.sub measurable_snd))).sub
          ((measurable_lineHeatKernel α).comp
            ((measurable_const.sub measurable_fst).prodMk
              (measurable_const.sub measurable_snd)))).pow_const 2)).mul
          (((measurable_lineHeatKernel α).comp
            (measurable_fst.prodMk measurable_snd)).pow_const 2)
      refine ((integrableOn_Ioo_prod_rpow_neg_half ht_pos).const_mul K_dom).mono'
        ((hm_sy.aestronglyMeasurable
          (μ := (volume.restrict (Ioo 0 t.val)).prod volume)).integral_prod_right') ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
      exact hIn_le n s hs
    calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ,
            ∫⁻ om, ENNReal.ofReal ((Hn n (s, y) om - H0 (s, y) om) ^ 2) ∂μ
        ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal
            (lam ^ 2 * M * (lineHeatKernel α (t.val + δseq n - s) (x - y) -
              lineHeatKernel α (t.val - s) (x - y)) ^ 2 * lineHeatKernel α s y ^ 2)) s :=
          setLIntegral_mono' measurableSet_Ioi fun s hs ↦ lintegral_mono fun y ↦ hsy s hs y
      _ = ∫⁻ s in Ioo 0 t.val, ENNReal.ofReal (In n s) := by
          have hinner : ∀ s, ∫⁻ y : ℝ, (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal
              (lam ^ 2 * M * (lineHeatKernel α (t.val + δseq n - s) (x - y) -
                lineHeatKernel α (t.val - s) (x - y)) ^ 2 * lineHeatKernel α s y ^ 2)) s =
              (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal (In n s)) s := fun s ↦ by
            by_cases hs : s ∈ Ioo 0 t.val
            · simp_rw [indicator_of_mem hs]
              have hi1 := (integrable_lineHeatKernel_sq_mul_sq (t := t.val + δseq n) hα hs.1
                (by linarith [hs.2, hδ_pos n]) x).const_mul (2 * (lam ^ 2 * M))
              have hi2 := (integrable_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 x).const_mul
                (2 * (lam ^ 2 * M))
              have hIy : Integrable (fun y ↦ lam ^ 2 * M *
                  (lineHeatKernel α (t.val + δseq n - s) (x - y) -
                    lineHeatKernel α (t.val - s) (x - y)) ^ 2 * lineHeatKernel α s y ^ 2) :=
                (hi1.add hi2).mono' (((measurable_const.mul
                  ((((measurable_lineHeatKernel α).comp
                    (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
                  ((measurable_lineHeatKernel α).comp
                    (measurable_const.prodMk
                      (measurable_const.sub measurable_id)))).pow_const 2)).mul
                  (((measurable_lineHeatKernel α).comp
                    (measurable_const.prodMk measurable_id)).pow_const 2)).aestronglyMeasurable)
                  (.of_forall fun y ↦ by
                    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
                    have hsq : (lineHeatKernel α (t.val + δseq n - s) (x - y) -
                        lineHeatKernel α (t.val - s) (x - y)) ^ 2 ≤
                        2 * lineHeatKernel α (t.val + δseq n - s) (x - y) ^ 2 +
                        2 * lineHeatKernel α (t.val - s) (x - y) ^ 2 := by
                      nlinarith [sq_nonneg (lineHeatKernel α (t.val + δseq n - s) (x - y) +
                        lineHeatKernel α (t.val - s) (x - y))]
                    have := mul_le_mul_of_nonneg_left hsq
                      (by positivity : 0 ≤ lam ^ 2 * M * lineHeatKernel α s y ^ 2)
                    dsimp only [Pi.add_apply]; linarith)
              rw [← ofReal_integral_eq_lintegral_ofReal hIy (.of_forall fun _ ↦ by positivity)]
            · simp_rw [indicator_of_notMem hs]; rw [lintegral_zero]
          simp_rw [hinner]
          rw [lintegral_indicator measurableSet_Ioo,
            Measure.restrict_restrict measurableSet_Ioo,
            inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
      _ = ENNReal.ofReal (∫ s in Ioo 0 t.val, In n s) :=
          (ofReal_integral_eq_lintegral_ofReal hIn_int_s
            (.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity)).symm
  have hof := ofReal_integral_eq_lintegral_ofReal hdiff_lp.integrable_sq
    (.of_forall fun _ ↦ sq_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioo
    fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)).mp (hof.symm ▸ hlint)

private lemma mild_nw_of_posTimeMartingale {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T α lam M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hZ_meas : Measurable Z)
    (hZ_mart : IsPosTimeSheMartingale μ ℱ T α lam Z)
    (hRep : ∀ (a b : ℝ) (ha : 0 < a) (_ : a ≤ b) (hb : b ≤ T) (φ : ℝ → ℝ)
      (_ : ContDiff ℝ ∞ φ) (_ : HasCompactSupport φ),
      let H : ℝ × ℝ → Ω → ℝ := fun z om ↦
        if h : z.1 ∈ Ioc a b then lam * Z om ⟨z.1, ha.trans h.1, h.2.trans hb⟩ z.2 * φ z.2 else 0
      IsLinePredictableWalshIntegrand μ ℱ T H ∧ shePosLinearMartingale α a Z φ b =ᵐ[μ] J H)
    (hZ_bd : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun om ↦ Z om s y) 2 μ ∧ ∫ om, (Z om s y) ^ 2 ∂μ ≤ M * lineHeatKernel α s.val y ^ 2)
    (hZ_unif : ∀ (s : Ioc (0 : ℝ) T) {r : ℝ}, 0 < r → r ≤ s.val → ∀ y : ℝ,
      MemLp (fun om ↦ Z om s y) 2 μ ∧
      ∫ om, (Z om s y) ^ 2 ∂μ ≤ (M * (2 * Real.pi * α * r)⁻¹) * Real.exp (0 * |y|))
    (hZ_trace : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ ↦ if h : t ∈ Ioc (0 : ℝ) T then
          ∫ om, (lineSpatialPairing (Z om ⟨t, h⟩) φ - φ 0) ^ 2 ∂μ else 0) (𝓝[>] 0) (𝓝 0))
    (t : Ioc (0 : ℝ) T) (x : ℝ) :
    IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam Z t x) ∧
    (fun om ↦ Z om t x) =ᵐ[μ]
      fun om ↦ lineHeatKernel α t.val x + J (lineNarrowWedgeMildIntegrand α lam Z t x) om := by
  let ν := posHalfLineSpaceTimeMeasure
  have ht_pos : 0 < t.val := t.property.1
  let δseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δseq n := fun n ↦ by dsimp only [δseq]; positivity
  have hδ_le : ∀ n, δseq n ≤ 1 := fun n ↦ by
    dsimp only [δseq]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδ_tend : Tendsto δseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Hn : ℕ → ℝ × ℝ → Ω → ℝ := fun n z om ↦
    if h : z.1 ∈ Ioo 0 t.val then
      lam * Z om ⟨z.1, h.1, h.2.le.trans t.property.2⟩ z.2 *
        lineHeatKernel α (t.val + δseq n - z.1) (x - z.2)
    else 0
  let H0 : ℝ × ℝ → Ω → ℝ := lineNarrowWedgeMildIntegrand α lam Z t x
  have hs3 : ∀ n, IsLinePredictableWalshIntegrand μ ℱ T (Hn n) ∧
      Integrable (fun om ↦ ∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) μ ∧
      (fun om ↦ (∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) -
        lineHeatKernel α (t.val + δseq n) x) =ᵐ[μ] J (Hn n) := fun n ↦
    duhamel_nw_zero_mollified hα hM hJ hZ_meas hZ_mart hRep hZ_bd hZ_unif hZ_trace t x
      (δseq n) (hδ_pos n)
  have hmoll := tendsto_mollify_L1 (F := fun om ↦ Z om t) hα
    (by positivity : 0 ≤ M * (2 * Real.pi * α * t.val)⁻¹)
    le_rfl x ((continuous_eval_const t).measurable.comp hZ_meas)
    (fun y ↦ hZ_unif t ht_pos le_rfl y) hδ_pos hδ_le hδ_tend
  have hdet_tend : Tendsto (fun n ↦ lineHeatKernel α (t.val + δseq n) x)
      atTop (𝓝 (lineHeatKernel α t.val x)) :=
    (tendsto_lineHeatKernel_r hα ht_pos x).comp
      (by simpa using (tendsto_const_nhds (x := t.val)).add hδ_tend)
  let K0_nw : ℝ := lam ^ 2 * M * (√t.val / (2 * √(Real.pi * α))) * lineHeatKernel α t.val x ^ 2
  have hH0_aesm : AEStronglyMeasurable (Function.uncurry H0) (ν.prod μ) := by
    have hrat : Measurable (fun q : (ℝ × ℝ) × Ω ↦
        lineHeatKernel α (t.val - q.1.1) (x - q.1.2) /
          lineHeatKernel α (t.val + δseq 0 - q.1.1) (x - q.1.2)) :=
      ((measurable_lineHeatKernel α).comp
        ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
          (measurable_const.sub (measurable_snd.comp measurable_fst)))).div
        ((measurable_lineHeatKernel α).comp
          ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
            (measurable_const.sub (measurable_snd.comp measurable_fst))))
    refine (((hs3 0).1.memLp.aestronglyMeasurable.mul hrat.aestronglyMeasurable).indicator
      ((measurableSet_Ioo (a := (0 : ℝ)) (b := t.val)).preimage
        (measurable_fst.comp measurable_fst))).congr (.of_forall fun q ↦ ?_)
    dsimp only [Function.uncurry, H0, Hn]
    rw [lineNarrowWedgeMildIntegrand_def]
    by_cases h : q.1.1 ∈ Ioo 0 t.val
    · have h' : 0 < q.1.1 ∧ q.1.1 < t.val := h
      have hpre : q ∈ (Prod.fst ∘ Prod.fst) ⁻¹' Ioo 0 t.val := h
      rw [indicator_of_mem hpre]; dsimp only [Pi.mul_apply, Function.uncurry]
      rw [dite_eq_left h, dite_eq_left h']
      have hne : lineHeatKernel α (t.val + δseq 0 - q.1.1) (x - q.1.2) ≠ 0 :=
        (lineHeatKernel_pos hα (by linarith [h.2, hδ_pos 0]) _).ne'
      field_simp [hne]
    · have hn' : ¬(0 < q.1.1 ∧ q.1.1 < t.val) := h
      have hpre : q ∉ (Prod.fst ∘ Prod.fst) ⁻¹' Ioo 0 t.val := h
      rw [indicator_of_notMem hpre, dite_eq_right hn']
  have hH0_lp : MemLp (Function.uncurry H0) 2 (ν.prod μ) := by
    have hlint : ∫⁻ q, ENNReal.ofReal ((H0 q.1 q.2) ^ 2) ∂(ν.prod μ) ≤
        ENNReal.ofReal (∫ s in Ioo 0 t.val, K0_nw * (√((t.val - s) * s))⁻¹) := by
      have hm : AEMeasurable (fun q : (ℝ × ℝ) × Ω ↦ ENNReal.ofReal ((H0 q.1 q.2) ^ 2))
          (ν.prod μ) := (hH0_aesm.aemeasurable.pow_const 2).ennreal_ofReal
      rw [lintegral_prod _ hm]
      dsimp only [ν]
      rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hm.lintegral_prod_right']
      have hsy : ∀ s ∈ Ioi (0 : ℝ), ∀ y : ℝ,
          ∫⁻ om, ENNReal.ofReal ((H0 (s, y) om) ^ 2) ∂μ ≤
            (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal (lam ^ 2 * M *
              (lineHeatKernel α (t.val - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2))) s :=
        fun s _ y ↦ by
          by_cases hs : s ∈ Ioo 0 t.val
          · rw [indicator_of_mem hs]
            have hZs := hZ_bd ⟨s, hs.1, hs.2.le.trans t.property.2⟩ y
            have hs' : 0 < s ∧ s < t.val := hs
            have hsq : (fun om ↦ (H0 (s, y) om) ^ 2) = fun om ↦
                (lam ^ 2 * lineHeatKernel α (t.val - s) (x - y) ^ 2) *
                  (Z om ⟨s, hs.1, hs.2.le.trans t.property.2⟩ y) ^ 2 := by
              ext om; dsimp only [H0]; rw [lineNarrowWedgeMildIntegrand_def]; dsimp only
              rw [dite_eq_left hs']; ring
            rw [← ofReal_integral_eq_lintegral_ofReal
              (by rw [hsq]; exact hZs.1.integrable_sq.const_mul _)
              (.of_forall fun _ ↦ sq_nonneg _), hsq, integral_const_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            calc (lam ^ 2 * lineHeatKernel α (t.val - s) (x - y) ^ 2) *
                  ∫ om, (Z om ⟨s, hs.1, hs.2.le.trans t.property.2⟩ y) ^ 2 ∂μ
                ≤ (lam ^ 2 * lineHeatKernel α (t.val - s) (x - y) ^ 2) *
                    (M * lineHeatKernel α s y ^ 2) :=
                  mul_le_mul_of_nonneg_left hZs.2 (by positivity)
              _ = _ := by ring
          · rw [indicator_of_notMem hs]
            have hns' : ¬(0 < s ∧ s < t.val) := hs
            have h0 : ∀ om, (H0 (s, y) om) ^ 2 = 0 := fun om ↦ by
              dsimp only [H0]; rw [lineNarrowWedgeMildIntegrand_def]; dsimp only
              rw [dite_eq_right hns', zero_pow two_ne_zero]
            simp [h0]
      calc ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, ∫⁻ om, ENNReal.ofReal ((H0 (s, y) om) ^ 2) ∂μ
          ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal
              (lam ^ 2 * M * (lineHeatKernel α (t.val - s) (x - y) ^ 2 *
                lineHeatKernel α s y ^ 2))) s :=
            setLIntegral_mono' measurableSet_Ioi fun s hs ↦ lintegral_mono fun y ↦ hsy s hs y
        _ = ∫⁻ s in Ioo 0 t.val, ENNReal.ofReal (K0_nw * (√((t.val - s) * s))⁻¹) := by
            have hinner : ∀ s, ∫⁻ y : ℝ, (Ioo 0 t.val).indicator (fun s ↦ ENNReal.ofReal
                (lam ^ 2 * M * (lineHeatKernel α (t.val - s) (x - y) ^ 2 *
                  lineHeatKernel α s y ^ 2))) s =
                (Ioo 0 t.val).indicator (fun s ↦
                  ENNReal.ofReal (K0_nw * (√((t.val - s) * s))⁻¹)) s := fun s ↦ by
              by_cases hs : s ∈ Ioo 0 t.val
              · simp_rw [indicator_of_mem hs]
                rw [← ofReal_integral_eq_lintegral_ofReal
                  ((integrable_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 x).const_mul _)
                  (.of_forall fun _ ↦ by positivity),
                  integral_const_mul, integral_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 x]
                congr 1; dsimp only [K0_nw]; ring
              · simp_rw [indicator_of_notMem hs]; rw [lintegral_zero]
            simp_rw [hinner]
            rw [lintegral_indicator measurableSet_Ioo,
              Measure.restrict_restrict measurableSet_Ioo,
              inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
        _ = ENNReal.ofReal (∫ s in Ioo 0 t.val, K0_nw * (√((t.val - s) * s))⁻¹) :=
            (ofReal_integral_eq_lintegral_ofReal
              ((integrableOn_Ioo_prod_rpow_neg_half ht_pos).const_mul K0_nw)
              (.of_forall fun _ ↦ by positivity)).symm
    exact memLp_two_of_lintegral_sq_le hH0_aesm (hlint.trans_lt ENNReal.ofReal_lt_top)
  have hHn_tend := mild_nw_Hn_tendsto_L2 hα hM hZ_bd t x hδ_pos hδ_le hδ_tend
    (fun _ _ _ ↦ rfl) (fun n ↦ (hs3 n).1.memLp) hH0_lp
  have hH0_pred : IsLinePredictableWalshIntegrand μ ℱ T H0 :=
    isLinePredictableWalshIntegrand_of_tendsto_L2 (fun n ↦ (hs3 n).1) hH0_lp hHn_tend
  have hJH_L1 : Tendsto (fun n ↦ ∫ om, |J (Hn n) om - J H0 om| ∂μ) atTop (𝓝 0) :=
    tendsto_L1_of_tendsto_L2 (fun n ↦ (hJ.isometry _ (hs3 n).1).1.sub (hJ.isometry _ hH0_pred).1)
      (hJ.tendsto_L2 (fun n ↦ (hs3 n).1) hH0_pred hHn_tend)
  have hLHS_L1 : Tendsto (fun n ↦ ∫ om,
      |((∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) -
          lineHeatKernel α (t.val + δseq n) x) -
        (Z om t x - lineHeatKernel α t.val x)| ∂μ) atTop (𝓝 0) := by
    have hdet0 : Tendsto (fun n ↦ |lineHeatKernel α (t.val + δseq n) x -
        lineHeatKernel α t.val x|) atTop (𝓝 0) := by
      simpa using (hdet_tend.sub (tendsto_const_nhds (x := lineHeatKernel α t.val x))).abs
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (by simpa using hmoll.2.add hdet0)
    have hi1 : Integrable (fun om ↦
        |(∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) - Z om t x|) μ :=
      ((hmoll.1 n).sub ((hZ_bd t x).1.integrable one_le_two)).abs
    have hi2 := integrable_const (μ := μ) |lineHeatKernel α (t.val + δseq n) x -
        lineHeatKernel α t.val x|
    calc ∫ om, |((∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) -
            lineHeatKernel α (t.val + δseq n) x) -
          (Z om t x - lineHeatKernel α t.val x)| ∂μ
        ≤ ∫ om, (|(∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) - Z om t x| +
            |lineHeatKernel α (t.val + δseq n) x - lineHeatKernel α t.val x|) ∂μ :=
          integral_mono (((hmoll.1 n).sub (integrable_const _)).sub
            (((hZ_bd t x).1.integrable one_le_two).sub (integrable_const _))).abs
            (hi1.add hi2) fun om ↦ by
              have hs : (∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) -
                  lineHeatKernel α (t.val + δseq n) x - (Z om t x - lineHeatKernel α t.val x) =
                  ((∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) - Z om t x) -
                  (lineHeatKernel α (t.val + δseq n) x - lineHeatKernel α t.val x) := by ring
              rw [hs]; exact abs_sub _ _
      _ = (∫ om, |(∫ y, Z om t y * lineHeatKernel α (δseq n) (x - y)) - Z om t x| ∂μ) +
            |lineHeatKernel α (t.val + δseq n) x - lineHeatKernel α t.val x| := by
          rw [integral_add hi1 hi2, integral_const, Measure.real_def, measure_univ,
            ENNReal.toReal_one, one_smul]
  have hae_mild := ae_eq_of_tendsto_L1 (fun n ↦ (hs3 n).2.2)
    (fun n ↦ (((hmoll.1 n).sub (integrable_const _)).sub
      (((hZ_bd t x).1.integrable one_le_two).sub (integrable_const _))).abs)
    (fun n ↦ (((hJ.isometry _ (hs3 n).1).1.sub (hJ.isometry _ hH0_pred).1).integrable
      one_le_two).abs)
    ((((hZ_bd t x).1.integrable one_le_two).sub (integrable_const _)).sub
      ((hJ.isometry _ hH0_pred).1.integrable one_le_two)).abs
    hLHS_L1 hJH_L1
  refine ⟨hH0_pred, hae_mild.mono fun om hp ↦ ?_⟩
  simp only [Pi.sub_apply] at hp
  dsimp only [H0] at hp
  linarith

private theorem exists_lifted_narrowWedgeMildShe_of_martingale
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsNarrowWedgeSheMartingaleSolution μ ℱ T α lam Z) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (μ' : Measure Ω') (_ : IsProbabilityMeasure μ')
      (ℱ' : Filtration ℝ mΩ') (W : (ℝ × ℝ → ℝ) → Ω × Ω' → ℝ)
      (J : (ℝ × ℝ → Ω × Ω' → ℝ) → Ω × Ω' → ℝ),
      IsLineWalshIntegralFor (μ.prod μ') (prodFiltration ℱ ℱ') T W J ∧
      IsNarrowWedgeMildSheSolution (μ.prod μ') (prodFiltration ℱ ℱ') T J α lam
        (fun p : Ω × Ω' ↦ Z p.1) := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  obtain ⟨Ω', mΩ', μ', hprob', ℱ', W, J, hJ, hRep⟩ :=
    exists_lifted_walshIntegral_of_posTimeSheMartingale hT (hZ.toPosTimeSheMartingale hα)
  let μp : Measure (Ω × Ω') := μ.prod μ'
  let ℱp : Filtration ℝ (mΩ.prod mΩ') := prodFiltration ℱ ℱ'
  let Zp : Ω × Ω' → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun p ↦ Z p.1
  have hZp_mart : IsPosTimeSheMartingale μp ℱp T α lam Zp :=
    (hZ.toPosTimeSheMartingale hα).prod_fst (μ' := μ') (ℱ' := ℱ')
  rcases hZ.growth with ⟨M, hM, hZbd⟩
  have hZp_meas : Measurable Zp := hZ.measurable.comp measurable_fst
  have hZp_ad : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      ∃ Y, Measurable[ℱp t.val] Y ∧ (fun p ↦ Zp p t x) =ᵐ[μp] Y := fun t x ↦ by
    obtain ⟨Y, hYm, hYae⟩ := hZ.adapted t x
    exact ⟨fun p ↦ Y p.1, hYm.comp (@measurable_fst Ω Ω' (ℱ t.val) (ℱ' t.val)),
      Measure.quasiMeasurePreserving_fst.ae_eq_comp hYae⟩
  have hmp : MeasurePreserving Prod.fst μp μ :=
    ⟨measurable_fst, by dsimp only [μp]; rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hZp_bd : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun p : Ω × Ω' ↦ Zp p s y) 2 μp ∧
      ∫ p, (Zp p s y) ^ 2 ∂μp ≤ M * lineHeatKernel α s.val y ^ 2 := fun s y ↦ by
    have h1 := hZbd s y
    refine ⟨h1.1.comp_measurePreserving hmp, ?_⟩
    have heq : ∫ p, (Zp p s y) ^ 2 ∂μp = ∫ om, (Z om s y) ^ 2 ∂μ := by
      rw [← hmp.map_eq, integral_map measurable_fst.aemeasurable
        (by rw [hmp.map_eq]; exact h1.1.integrable_sq.aestronglyMeasurable)]
    rw [heq]; exact h1.2
  have hZp_unif : ∀ (s : Ioc (0 : ℝ) T) {r : ℝ}, 0 < r → r ≤ s.val → ∀ y : ℝ,
      MemLp (fun p : Ω × Ω' ↦ Zp p s y) 2 μp ∧
      ∫ p, (Zp p s y) ^ 2 ∂μp ≤ (M * (2 * Real.pi * α * r)⁻¹) * Real.exp (0 * |y|) :=
    fun s r hr hrs y ↦ by
      refine ⟨(hZp_bd s y).1, (hZp_bd s y).2.trans ?_⟩
      rw [zero_mul, Real.exp_zero, mul_one]
      have hK : lineHeatKernel α s.val y ≤ (2 * Real.pi * α * r) ^ (-(1 / 2 : ℝ)) :=
        (lineHeatKernel_le hα s.property.1 y).trans (Real.rpow_le_rpow_of_nonpos (by positivity)
          (mul_le_mul_of_nonneg_left hrs (by positivity)) (by norm_num))
      have hK2 : lineHeatKernel α s.val y ^ 2 ≤ (2 * Real.pi * α * r)⁻¹ := by
        calc lineHeatKernel α s.val y ^ 2
            ≤ ((2 * Real.pi * α * r) ^ (-(1 / 2 : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _) hK 2
          _ = (2 * Real.pi * α * r) ^ (-(1 / 2 : ℝ) * (2 : ℕ)) :=
              (Real.rpow_mul_natCast (by positivity) _ 2).symm
          _ = (2 * Real.pi * α * r)⁻¹ := by
              rw [show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left hK2 hM
  have hZp_trace : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ ↦ if h : t ∈ Ioc (0 : ℝ) T then
          ∫ p, (lineSpatialPairing (Zp p ⟨t, h⟩) φ - φ 0) ^ 2 ∂μp else 0) (𝓝[>] 0) (𝓝 0) :=
    fun φ hφ hsupp ↦ (hZ.init_trace φ hφ hsupp).congr fun t ↦ by
      by_cases ht : t ∈ Ioc (0 : ℝ) T
      · have ht_pos : 0 < t := ht.1
        rw [dite_eq_left ht, dite_eq_left ht]
        have hmem : MemLp (fun om ↦ lineSpatialPairing (Z om ⟨t, ht⟩) φ - φ 0) 2 μ :=
          (memLp_lineSpatialPairing_of_bdd ((continuous_eval_const _).measurable.comp hZ.measurable)
            (by positivity : 0 ≤ M * (2 * Real.pi * α * t)⁻¹)
            (fun y ↦ by
              have h1 := hZbd ⟨t, ht⟩ y
              refine ⟨h1.1, h1.2.trans ?_⟩
              have hK := lineHeatKernel_le hα ht_pos y
              have hK2 : lineHeatKernel α t y ^ 2 ≤ (2 * Real.pi * α * t)⁻¹ := by
                calc lineHeatKernel α t y ^ 2
                    ≤ ((2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ))) ^ 2 :=
                      pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _) hK 2
                  _ = (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ) * (2 : ℕ)) :=
                      (Real.rpow_mul_natCast (by positivity) _ 2).symm
                  _ = (2 * Real.pi * α * t)⁻¹ := by
                      rw [show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
              exact mul_le_mul_of_nonneg_left hK2 hM)
            hφ.continuous hsupp).sub (memLp_const _)
        exact (by rw [← hmp.map_eq, integral_map measurable_fst.aemeasurable
          (by rw [hmp.map_eq]; exact hmem.integrable_sq.aestronglyMeasurable)] :
            ∫ p, (lineSpatialPairing (Zp p ⟨t, ht⟩) φ - φ 0) ^ 2 ∂μp =
            ∫ om, (lineSpatialPairing (Z om ⟨t, ht⟩) φ - φ 0) ^ 2 ∂μ).symm
      · rw [dite_eq_right ht, dite_eq_right ht]
  have hZp_mild : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μp ℱp T (lineNarrowWedgeMildIntegrand α lam Zp t x) ∧
      (fun p ↦ Zp p t x) =ᵐ[μp]
        fun p ↦ lineHeatKernel α t.val x + J (lineNarrowWedgeMildIntegrand α lam Zp t x) p :=
    fun t x ↦
      mild_nw_of_posTimeMartingale hα hM hJ hZp_meas hZp_mart hRep hZp_bd hZp_unif hZp_trace t x
  exact ⟨Ω', mΩ', μ', hprob', ℱ', W, J, hJ, ⟨hZp_meas, hZp_ad, ⟨M, hM, hZp_bd⟩, hZp_mild⟩⟩

/-- **Path-law uniqueness for the narrow-wedge Bertini–Giacomin martingale problem**: any two
narrow-wedge SHE martingale solutions have the exact same path law on
$C((0, T], C(\mathbb{R}))$. -/
public theorem narrowWedgeSheMartingale_law_unique {Ω₁ Ω₂ : Type*}
    [mΩ₁ : MeasurableSpace Ω₁] [mΩ₂ : MeasurableSpace Ω₂] {T α lam : ℝ}
    {μ₁ : Measure Ω₁} {ℱ₁ : Filtration ℝ mΩ₁} {Z₁ : Ω₁ → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    {μ₂ : Measure Ω₂} {ℱ₂ : Filtration ℝ mΩ₂} {Z₂ : Ω₂ → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hα : 0 < α) (hT : 0 < T)
    (hZ₁ : IsNarrowWedgeSheMartingaleSolution μ₁ ℱ₁ T α lam Z₁)
    (hZ₂ : IsNarrowWedgeSheMartingaleSolution μ₂ ℱ₂ T α lam Z₂) :
    μ₁.map Z₁ = μ₂.map Z₂ := by
  have : IsProbabilityMeasure μ₁ := hZ₁.isProbabilityMeasure
  have : IsProbabilityMeasure μ₂ := hZ₂.isProbabilityMeasure
  obtain ⟨_, _, μ₁', _, _, _, _, hJ₁, hm₁⟩ :=
    exists_lifted_narrowWedgeMildShe_of_martingale hα hT hZ₁
  obtain ⟨_, _, μ₂', _, _, _, _, hJ₂, hm₂⟩ :=
    exists_lifted_narrowWedgeMildShe_of_martingale hα hT hZ₂
  have h1 : (μ₁.prod μ₁').map (fun p ↦ Z₁ p.1) = μ₁.map Z₁ := by
    change (μ₁.prod μ₁').map (Z₁ ∘ Prod.fst) = μ₁.map Z₁
    rw [← Measure.map_map hZ₁.measurable measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  have h2 : (μ₂.prod μ₂').map (fun p ↦ Z₂ p.1) = μ₂.map Z₂ := by
    change (μ₂.prod μ₂').map (Z₂ ∘ Prod.fst) = μ₂.map Z₂
    rw [← Measure.map_map hZ₂.measurable measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  rw [← h1, ← h2]
  exact narrowWedgeMildShe_law_unique hα hT hJ₁ hJ₂ hm₁ hm₂

end NarrowWedgeMartingaleToMild

end ProbabilityTheory
