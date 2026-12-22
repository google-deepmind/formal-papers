module

public import PaperLib.InformationTheory.FisherInformation.Score.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Product Tensorization of Parametric Scores, Fisher Information, and Bernoulli Witnesses

Binary product and finite `Measure.pi` tensorization for parametric quadratic-mean scores
(`HasScoreAt`) and extended-real Fisher information (`fisherInfo`), together with the explicit
Bernoulli family on `Bool` and `[Nontrivial]` separation witnesses.

## Main declarations

- `InformationTheory.HasScoreAt.memLp_prod_add`, `InformationTheory.HasScoreAt.prod`,
  `InformationTheory.HasScoreAt.fisherInfo_prod`: binary product score tensorization and Fisher
  information additivity.
- `InformationTheory.HasScoreAt.memLp_pi_sum`, `InformationTheory.HasScoreAt.pi`,
  `InformationTheory.HasScoreAt.fisherInfo_pi`: finite homogeneous `Measure.pi` score tensorization
  and cardinality scaling.
- `InformationTheory.bernoulliParamMeasure`, `InformationTheory.bernoulliScoreFun`,
  `InformationTheory.bernoulliScore`, `InformationTheory.hasScoreAt_bernoulliParamMeasure`,
  `InformationTheory.fisherInfo_bernoulliParamMeasure`: explicit Bernoulli model on `Bool`.
- `InformationTheory.sqHellingerDist_dirac_true_false`,
  `InformationTheory.exists_pos_lt_top_fisherInfo_bool`,
  `InformationTheory.exists_eq_zero_fisherInfo_bool`,
  `InformationTheory.exists_isProbabilityMeasure_fisherInfo_eq_top_bool`,
  `InformationTheory.exists_nontrivial_hasScoreAt_bool`,
  `InformationTheory.exists_isProbabilityMeasure_not_hasScoreAt_bool`: sharpness and `[Nontrivial]`
  witnesses on `Bool`.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace InformationTheory

section ProductAndPiTensorization

private lemma rnDeriv_prod_of_ac {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {A μ₁ : Measure Ω₁} {B μ₂ : Measure Ω₂}
    [IsFiniteMeasure A] [IsFiniteMeasure B] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hA : A ≪ μ₁) (hB : B ≪ μ₂) :
    A.prod B ≪ μ₁.prod μ₂ ∧ (A.prod B).rnDeriv (μ₁.prod μ₂) =ᵐ[μ₁.prod μ₂]
      fun z ↦ A.rnDeriv μ₁ z.1 * B.rnDeriv μ₂ z.2 := by
  have hprod : A.prod B =
      (μ₁.prod μ₂).withDensity (fun z ↦ A.rnDeriv μ₁ z.1 * B.rnDeriv μ₂ z.2) := by
    conv_lhs =>
      rw [← Measure.withDensity_rnDeriv_eq A μ₁ hA, ← Measure.withDensity_rnDeriv_eq B μ₂ hB]
    exact prod_withDensity (Measure.measurable_rnDeriv A μ₁) (Measure.measurable_rnDeriv B μ₂)
  rw [hprod]
  exact ⟨withDensity_absolutelyContinuous _ _, Measure.rnDeriv_withDensity _
    (((Measure.measurable_rnDeriv A μ₁).comp measurable_fst).mul
      ((Measure.measurable_rnDeriv B μ₂).comp measurable_snd))⟩

/-- Additive product score $(x_1, x_2) \mapsto u(x_1) + v(x_2)$ belongs to
$L^2(P_\theta \otimes Q_\theta)$. -/
theorem HasScoreAt.memLp_prod_add {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : ℝ → Measure Ω₁} {Q : ℝ → Measure Ω₂} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} {v : Lp ℝ 2 (Q θ)} (hP : HasScoreAt P θ u) (hQ : HasScoreAt Q θ v) :
    MemLp (fun z : Ω₁ × Ω₂ ↦ u z.1 + v z.2) 2 ((P θ).prod (Q θ)) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have : IsProbabilityMeasure (Q θ) := hQ.isProbabilityMeasure
  exact ((Lp.memLp u).comp_measurePreserving measurePreserving_fst).add
    ((Lp.memLp v).comp_measurePreserving measurePreserving_snd)

/-- Tensorization of parametric scores on binary product experiments $t \mapsto P_t \otimes Q_t$. -/
theorem HasScoreAt.prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : ℝ → Measure Ω₁} {Q : ℝ → Measure Ω₂} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} {v : Lp ℝ 2 (Q θ)} (hP : HasScoreAt P θ u) (hQ : HasScoreAt Q θ v) :
    HasScoreAt (fun t ↦ (P t).prod (Q t)) θ
      ((hP.memLp_prod_add hQ).toLp (fun z : Ω₁ × Ω₂ ↦ u z.1 + v z.2)) := by
  have hP₀ : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hQ₀ : IsProbabilityMeasure (Q θ) := hQ.isProbabilityMeasure
  have hprob : ∀ᶠ h in 𝓝 0, IsProbabilityMeasure ((P (θ + h)).prod (Q (θ + h))) := by
    filter_upwards [hP.eventually_isProbabilityMeasure, hQ.eventually_isProbabilityMeasure] with
      _ _ _; exact inferInstance
  refine hasScoreAt_iff.mpr ⟨inferInstance, hprob, ?_⟩
  let w := (hP.memLp_prod_add hQ).toLp (fun z : Ω₁ × Ω₂ ↦ u z.1 + v z.2)
  have hupper_lim : Tendsto
      (fun h : ℝ ↦ 3 * (h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) (P (θ + h)) h u) +
        3 * (h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (Q θ) (Q (θ + h)) h v) +
        (3 / 2) * ‖u‖ ^ 2 * sqHellingerDist (Q θ) (Q (θ + h))) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((hP.tendsto_dqmRemainderSq.const_mul 3).add (hQ.tendsto_dqmRemainderSq.const_mul 3)).add
        ((hQ.tendsto_sqHellingerDist.mono_left nhdsWithin_le_nhds).const_mul ((3 / 2) * ‖u‖ ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun _ ↦
      mul_nonneg (sq_nonneg _) (MeasureTheory.dqmRemainderSq_nonneg _ _ _ _)) ?_
  filter_upwards [nhdsWithin_le_nhds hP.eventually_isProbabilityMeasure,
    nhdsWithin_le_nhds hQ.eventually_isProbabilityMeasure, self_mem_nhdsWithin] with
    h hPh hQh hh_ne
  have : IsProbabilityMeasure (P (θ + h)) := hPh
  have : IsProbabilityMeasure (Q (θ + h)) := hQh; have hh0 : h ≠ 0 := hh_ne
  let P₁ := P (θ + h); let Q₁ := Q (θ + h); let μ₁ := P θ + P₁; let μ₂ := Q θ + Q₁
  let ν := μ₁.prod μ₂
  have hP₀μ : P θ ≪ μ₁ := Measure.AbsolutelyContinuous.rfl.add_right P₁
  have hQ₁μ : Q₁ ≪ μ₂ := Measure.AbsolutelyContinuous.rfl.add_right' (Q θ)
  obtain ⟨hPQ₀_ac, hPQ₀_rn⟩ :=
    rnDeriv_prod_of_ac hP₀μ ((Measure.AbsolutelyContinuous.rfl (μ := Q θ)).add_right Q₁)
  obtain ⟨hPQ₁_ac, hPQ₁_rn⟩ :=
    rnDeriv_prod_of_ac ((Measure.AbsolutelyContinuous.rfl (μ := P₁)).add_right' (P θ)) hQ₁μ
  let r₁ : Ω₁ → ℝ := fun x ↦ √((P₁.rnDeriv μ₁ x).toReal) -
    √(((P θ).rnDeriv μ₁ x).toReal) - (h / 2) * u x * √(((P θ).rnDeriv μ₁ x).toReal)
  let r₂ : Ω₂ → ℝ := fun y ↦ √((Q₁.rnDeriv μ₂ y).toReal) -
    √(((Q θ).rnDeriv μ₂ y).toReal) - (h / 2) * v y * √(((Q θ).rnDeriv μ₂ y).toReal)
  let dQ : Ω₂ → ℝ := fun y ↦ (√((Q₁.rnDeriv μ₂ y).toReal) - √(((Q θ).rnDeriv μ₂ y).toReal)) ^ 2
  let g₁ : Ω₁ × Ω₂ → ℝ := fun z ↦ 3 * (r₁ z.1 ^ 2 * (Q₁.rnDeriv μ₂ z.2).toReal)
  let g₂ : Ω₁ × Ω₂ → ℝ := fun z ↦ 3 * (((P θ).rnDeriv μ₁ z.1).toReal * r₂ z.2 ^ 2)
  let g₃ : Ω₁ × Ω₂ → ℝ := fun z ↦
    (3 * (h / 2) ^ 2) * ((((P θ).rnDeriv μ₁ z.1).toReal * u z.1 ^ 2) * dQ z.2)
  have hg₁_int : Integrable g₁ ν := ((MeasureTheory.integrable_dqmIntegrand (P θ) P₁ h u).mul_prod
      (integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top Q₁ Set.univ)))
      ).const_mul 3
  have hg₂_int : Integrable g₂ ν :=
    ((integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top (P θ) Set.univ))
      ).mul_prod (MeasureTheory.integrable_dqmIntegrand (Q θ) Q₁ h v)).const_mul 3
  have hg₃_int : Integrable g₃ ν :=
    (((integrable_toReal_rnDeriv_mul_iff hP₀μ).mpr (Lp.memLp u).integrable_sq).mul_prod
      ((integrable_sqHellingerIntegrand (Q θ) Q₁).congr
        (ae_of_all _ fun _ ↦ by dsimp [dQ]; ring))).const_mul (3 * (h / 2) ^ 2)
  let f_lhs : Ω₁ × Ω₂ → ℝ := fun z ↦
    (√(((P₁.prod Q₁).rnDeriv ν z).toReal) - √((((P θ).prod (Q θ)).rnDeriv ν z).toReal) -
      (h / 2) * w z * √((((P θ).prod (Q θ)).rnDeriv ν z).toReal)) ^ 2
  have h_pt : ∀ᵐ z ∂ν, f_lhs z ≤ g₁ z + g₂ z + g₃ z := by
    filter_upwards [hPQ₀_rn, hPQ₁_rn,
      Measure.ae_rnDeriv_ne_zero_imp_of_ae ν (MemLp.coeFn_toLp (hP.memLp_prod_add hQ))] with
      z hz₀ hz₁ hwz
    dsimp only [f_lhs, g₁, g₂, g₃, dQ]
    have hw_prod : (h / 2) * w z * √((((P θ).prod (Q θ)).rnDeriv ν z).toReal) =
        (h / 2) * (u z.1 + v z.2) * √((((P θ).prod (Q θ)).rnDeriv ν z).toReal) := by
      by_cases h0 : ((P θ).prod (Q θ)).rnDeriv ν z = 0
      · simp [h0]
      · rw [hwz h0]
    rw [hw_prod, show (((P θ).prod (Q θ)).rnDeriv ν z).toReal =
        ((P θ).rnDeriv μ₁ z.1).toReal * ((Q θ).rnDeriv μ₂ z.2).toReal by
          rw [hz₀, ENNReal.toReal_mul],
      show ((P₁.prod Q₁).rnDeriv ν z).toReal =
        (P₁.rnDeriv μ₁ z.1).toReal * (Q₁.rnDeriv μ₂ z.2).toReal by
          rw [hz₁, ENNReal.toReal_mul],
      Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
    set sp₀ := √(((P θ).rnDeriv μ₁ z.1).toReal)
    set sp₁ := √((P₁.rnDeriv μ₁ z.1).toReal)
    set sq₀ := √(((Q θ).rnDeriv μ₂ z.2).toReal)
    set sq₁ := √((Q₁.rnDeriv μ₂ z.2).toReal)
    have hsp₀2 : sp₀ ^ 2 = ((P θ).rnDeriv μ₁ z.1).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    have hsq₁2 : sq₁ ^ 2 = (Q₁.rnDeriv μ₂ z.2).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    set a := r₁ z.1 * sq₁; set b := sp₀ * r₂ z.2
    set c := (h / 2) * (u z.1 * sp₀) * (sq₁ - sq₀)
    have hdec : sp₁ * sq₁ - sp₀ * sq₀ - (h / 2) * (u z.1 + v z.2) * (sp₀ * sq₀) = a + b + c := by
      dsimp [a, b, c, r₁, r₂, sp₀, sp₁, sq₀, sq₁]; ring
    have ha2 : r₁ z.1 ^ 2 * (Q₁.rnDeriv μ₂ z.2).toReal = a ^ 2 := by
      dsimp [a]; rw [← hsq₁2]; ring
    have hb2 : ((P θ).rnDeriv μ₁ z.1).toReal * r₂ z.2 ^ 2 = b ^ 2 := by
      dsimp [b]; rw [← hsp₀2]; ring
    have hc2 : (3 * (h / 2) ^ 2) *
        ((((P θ).rnDeriv μ₁ z.1).toReal * u z.1 ^ 2) * (sq₁ - sq₀) ^ 2) = 3 * c ^ 2 := by
      dsimp [c]; rw [← hsp₀2]; ring
    rw [hdec, ha2, hb2, hc2]
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  have hf_meas : AEStronglyMeasurable f_lhs ν := by
    have hm₀ := Real.continuous_sqrt.measurable.comp
      (Measure.measurable_rnDeriv ((P θ).prod (Q θ)) ν).ennreal_toReal
    have hm₁ := Real.continuous_sqrt.measurable.comp
      (Measure.measurable_rnDeriv (P₁.prod Q₁) ν).ennreal_toReal
    exact (((hm₁.sub hm₀).sub
      ((measurable_const.mul w.val.measurable).mul hm₀)).pow_const 2).aestronglyMeasurable
  have hg₁₂_int : Integrable (fun z ↦ g₁ z + g₂ z) ν := hg₁_int.add hg₂_int
  have hg_sum_int : Integrable (fun z ↦ (g₁ z + g₂ z) + g₃ z) ν := hg₁₂_int.add hg₃_int
  have hint_le : ∫ z, f_lhs z ∂ν ≤ ∫ z, ((g₁ z + g₂ z) + g₃ z) ∂ν := integral_mono_ae
      (hg_sum_int.mono' hf_meas
        (h_pt.mono fun _ hz ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le hz))
      hg_sum_int h_pt
  rw [← MeasureTheory.dqmRemainderSq_eq_integral_of_ac hPQ₀_ac hPQ₁_ac h w,
    integral_add hg₁₂_int hg₃_int, integral_add hg₁_int hg₂_int] at hint_le
  have hg₁_eq : ∫ z, g₁ z ∂ν = 3 * MeasureTheory.dqmRemainderSq (P θ) P₁ h u := by
    dsimp only [g₁, ν]
    rw [integral_const_mul, integral_prod_mul (fun x ↦ r₁ x ^ 2) (fun y ↦ (Q₁.rnDeriv μ₂ y).toReal),
      Measure.integral_toReal_rnDeriv hQ₁μ, probReal_univ, mul_one]; rfl
  have hg₂_eq : ∫ z, g₂ z ∂ν = 3 * MeasureTheory.dqmRemainderSq (Q θ) Q₁ h v := by
    dsimp only [g₂, ν]
    rw [integral_const_mul,
      integral_prod_mul (fun x ↦ ((P θ).rnDeriv μ₁ x).toReal) (fun y ↦ r₂ y ^ 2),
      Measure.integral_toReal_rnDeriv hP₀μ, probReal_univ, one_mul]; rfl
  have hg₃_eq : ∫ z, g₃ z ∂ν = (3 / 2) * h ^ 2 * ‖u‖ ^ 2 * sqHellingerDist (Q θ) Q₁ := by
    dsimp only [g₃, ν]
    have hdQ_eq : ∫ y, dQ y ∂μ₂ = 2 * sqHellingerDist (Q θ) Q₁ := by
      have hcongr : ∫ y, dQ y ∂μ₂ = ∫ y, (√(((Q θ).rnDeriv μ₂ y).toReal) -
            √((Q₁.rnDeriv μ₂ y).toReal)) ^ 2 ∂μ₂ :=
        integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [dQ]; ring)
      rw [hcongr, sqHellingerDist_def]; dsimp only [μ₂]; ring
    rw [integral_const_mul, integral_prod_mul (fun x ↦ ((P θ).rnDeriv μ₁ x).toReal * u x ^ 2) dQ,
      integral_toReal_rnDeriv_mul hP₀μ, ← Lp.integral_norm_sq_eq_norm_sq u, hdQ_eq]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  rw [hg₁_eq, hg₂_eq, hg₃_eq] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (sq_nonneg h⁻¹)
  have hcancel : h⁻¹ ^ 2 * ((3 / 2) * h ^ 2 * ‖u‖ ^ 2 * sqHellingerDist (Q θ) Q₁) =
      (3 / 2) * ‖u‖ ^ 2 * sqHellingerDist (Q θ) Q₁ := by field_simp [hh0]
  linarith

/-- Additivity of Fisher information on binary product models:
$I_{P \otimes Q}(\theta) = I_P(\theta) + I_Q(\theta)$. -/
theorem HasScoreAt.fisherInfo_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P : ℝ → Measure Ω₁} {Q : ℝ → Measure Ω₂} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} {v : Lp ℝ 2 (Q θ)} (hP : HasScoreAt P θ u) (hQ : HasScoreAt Q θ v) :
    fisherInfo (fun t ↦ (P t).prod (Q t)) θ = fisherInfo P θ + fisherInfo Q θ := by
  have hP₀ : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hQ₀ : IsProbabilityMeasure (Q θ) := hQ.isProbabilityMeasure
  let w := (hP.memLp_prod_add hQ).toLp (fun z : Ω₁ × Ω₂ ↦ u z.1 + v z.2)
  rw [(hP.prod hQ).fisherInfo_eq, hP.fisherInfo_eq, hQ.fisherInfo_eq,
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]; congr 1
  rw [← Lp.integral_norm_sq_eq_norm_sq w, ← Lp.integral_norm_sq_eq_norm_sq u,
    ← Lp.integral_norm_sq_eq_norm_sq v]
  simp only [Real.norm_eq_abs, sq_abs]
  have hw_sq : (fun z ↦ w z ^ 2) =ᵐ[(P θ).prod (Q θ)]
      fun z ↦ (u z.1 ^ 2 + 2 * (u z.1 * v z.2)) + v z.2 ^ 2 := by
    filter_upwards [MemLp.coeFn_toLp (hP.memLp_prod_add hQ)] with z hz; rw [hz]; ring
  rw [integral_congr_ae hw_sq]
  have hu2_prod : Integrable (fun z : Ω₁ × Ω₂ ↦ u z.1 ^ 2) ((P θ).prod (Q θ)) :=
    (Lp.memLp u).integrable_sq.comp_fst (Q θ)
  have huv_prod : Integrable (fun z : Ω₁ × Ω₂ ↦ 2 * (u z.1 * v z.2)) ((P θ).prod (Q θ)) :=
    (((Lp.memLp u).integrable one_le_two).mul_prod ((Lp.memLp v).integrable one_le_two)).const_mul 2
  have hv2_prod : Integrable (fun z : Ω₁ × Ω₂ ↦ v z.2 ^ 2) ((P θ).prod (Q θ)) :=
    (Lp.memLp v).integrable_sq.comp_snd (P θ)
  have hu2_uv : Integrable (fun z : Ω₁ × Ω₂ ↦ u z.1 ^ 2 + 2 * (u z.1 * v z.2))
      ((P θ).prod (Q θ)) := hu2_prod.add huv_prod
  rw [integral_add hu2_uv hv2_prod, integral_add hu2_prod huv_prod,
    integral_fun_fst (fun x ↦ u x ^ 2), integral_const_mul,
    integral_prod_mul (fun x ↦ u x) (fun y ↦ v y), integral_fun_snd (fun y ↦ v y ^ 2),
    hP.integral_eq_zero, hQ.integral_eq_zero]; simp [probReal_univ]

private lemma hasScoreAt_map_measurableEquiv {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : ℝ → Measure Ω₁} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) (e : Ω₁ ≃ᵐ Ω₂) :
    ∃ (w : Lp ℝ 2 ((P θ).map e)), HasScoreAt (fun t ↦ (P t).map e) θ w ∧
      (w : Ω₂ → ℝ) =ᵐ[(P θ).map e] (fun y ↦ u (e.symm y)) ∧ ‖w‖ = ‖u‖ := by
  have hP₀ : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hmp_symm : MeasurePreserving e.symm ((P θ).map e) (P θ) :=
    ⟨e.symm.measurable, by
      rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]⟩
  let w : Lp ℝ 2 ((P θ).map e) := Lp.compMeasurePreserving e.symm hmp_symm u
  have hw_ae : (w : Ω₂ → ℝ) =ᵐ[(P θ).map e] fun y ↦ u (e.symm y) :=
    Lp.coeFn_compMeasurePreserving u hmp_symm
  refine ⟨w, hasScoreAt_iff.mpr ⟨inferInstance, ?_, ?_⟩, hw_ae,
    Lp.norm_compMeasurePreserving u hmp_symm⟩
  · filter_upwards [hP.eventually_isProbabilityMeasure] with t ht
    have : IsProbabilityMeasure (P (θ + t)) := ht; exact inferInstance
  · refine hP.tendsto_dqmRemainderSq.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hP.eventually_isProbabilityMeasure] with t ht
    have : IsProbabilityMeasure (P (θ + t)) := ht
    let Q := P (θ + t); let μ := P θ + Q
    have hmap_add : (P θ).map e + Q.map e = μ.map e := (Measure.map_add (P θ) Q e.measurable).symm
    have hf_meas : AEStronglyMeasurable (fun y ↦ (√(((Q.map e).rnDeriv (μ.map e) y).toReal) -
          √((((P θ).map e).rnDeriv (μ.map e) y).toReal) -
            (t / 2) * w y * √((((P θ).map e).rnDeriv (μ.map e) y).toReal)) ^ 2) (μ.map e) :=
      (hmap_add ▸
        MeasureTheory.integrable_dqmIntegrand ((P θ).map e) (Q.map e) t w).aestronglyMeasurable
    congr 1
    rw [MeasureTheory.dqmRemainderSq_def, MeasureTheory.dqmRemainderSq_def]
    change (∫ x, (√((Q.rnDeriv μ x).toReal) - √(((P θ).rnDeriv μ x).toReal) -
        (t / 2) * u x * √(((P θ).rnDeriv μ x).toReal)) ^ 2 ∂μ) =
      ∫ y, (√(((Q.map e).rnDeriv ((P θ).map e + Q.map e) y).toReal) -
        √((((P θ).map e).rnDeriv ((P θ).map e + Q.map e) y).toReal) -
          (t / 2) * w y * √((((P θ).map e).rnDeriv ((P θ).map e + Q.map e) y).toReal)) ^ 2
            ∂((P θ).map e + Q.map e)
    rw [hmap_add, integral_map e.measurable.aemeasurable hf_meas]
    have hw_comp_P : (fun x ↦ w (e x)) =ᵐ[P θ] u := by
      filter_upwards [(ae_map_iff e.measurable.aemeasurable
        (measurableSet_eq_fun w.val.measurable
          (u.val.measurable.comp e.symm.measurable))).mp hw_ae] with x hx
      simpa using hx
    refine integral_congr_ae ?_
    filter_upwards [e.measurableEmbedding.rnDeriv_map (P θ) μ,
      e.measurableEmbedding.rnDeriv_map Q μ,
      Measure.ae_rnDeriv_ne_zero_imp_of_ae μ hw_comp_P] with x hPx hQx hwx
    rw [hPx, hQx]
    by_cases h0 : (P θ).rnDeriv μ x = 0
    · simp [h0]
    · rw [hwx h0]

/-- Coordinate sum $\omega \mapsto \sum_{i \in \iota} u(\omega_i)$ belongs to
$L^2(P_\theta^{\otimes \iota})$. -/
theorem HasScoreAt.memLp_pi_sum {Ω : Type*} [MeasurableSpace Ω] (ι : Type*) [Fintype ι]
    {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) :
    MemLp (fun ω : ι → Ω ↦ ∑ i : ι, u (ω i)) 2 (Measure.pi fun _ : ι ↦ P θ) := by
  classical
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  suffices ∀ s : Finset ι,
      MemLp (fun ω : ι → Ω ↦ ∑ i ∈ s, u (ω i)) 2 (Measure.pi fun _ : ι ↦ P θ) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      exact (((Lp.memLp u).comp_measurePreserving
        (measurePreserving_eval (fun _ : ι ↦ P θ) i)).add ih).ae_eq
          (ae_of_all _ fun _ ↦ by simp [Finset.sum_insert hi])

private lemma hasScoreAt_pi_equiv {Ω : Type*} [MeasurableSpace Ω] {α β : Type*}
    [Fintype α] [Fintype β] {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) (e : α ≃ β) (ih : HasScoreAt (fun t ↦ Measure.pi fun _ : α ↦ P t) θ
      ((hP.memLp_pi_sum α).toLp (fun ω ↦ ∑ i : α, u (ω i)))) :
    HasScoreAt (fun t ↦ Measure.pi fun _ : β ↦ P t) θ
      ((hP.memLp_pi_sum β).toLp (fun ω ↦ ∑ j : β, u (ω j))) ∧
      fisherInfo (fun t ↦ Measure.pi fun _ : β ↦ P t) θ =
        fisherInfo (fun t ↦ Measure.pi fun _ : α ↦ P t) θ := by
  have hP₀ : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  let em : (α → Ω) ≃ᵐ (β → Ω) := MeasurableEquiv.piCongrLeft (fun _ : β ↦ Ω) e
  obtain ⟨w, hw_score, hw_ae, hw_norm⟩ := hasScoreAt_map_measurableEquiv ih em
  have h_fam : (fun t ↦ (Measure.pi fun _ : α ↦ P t).map em) =ᶠ[𝓝 θ]
      fun t ↦ Measure.pi fun _ : β ↦ P t := by
    filter_upwards [hP.eventually_nhds_isProbabilityMeasure] with s hs
    have : IsProbabilityMeasure (P s) := hs; exact Measure.pi_map_piCongrLeft e (fun _ : β ↦ P s)
  have hθ_eq : (Measure.pi fun _ : α ↦ P θ).map em = Measure.pi fun _ : β ↦ P θ :=
    h_fam.self_of_nhds
  have hfi : fisherInfo (fun t ↦ Measure.pi fun _ : β ↦ P t) θ =
      fisherInfo (fun t ↦ Measure.pi fun _ : α ↦ P t) θ := by
    rw [← fisherInfo_congr_nhds h_fam, hw_score.fisherInfo_eq, hw_norm, ih.fisherInfo_eq]
  refine ⟨hw_score.congr_nhds h_fam ?_, hfi⟩
  have hmp : MeasurePreserving em.symm ((Measure.pi fun _ : α ↦ P θ).map em)
      (Measure.pi fun _ : α ↦ P θ) :=
    ⟨em.symm.measurable, by
      rw [Measure.map_map em.symm.measurable em.measurable, em.symm_comp_self, Measure.map_id]⟩
  let u_sum : Lp ℝ 2 (Measure.pi fun _ : α ↦ P θ) :=
    (hP.memLp_pi_sum α).toLp (fun x ↦ ∑ i : α, u (x i))
  have hpull : (fun ω : β → Ω ↦ u_sum (em.symm ω)) =ᵐ[(Measure.pi fun _ : α ↦ P θ).map em]
      fun ω : β → Ω ↦ ∑ j : β, u (ω j) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp
      (MemLp.coeFn_toLp (hP.memLp_pi_sum α))] with ω hω
    change u_sum (em.symm ω) = ∑ i : α, u (em.symm ω i) at hω
    have hsymm_i : ∀ i : α, em.symm ω i = ω (e i) := fun _ ↦ rfl
    rw [hω, Finset.sum_congr rfl fun i _ ↦ congrArg u (hsymm_i i)]
    exact e.sum_comp fun j ↦ u (ω j)
  have hrhs : (fun ω : β → Ω ↦ ∑ j : β, u (ω j)) =ᵐ[(Measure.pi fun _ : α ↦ P θ).map em]
      (hP.memLp_pi_sum β).toLp (fun ω ↦ ∑ j : β, u (ω j)) := by
    rw [hθ_eq]; exact (MemLp.coeFn_toLp (hP.memLp_pi_sum β)).symm
  exact hw_ae.trans (hpull.trans hrhs)

private lemma hasScoreAt_pi_option {Ω : Type*} [MeasurableSpace Ω] {α : Type*} [Fintype α]
    {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u)
    (ih : HasScoreAt (fun t ↦ Measure.pi fun _ : α ↦ P t) θ
      ((hP.memLp_pi_sum α).toLp (fun ω ↦ ∑ i : α, u (ω i)))) :
    HasScoreAt (fun t ↦ Measure.pi fun _ : Option α ↦ P t) θ
      ((hP.memLp_pi_sum (Option α)).toLp (fun ω ↦ ∑ i : Option α, u (ω i))) ∧
      fisherInfo (fun t ↦ Measure.pi fun _ : Option α ↦ P t) θ =
        fisherInfo (fun t ↦ Measure.pi fun _ : α ↦ P t) θ + fisherInfo P θ := by
  have hP₀ : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  let em : ((α → Ω) × Ω) ≃ᵐ (Option α → Ω) :=
    (MeasurableEquiv.piOptionEquivProd (fun _ : Option α ↦ Ω)).symm
  obtain ⟨w, hw_score, hw_ae, hw_norm⟩ := hasScoreAt_map_measurableEquiv (ih.prod hP) em
  have h_fam : (fun t ↦ ((Measure.pi fun _ : α ↦ P t).prod (P t)).map em) =ᶠ[𝓝 θ]
      fun t ↦ Measure.pi fun _ : Option α ↦ P t := by
    filter_upwards [hP.eventually_nhds_isProbabilityMeasure] with s hs
    have : IsProbabilityMeasure (P s) := hs
    exact Measure.pi_map_piOptionEquivProd (fun _ : Option α ↦ P s)
  have hθ_eq : ((Measure.pi fun _ : α ↦ P θ).prod (P θ)).map em =
      Measure.pi fun _ : Option α ↦ P θ := h_fam.self_of_nhds
  have hfi : fisherInfo (fun t ↦ Measure.pi fun _ : Option α ↦ P t) θ =
      fisherInfo (fun t ↦ Measure.pi fun _ : α ↦ P t) θ + fisherInfo P θ := by
    rw [← fisherInfo_congr_nhds h_fam, hw_score.fisherInfo_eq, hw_norm,
      ← (ih.prod hP).fisherInfo_eq, ih.fisherInfo_prod hP]
  refine ⟨hw_score.congr_nhds h_fam ?_, hfi⟩
  have hmp : MeasurePreserving em.symm (((Measure.pi fun _ : α ↦ P θ).prod (P θ)).map em)
      ((Measure.pi fun _ : α ↦ P θ).prod (P θ)) :=
    ⟨em.symm.measurable, by
      rw [Measure.map_map em.symm.measurable em.measurable, em.symm_comp_self, Measure.map_id]⟩
  let u_sum : Lp ℝ 2 (Measure.pi fun _ : α ↦ P θ) :=
    (hP.memLp_pi_sum α).toLp (fun x ↦ ∑ i : α, u (x i))
  let u_prod : Lp ℝ 2 ((Measure.pi fun _ : α ↦ P θ).prod (P θ)) :=
    (ih.memLp_prod_add hP).toLp (fun z : (α → Ω) × Ω ↦ u_sum z.1 + u z.2)
  have hprod_ae : (u_prod : (α → Ω) × Ω → ℝ) =ᵐ[(Measure.pi fun _ : α ↦ P θ).prod (P θ)]
        fun z : (α → Ω) × Ω ↦ (∑ i : α, u (z.1 i)) + u z.2 := by
    filter_upwards [MemLp.coeFn_toLp (ih.memLp_prod_add hP),
      measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp
        (MemLp.coeFn_toLp (hP.memLp_pi_sum α))] with z hz₁ hz₂
    rw [hz₁]; exact congrArg (· + u z.2) hz₂
  have hpull : (fun ω : Option α → Ω ↦ u_prod (em.symm ω)) =ᵐ[
      ((Measure.pi fun _ : α ↦ P θ).prod (P θ)).map em]
      fun ω : Option α → Ω ↦ ∑ i : Option α, u (ω i) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hprod_ae] with ω hω
    change u_prod (em.symm ω) = (∑ i : α, u ((em.symm ω).1 i)) + u (em.symm ω).2 at hω
    rw [hω]
    have h1 : ∀ i : α, (em.symm ω).1 i = ω (some i) := fun _ ↦ rfl
    have h2 : (em.symm ω).2 = ω none := rfl
    rw [Finset.sum_congr rfl fun i _ ↦ congrArg u (h1 i), h2, Fintype.sum_option, add_comm]
  have hrhs : (fun ω : Option α → Ω ↦ ∑ i : Option α, u (ω i)) =ᵐ[
      ((Measure.pi fun _ : α ↦ P θ).prod (P θ)).map em]
      (hP.memLp_pi_sum (Option α)).toLp (fun ω ↦ ∑ i : Option α, u (ω i)) := by
    rw [hθ_eq]; exact (MemLp.coeFn_toLp (hP.memLp_pi_sum (Option α))).symm
  exact hw_ae.trans (hpull.trans hrhs)

private lemma hasScoreAt_and_fisherInfo_pi_fin {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) : ∀ n : ℕ,
      HasScoreAt (fun t ↦ Measure.pi fun _ : Fin n ↦ P t) θ
        ((hP.memLp_pi_sum (Fin n)).toLp (fun ω ↦ ∑ i : Fin n, u (ω i))) ∧
      fisherInfo (fun t ↦ Measure.pi fun _ : Fin n ↦ P t) θ = (n : ℝ≥0∞) * fisherInfo P θ
  | 0 => by
      have hP₀ : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
      have h_fam : (fun _ : ℝ ↦ Measure.dirac (Fin.elim0 : Fin 0 → Ω)) =ᶠ[𝓝 θ]
          fun t ↦ Measure.pi fun _ : Fin 0 ↦ P t :=
        Eventually.of_forall fun t ↦ (Measure.pi_of_empty (fun _ : Fin 0 ↦ P t) Fin.elim0).symm
      have hrhs : (0 : (Fin 0 → Ω) → ℝ) =ᵐ[Measure.dirac (Fin.elim0 : Fin 0 → Ω)]
          (hP.memLp_pi_sum (Fin 0)).toLp (fun ω ↦ ∑ i : Fin 0, u (ω i)) := by
        have hθ_eq : Measure.dirac (Fin.elim0 : Fin 0 → Ω) = Measure.pi fun _ : Fin 0 ↦ P θ :=
          h_fam.self_of_nhds
        rw [hθ_eq]
        filter_upwards [MemLp.coeFn_toLp (hP.memLp_pi_sum (Fin 0))] with ω hω
        rw [hω]; simp
      refine ⟨(HasScoreAt.const (Measure.dirac (Fin.elim0 : Fin 0 → Ω)) θ).congr_nhds h_fam
        ((Lp.coeFn_zero ℝ 2 _).trans hrhs), ?_⟩
      rw [← fisherInfo_congr_nhds h_fam, fisherInfo_const, Nat.cast_zero, zero_mul]
  | n + 1 => by
      obtain ⟨ih_score, ih_fi⟩ := hasScoreAt_and_fisherInfo_pi_fin hP n
      obtain ⟨hopt_score, hopt_fi⟩ := hasScoreAt_pi_option hP ih_score
      obtain ⟨hfin_score, hfin_fi⟩ := hasScoreAt_pi_equiv hP (finSuccEquiv n).symm hopt_score
      refine ⟨hfin_score, ?_⟩
      rw [hfin_fi, hopt_fi, ih_fi, Nat.cast_add, Nat.cast_one, add_one_mul]

/-- Tensorization of parametric scores on finite homogeneous product models
$t \mapsto P_t^{\otimes \iota}$. -/
theorem HasScoreAt.pi {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) :
    HasScoreAt (fun t ↦ Measure.pi fun _ : ι ↦ P t) θ
      ((hP.memLp_pi_sum ι).toLp (fun ω ↦ ∑ i : ι, u (ω i))) := by
  have ⟨hfin_score, _⟩ := hasScoreAt_and_fisherInfo_pi_fin hP (Fintype.card ι)
  exact (hasScoreAt_pi_equiv hP (Fintype.equivFin ι).symm hfin_score).1

/-- Fisher information of a finite homogeneous product model:
$I_{P^{\otimes \iota}}(\theta) = |\iota|\,I_P(\theta)$. -/
theorem HasScoreAt.fisherInfo_pi {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) :
    fisherInfo (fun t ↦ Measure.pi fun _ : ι ↦ P t) θ =
      (Fintype.card ι : ℝ≥0∞) * fisherInfo P θ := by
  have ⟨hfin_score, hfin_fi⟩ := hasScoreAt_and_fisherInfo_pi_fin hP (Fintype.card ι)
  rw [(hasScoreAt_pi_equiv hP (Fintype.equivFin ι).symm hfin_score).2, hfin_fi]

end ProductAndPiTensorization

section BernoulliAndWitnesses

/-- The Bernoulli measure $\theta \delta_{\mathrm{true}} + (1 - \theta) \delta_{\mathrm{false}}$ on
`Bool` with parameter $\theta \in \mathbb{R}$ (extended via `ENNReal.ofReal`). -/
noncomputable def bernoulliParamMeasure (θ : ℝ) : Measure Bool :=
  ENNReal.ofReal θ • Measure.dirac true + ENNReal.ofReal (1 - θ) • Measure.dirac false

/-- Definitional unfolding of `bernoulliParamMeasure`. -/
lemma bernoulliParamMeasure_def (θ : ℝ) : bernoulliParamMeasure θ =
      ENNReal.ofReal θ • Measure.dirac true + ENNReal.ofReal (1 - θ) • Measure.dirac false := by
  rfl

/-- Mass of `{true}` under `bernoulliParamMeasure θ`. -/
@[simp, grind =] theorem bernoulliParamMeasure_singleton_true (θ : ℝ) :
    bernoulliParamMeasure θ {true} = ENNReal.ofReal θ := by simp [bernoulliParamMeasure_def]

/-- Mass of `{false}` under `bernoulliParamMeasure θ`. -/
@[simp, grind =] theorem bernoulliParamMeasure_singleton_false (θ : ℝ) :
    bernoulliParamMeasure θ {false} = ENNReal.ofReal (1 - θ) := by
  simp [bernoulliParamMeasure_def]

/-- Total mass of `bernoulliParamMeasure θ` on `Bool`. -/
theorem bernoulliParamMeasure_univ (θ : ℝ) :
    bernoulliParamMeasure θ Set.univ = ENNReal.ofReal θ + ENNReal.ofReal (1 - θ) := by
  simp [bernoulliParamMeasure_def]

/-- For every $\theta \in \mathbb{R}$, `bernoulliParamMeasure θ` is a finite measure on `Bool`. -/
instance instIsFiniteMeasureBernoulliParamMeasure (θ : ℝ) :
    IsFiniteMeasure (bernoulliParamMeasure θ) :=
  ⟨by rw [bernoulliParamMeasure_univ]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩

/-- For $\theta \in [0, 1]$, `bernoulliParamMeasure θ` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_bernoulliParamMeasure {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (bernoulliParamMeasure θ) :=
  ⟨by rw [bernoulliParamMeasure_univ, ← ENNReal.ofReal_add hθ.1 (sub_nonneg.mpr hθ.2),
        add_sub_cancel, ENNReal.ofReal_one]⟩

/-- Pointwise Bernoulli score function on `Bool`. -/
noncomputable def bernoulliScoreFun (θ : ℝ) (b : Bool) : ℝ := if b then θ⁻¹ else -(1 - θ)⁻¹

/-- Definitional unfolding of `bernoulliScoreFun`. -/
lemma bernoulliScoreFun_def (θ : ℝ) (b : Bool) :
    bernoulliScoreFun θ b = if b then θ⁻¹ else -(1 - θ)⁻¹ := by rfl

/-- Evaluation of `bernoulliScoreFun θ` at `true`. -/
@[simp, grind =]
theorem bernoulliScoreFun_true (θ : ℝ) : bernoulliScoreFun θ true = θ⁻¹ := by rfl

/-- Evaluation of `bernoulliScoreFun θ` at `false`. -/
@[simp, grind =] theorem bernoulliScoreFun_false (θ : ℝ) :
    bernoulliScoreFun θ false = -(1 - θ)⁻¹ := by rfl

/-- The $L^2$ Bernoulli score element on `Bool` associated to `bernoulliScoreFun θ`. -/
noncomputable def bernoulliScore (θ : ℝ) : Lp ℝ 2 (bernoulliParamMeasure θ) :=
  (MemLp.of_discrete (f := bernoulliScoreFun θ)).toLp (bernoulliScoreFun θ)

/-- Definitional unfolding of `bernoulliScore`. -/
lemma bernoulliScore_def (θ : ℝ) : bernoulliScore θ =
      (MemLp.of_discrete (f := bernoulliScoreFun θ)).toLp (bernoulliScoreFun θ) := by rfl

/-- `bernoulliScore θ` agrees almost everywhere with `bernoulliScoreFun θ`. -/
theorem coeFn_bernoulliScore (θ : ℝ) :
    (bernoulliScore θ : Bool → ℝ) =ᵐ[bernoulliParamMeasure θ] bernoulliScoreFun θ :=
  MemLp.coeFn_toLp _

private lemma ac_count (μ : Measure Bool) : μ ≪ Measure.count :=
  Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by rw [Measure.count_eq_zero_iff.mp hs]; simp

private lemma rnDeriv_count (μ : Measure Bool) (b : Bool) : μ.rnDeriv Measure.count b = μ {b} := by
  rw [Measure.rnDeriv_eq_measure_singleton_div (by simp) (by simp),
    Measure.count_singleton, div_one]

private lemma bernoulliScore_apply_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (b : Bool) :
    bernoulliScore θ b = bernoulliScoreFun θ b := by
  by_contra hne
  have hle : bernoulliParamMeasure θ {b} ≤ 0 :=
    ae_iff.mp (coeFn_bernoulliScore θ) ▸ measure_mono (Set.singleton_subset_iff.mpr hne)
  cases b with
  | true =>
      exact (ENNReal.ofReal_pos.mpr hθ.1).not_ge (bernoulliParamMeasure_singleton_true θ ▸ hle)
  | false =>
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hθ.2)).not_ge
        (bernoulliParamMeasure_singleton_false θ ▸ hle)

/-- For $\theta \in (0, 1)$, `bernoulliParamMeasure` admits parametric score `bernoulliScore θ` at
$\theta$. -/
theorem hasScoreAt_bernoulliParamMeasure {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    HasScoreAt bernoulliParamMeasure θ (bernoulliScore θ) := by
  have hP₀ : IsProbabilityMeasure (bernoulliParamMeasure θ) :=
    isProbabilityMeasure_bernoulliParamMeasure ⟨hθ.1.le, hθ.2.le⟩
  have h_mem_nhds : ∀ᶠ h in 𝓝 (0 : ℝ), θ + h ∈ Set.Ioo 0 1 := by
    have hshift : Tendsto (fun h : ℝ ↦ θ + h) (𝓝 0) (𝓝 θ) := by
      simpa only [add_zero] using (by fun_prop : Continuous fun h : ℝ ↦ θ + h).tendsto 0
    exact hshift.eventually (isOpen_Ioo.mem_nhds hθ)
  refine hasScoreAt_iff.mpr ⟨hP₀, h_mem_nhds.mono fun _ hh ↦
    isProbabilityMeasure_bernoulliParamMeasure ⟨hh.1.le, hh.2.le⟩, ?_⟩
  have h1_deriv : Tendsto (fun h : ℝ ↦ (h⁻¹ * (√(θ + h) - √θ) - 1 / (2 * √θ)) ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have hsl : Tendsto (fun h : ℝ ↦ h⁻¹ * (√(θ + h) - √θ)) (𝓝[≠] 0) (𝓝 (1 / (2 * √θ))) := by
      simpa only [smul_eq_mul] using (Real.hasDerivAt_sqrt hθ.1.ne').tendsto_slope_zero
    simpa only [sub_self, zero_pow two_ne_zero] using
      (hsl.sub (tendsto_const_nhds (x := 1 / (2 * √θ)))).pow 2
  have h2_deriv : Tendsto (fun h : ℝ ↦ (h⁻¹ * (√(1 - (θ + h)) - √(1 - θ)) + 1 / (2 * √(1 - θ))) ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    have hd : HasDerivAt (fun t : ℝ ↦ √(1 - t)) (-(1 / (2 * √(1 - θ)))) θ := by
      have hc : HasDerivAt (fun t : ℝ ↦ √(1 - t)) ((0 - 1) / (2 * √(1 - θ))) θ :=
        ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)).sqrt (sub_pos.mpr hθ.2).ne'
      convert hc using 1; ring
    have hsl : Tendsto (fun h : ℝ ↦ h⁻¹ * (√(1 - (θ + h)) - √(1 - θ)))
        (𝓝[≠] 0) (𝓝 (-(1 / (2 * √(1 - θ))))) := by
      simpa only [smul_eq_mul] using hd.tendsto_slope_zero
    have hsum := hsl.add (tendsto_const_nhds (x := 1 / (2 * √(1 - θ))))
    rw [neg_add_cancel] at hsum
    simpa only [zero_pow two_ne_zero] using hsum.pow 2
  have hsum_lim : Tendsto (fun h : ℝ ↦ (h⁻¹ * (√(θ + h) - √θ) - 1 / (2 * √θ)) ^ 2 +
      (h⁻¹ * (√(1 - (θ + h)) - √(1 - θ)) + 1 / (2 * √(1 - θ))) ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [add_zero] using h1_deriv.add h2_deriv
  refine hsum_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds h_mem_nhds, self_mem_nhdsWithin] with h hh hh_ne
  have hh0 : h ≠ 0 := hh_ne
  rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac (ac_count _) (ac_count _) h _,
    integral_count, Fintype.sum_bool]
  simp only [rnDeriv_count, bernoulliParamMeasure_singleton_true,
    bernoulliParamMeasure_singleton_false, ENNReal.toReal_ofReal hθ.1.le,
    ENNReal.toReal_ofReal (sub_pos.mpr hθ.2).le, ENNReal.toReal_ofReal hh.1.le,
    ENNReal.toReal_ofReal (sub_pos.mpr hh.2).le, bernoulliScore_apply_of_mem_Ioo hθ,
    bernoulliScoreFun_true, bernoulliScoreFun_false]
  have hsq1 : √θ ≠ 0 := (Real.sqrt_pos.mpr hθ.1).ne'
  have hsq2 : √(1 - θ) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hθ.2)).ne'
  rw [congrArg Inv.inv (Real.sq_sqrt hθ.1.le).symm,
    congrArg Inv.inv (Real.sq_sqrt (sub_pos.mpr hθ.2).le).symm]
  field_simp [hh0, hsq1, hsq2]; ring

/-- Fisher information of the Bernoulli family on $(0, 1)$:
$I_B(\theta) = \frac{1}{\theta(1 - \theta)}$. -/
theorem fisherInfo_bernoulliParamMeasure {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    fisherInfo bernoulliParamMeasure θ = ENNReal.ofReal (1 / (θ * (1 - θ))) := by
  have h1m : 0 < 1 - θ := sub_pos.mpr hθ.2
  rw [(hasScoreAt_bernoulliParamMeasure hθ).fisherInfo_eq]; congr 1
  rw [← Lp.integral_norm_sq_eq_norm_sq (bernoulliScore θ),
    integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul, Measure.real,
    bernoulliParamMeasure_singleton_true, bernoulliParamMeasure_singleton_false,
    ENNReal.toReal_ofReal hθ.1.le, ENNReal.toReal_ofReal h1m.le,
    bernoulliScore_apply_of_mem_Ioo hθ, bernoulliScoreFun_true, bernoulliScoreFun_false]
  have hθ0 : θ ≠ 0 := hθ.1.ne'; have h1m0 : 1 - θ ≠ 0 := h1m.ne'
  field_simp [hθ0, h1m0]; ring

/-- Sharpness of `sqHellingerDist_le_one` on `Bool`: orthogonal point masses have distance $1$. -/
theorem sqHellingerDist_dirac_true_false :
    sqHellingerDist (Measure.dirac true) (Measure.dirac false) = 1 := by
  rw [sqHellingerDist_eq_integral_of_ac (ac_count _) (ac_count _),
    integral_count, Fintype.sum_bool]
  simp only [rnDeriv_count]
  norm_num [Measure.dirac_apply]

/-- `[Nontrivial]` witness on `Bool` with strictly positive finite Fisher information. -/
theorem exists_pos_lt_top_fisherInfo_bool : ∃ (P : ℝ → Measure Bool) (θ : ℝ),
      IsProbabilityMeasure (P θ) ∧ 0 < fisherInfo P θ ∧ fisherInfo P θ < ∞ := by
  refine ⟨bernoulliParamMeasure, 1 / 2,
    isProbabilityMeasure_bernoulliParamMeasure ⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;>
    rw [fisherInfo_bernoulliParamMeasure ⟨by norm_num, by norm_num⟩]
  · exact ENNReal.ofReal_pos.mpr (by norm_num)
  · exact ENNReal.ofReal_lt_top

/-- `[Nontrivial]` witness on `Bool` of a probability-measure family with zero Fisher
information. -/
theorem exists_eq_zero_fisherInfo_bool : ∃ (P : ℝ → Measure Bool) (θ : ℝ),
      (∀ t, IsProbabilityMeasure (P t)) ∧ fisherInfo P θ = 0 := by
  have hprob : IsProbabilityMeasure (bernoulliParamMeasure (1 / 2)) :=
    isProbabilityMeasure_bernoulliParamMeasure ⟨by norm_num, by norm_num⟩
  exact ⟨fun _ ↦ bernoulliParamMeasure (1 / 2), 0, fun _ ↦ hprob, fisherInfo_const _ 0⟩

/-- `[Nontrivial]` witness on `Bool` of a family of probability measures with infinite Fisher
information. -/
theorem exists_isProbabilityMeasure_fisherInfo_eq_top_bool : ∃ (P : ℝ → Measure Bool) (θ : ℝ),
      (∀ t, IsProbabilityMeasure (P t)) ∧ IsProbabilityMeasure (P θ) ∧ fisherInfo P θ = ∞ := by
  let P : ℝ → Measure Bool := fun t ↦ if t = 0 then Measure.dirac true else Measure.dirac false
  have hprob : ∀ t : ℝ, IsProbabilityMeasure (P t) := fun t ↦ by
    dsimp [P]; split_ifs <;> infer_instance
  refine ⟨P, 0, hprob, hprob 0, fisherInfo_eq_top_iff.mpr fun ⟨_, hu⟩ ↦ ?_⟩
  have hlim1 : Tendsto (fun h : ℝ ↦ sqHellingerDist (P 0) (P (0 + h))) (𝓝[≠] 0) (𝓝 1) :=
    (tendsto_const_nhds (x := (1 : ℝ))).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : h ≠ 0 := hh; simp [P, hh0, sqHellingerDist_dirac_true_false]
  have h01 : (0 : ℝ) = 1 :=
    tendsto_nhds_unique (hu.tendsto_sqHellingerDist.mono_left nhdsWithin_le_nhds) hlim1
  norm_num at h01

/-- Positive `[Nontrivial]` witness on `Bool` for `HasScoreAt` with a nonzero score. -/
theorem exists_nontrivial_hasScoreAt_bool : ∃ (P : ℝ → Measure Bool) (θ : ℝ) (u : Lp ℝ 2 (P θ)),
      u ≠ 0 ∧ HasScoreAt P θ u := by
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨bernoulliParamMeasure, 1 / 2, bernoulliScore (1 / 2), fun hzero ↦ ?_,
    hasScoreAt_bernoulliParamMeasure hmem⟩
  have hfi := fisherInfo_bernoulliParamMeasure hmem
  rw [(hzero ▸ hasScoreAt_bernoulliParamMeasure hmem :
    HasScoreAt bernoulliParamMeasure (1 / 2) 0).fisherInfo_eq] at hfi
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    ENNReal.ofReal_zero] at hfi
  exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / ((1 / 2) * (1 - 1 / 2)))).ne hfi

/-- Negative `[Nontrivial]` witness on `Bool`: a family of probability measures admitting no
parametric score at $\theta$. -/
theorem exists_isProbabilityMeasure_not_hasScoreAt_bool : ∃ (P : ℝ → Measure Bool) (θ : ℝ),
      (∀ t, IsProbabilityMeasure (P t)) ∧ ¬ ∃ u : Lp ℝ 2 (P θ), HasScoreAt P θ u := by
  obtain ⟨P, θ, hprob, -, htop⟩ := exists_isProbabilityMeasure_fisherInfo_eq_top_bool
  exact ⟨P, θ, hprob, fisherInfo_eq_top_iff.mp htop⟩

end BernoulliAndWitnesses

end InformationTheory
