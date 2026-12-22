module

public import PaperLib.Statistics.Survival.KaplanMeier.StuteBounds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Stute's Finite-Sample Kaplan–Meier Bias Bounds, RMST Corollaries, and Sharpness

Finite-sample bias inequalities for Kaplan–Meier Stieltjes integrals
(`stute_kaplanMeier_bias_bounds` and `stute_kaplanMeier_le_bias_bounds`, Stute 1994
Corollary 1.1), finite-sample bias bounds for the Kaplan–Meier restricted mean survival time
(`kaplanMeierRmst_bias_bounds`, `kaplanMeierRmst_le_bias_bounds`, and their `[0, ∞)`-supported
variants), unit-sample sharpness (`stute_kaplanMeier_bias_eq_of_card_one`), unbiasedness without
censoring (`stute_kaplanMeier_unbiased_of_cdf_eq_zero`,
`kaplanMeierRmst_unbiased_of_cdf_eq_zero`), strict negative bias witness
(`exists_strict_negative_kaplanMeier_bias`), and a dependent-censoring positive-bias
counterexample (`exists_pos_kaplanMeier_bias_of_dependent`), all under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.measure_singleton_eq_zero_or_of_continuous_cdf_map_min`: continuity of the
  observed-minimum CDF `cdf μZ` implies `μX` and `μY` share no common atoms.
- `ProbabilityTheory.stute_kaplanMeier_bias_bounds`,
  `ProbabilityTheory.stute_kaplanMeier_le_bias_bounds`: Stute (1994) Corollary 1.1 finite-sample
  nonpositive bias and exponential lower bound for Kaplan–Meier Stieltjes integrals under strict
  and weak event indicators.
- `ProbabilityTheory.kaplanMeierRmst_bias_bounds`,
  `ProbabilityTheory.kaplanMeierRmst_le_bias_bounds`,
  `ProbabilityTheory.kaplanMeierRmst_bias_bounds_of_measure_Iio_eq_zero`,
  `ProbabilityTheory.kaplanMeierRmst_le_bias_bounds_of_measure_Iio_eq_zero`: finite-sample bias
  bounds for `kaplanMeierRmst`.
- `ProbabilityTheory.stute_kaplanMeier_bias_eq_of_card_one`,
  `ProbabilityTheory.stute_kaplanMeier_unbiased_of_cdf_eq_zero`,
  `ProbabilityTheory.kaplanMeierRmst_unbiased_of_cdf_eq_zero`,
  `ProbabilityTheory.exists_strict_negative_kaplanMeier_bias`,
  `ProbabilityTheory.exists_pos_kaplanMeier_bias_of_dependent`: exact unit-sample lower bound,
  zero-censoring unbiasedness, strict negative bias witness, and positive-bias
  dependent-censoring counterexample.

## References

* Taiki Miyagawa, Akinori F. Ebihara, *Accurate Evaluation of Quickest Changepoint Detectors via
  Non-parametric Survival Analysis*, arXiv:2605.18798 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Stute (1994) Corollary 1.1: Expectation identity and bias bounds -/

section BiasBounds

private lemma isProbabilityMeasure_map_min (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] :
    IsProbabilityMeasure ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_fst.min measurable_snd).aemeasurable).mpr
    inferInstance

private lemma measurable_cdf' (μ : Measure ℝ) : Measurable (fun x : ℝ ↦ (cdf μ x : ℝ)) :=
  (monotone_cdf μ).measurable

/-- Continuity of the observed-minimum CDF `cdf ((μX.prod μY).map min)` automatically implies
that `μX` and `μY` share no common atoms (`μX {x} = 0 ∨ μY {x} = 0` for all `x`). -/
theorem measure_singleton_eq_zero_or_of_continuous_cdf_map_min (μX μY : Measure ℝ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2))) :
    ∀ x, μX {x} = 0 ∨ μY {x} = 0 := by
  intro x
  let μZ := (μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2
  have hmin : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
  have _ : IsProbabilityMeasure μZ := isProbabilityMeasure_map_min μX μY
  have hZ_x : μZ {x} = 0 := (Measure.continuousAt_cdf_iff μZ x).mp hZ.continuousAt
  have hsub : ({x} : Set ℝ) ×ˢ ({x} : Set ℝ) ⊆ (fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' {x} := by
    intro p ⟨h1, h2⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2 ⊢
    rw [h1, h2, min_self]
  have hzero : (μX.prod μY) (({x} : Set ℝ) ×ˢ ({x} : Set ℝ)) = 0 :=
    le_antisymm ((measure_mono hsub).trans_eq (by
      rw [← Measure.map_apply hmin (measurableSet_singleton x)]
      exact hZ_x)) bot_le
  rw [Measure.prod_prod] at hzero
  exact mul_eq_zero.mp hzero

private lemma stute_kaplanMeier_expectation_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] {X Y : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hX : ∀ i, HasLaw (X i) μX P) (hY : ∀ i, HasLaw (Y i) μY P) (hXY : ∀ i, X i ⟂ᵢ[P] Y i)
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    (δFn : ℝ → ℝ → Bool) (hδm : Measurable (Function.uncurry δFn))
    (hδ_ae : ∀ᵐ p ∂(μX.prod μY), δFn p.1 p.2 = decide (p.1 < p.2))
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ_int : Integrable φ μX) :
    (∫ ω, (∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ δFn (X i ω) (Y i ω))).measure) ∂P) =
      ∫ x, φ x * (1 - cdf μY x) *
        (∫ q : Fin (Fintype.card ι - 1) → ℝ × ℝ,
          kaplanMeierPrefixWeightFull (Fintype.card ι - 1) x q δFn
            ∂(Measure.pi fun _ ↦ μX.prod μY)) ∂μX := by
  let m := Fintype.card ι - 1
  have hNm : Fintype.card ι = m + 1 := (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm
  let eFin : Fin (m + 1) ≃ ι := (Fintype.equivFinOfCardEq hNm).symm
  let ν := μX.prod μY
  have hpair_law : ∀ i, HasLaw (fun ω ↦ (X i ω, Y i ω)) ν P :=
    fun i ↦ (hXY i).hasLaw_prod (hX i) (hY i)
  have hjoint_law : HasLaw (fun ω (k : Fin (m + 1)) ↦ (X (eFin k) ω, Y (eFin k) ω))
      (Measure.pi fun _ : Fin (m + 1) ↦ ν) P :=
    (hindep.precomp eFin.injective).hasLaw_pi fun k ↦ hpair_law (eFin k)
  let G : (Fin (m + 1) → ℝ × ℝ) → ℝ := fun z ↦
    ∫ u, φ u ∂(kaplanMeierCdf (fun k ↦ min (z k).1 (z k).2)
      (fun k ↦ δFn (z k).1 (z k).2)).measure
  have hGm : Measurable G := measurable_integral_kaplanMeierCdf
    (fun k ↦ ((measurable_fst.comp (measurable_pi_apply k)).min
      (measurable_snd.comp (measurable_pi_apply k))))
    (fun k ↦ hδm.comp (measurable_pi_apply k)) hφm
  have hreidx : (fun ω ↦ ∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
      (fun i ↦ δFn (X i ω) (Y i ω))).measure) =
      G ∘ fun ω (k : Fin (m + 1)) ↦ (X (eFin k) ω, Y (eFin k) ω) := by
    ext ω; dsimp only [G, Function.comp_apply]
    exact congrArg (fun S : StieltjesFunction ℝ ↦ ∫ u, φ u ∂S.measure)
      (kaplanMeierCdf_comp_equiv eFin _ _).symm
  rw [hreidx, hjoint_law.integral_comp hGm.aestronglyMeasurable]
  have hG_eq : G =ᵐ[Measure.pi fun _ ↦ ν] fun z ↦ ∑ k : Fin (m + 1),
      (if (z k).1 < (z k).2 then
        ((m + 1 : ℝ)⁻¹) *
          kaplanMeierPrefixWeightFull m (z k).1 (fun j ↦ z (k.succAbove j)) δFn * φ (z k).1
       else 0) := by
    filter_upwards [ae_injective_pi_min hZ (m + 1), ae_forall_delta_eq δFn hδ_ae (m + 1)]
      with z hz_inj hz_δ
    dsimp only [G]
    rw [integral_kaplanMeierCdf, eventTimeFinset_def]
    let Z : Fin (m + 1) → ℝ := fun k ↦ min (z k).1 (z k).2
    let δ : Fin (m + 1) → Bool := fun k ↦ δFn (z k).1 (z k).2
    have hsum_img := Finset.sum_image (f := fun u ↦ kaplanMeierJump Z δ u * φ u)
      (g := Z) (s := Finset.univ.filter (fun k : Fin (m + 1) ↦ δ k = true))
      fun k₁ _ k₂ _ heq ↦ hz_inj heq
    rw [hsum_img, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hδk_iff : δ k = true ↔ (z k).1 < (z k).2 := by
      dsimp only [δ]; rw [hz_δ k, decide_eq_true_eq]
    by_cases hlt : (z k).1 < (z k).2
    · have hδk : δ k = true := hδk_iff.mpr hlt
      rw [ite_eq_left hδk, ite_eq_left hlt]
      let x₀ := z k
      let x' : Fin m → ℝ × ℝ := fun j ↦ z (k.succAbove j)
      let e_cons : Fin (m + 1) ≃ Fin (m + 1) := (finSuccEquiv m).trans (finSuccEquiv' k).symm
      have hcons : Fin.cons x₀ x' = z ∘ e_cons := by
        funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      have hjump_eq : kaplanMeierJump Z δ (Z k) =
          kaplanMeierJump (fun i ↦ min ((Fin.cons x₀ x' : Fin (m + 1) → ℝ × ℝ) i).1
            ((Fin.cons x₀ x' : Fin (m + 1) → ℝ × ℝ) i).2)
            (fun i ↦ δFn ((Fin.cons x₀ x' : Fin (m + 1) → ℝ × ℝ) i).1
              ((Fin.cons x₀ x' : Fin (m + 1) → ℝ × ℝ) i).2) (min x₀.1 x₀.2) := by
        rw [hcons]; exact (kaplanMeierJump_comp_equiv e_cons Z δ (Z k)).symm
      have hinj_cons : Function.Injective (fun i : Fin (m + 1) ↦
          min ((Fin.cons x₀ x' : Fin (m + 1) → ℝ × ℝ) i).1
              ((Fin.cons x₀ x' : Fin (m + 1) → ℝ × ℝ) i).2) := by
        rw [hcons]; exact hz_inj.comp e_cons.injective
      rw [hjump_eq, kaplanMeierJump_finCons_of_injective m x₀ x' δFn hδk hinj_cons]
      simp only [Z, x₀, min_eq_left hlt.le, x']
    · rw [ite_eq_right fun hc ↦ hlt (hδk_iff.mp hc), ite_eq_right hlt]
  let w : ℝ → ℝ := fun x ↦
    ∫ q : Fin m → ℝ × ℝ, kaplanMeierPrefixWeightFull m x q δFn ∂(Measure.pi fun _ : Fin m ↦ ν)
  have hwm : Measurable w :=
    (measurable_kaplanMeierPrefixWeightFull_uncurry m δFn
      hδm).stronglyMeasurable.integral_prod_right'.measurable
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦
    integral_nonneg fun q ↦ kaplanMeierPrefixWeightFull_nonneg m x q δFn
  have hw_le : ∀ x, w x ≤ (m + 1 : ℝ) := fun x ↦ by
    calc w x ≤ ∫ _ : Fin m → ℝ × ℝ, (m + 1 : ℝ) ∂(Measure.pi fun _ : Fin m ↦ ν) :=
          integral_mono (Integrable.of_bound
            (measurable_kaplanMeierPrefixWeightFull m x δFn hδm).aestronglyMeasurable (m + 1 : ℝ)
            (Filter.Eventually.of_forall fun q ↦ by
              rw [Real.norm_of_nonneg (kaplanMeierPrefixWeightFull_nonneg _ _ _ _)]
              exact kaplanMeierPrefixWeightFull_le_succ _ _ _ _))
            (integrable_const _) fun q ↦ kaplanMeierPrefixWeightFull_le_succ _ _ _ _
      _ = (m + 1 : ℝ) := by simp
  have h_term_int : ∀ k : Fin (m + 1), Integrable (fun z : Fin (m + 1) → ℝ × ℝ ↦
      if (z k).1 < (z k).2 then
        ((m + 1 : ℝ)⁻¹) *
          kaplanMeierPrefixWeightFull m (z k).1 (fun j ↦ z (k.succAbove j)) δFn * φ (z k).1
      else 0) (Measure.pi fun _ ↦ ν) := fun k ↦ by
    have hgm : Measurable (fun z : Fin (m + 1) → ℝ × ℝ ↦
        if (z k).1 < (z k).2 then
          ((m + 1 : ℝ)⁻¹) *
            kaplanMeierPrefixWeightFull m (z k).1 (fun j ↦ z (k.succAbove j)) δFn * φ (z k).1
        else 0) := Measurable.ite
      (measurableSet_lt (measurable_fst.comp (measurable_pi_apply k))
        (measurable_snd.comp (measurable_pi_apply k)))
      ((measurable_const.mul ((measurable_kaplanMeierPrefixWeightFull_uncurry m δFn hδm).comp
        ((measurable_fst.comp (measurable_pi_apply k)).prodMk
          (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (k.succAbove j))))).mul
        (hφm.comp (measurable_fst.comp (measurable_pi_apply k))))
      measurable_const
    have hdom : Integrable (fun z : Fin (m + 1) → ℝ × ℝ ↦ |φ (z k).1|) (Measure.pi fun _ ↦ ν) :=
      ((measurePreserving_fst (μ := μX) (ν := μY)).comp
        (measurePreserving_eval (fun _ : Fin (m + 1) ↦ ν) k)).integrable_comp_of_integrable
        hφ_int.abs
    refine hdom.mono hgm.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    split_ifs
    · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (kaplanMeierPrefixWeightFull_nonneg _ _ _ _)]
      calc ((m + 1 : ℝ)⁻¹ *
              kaplanMeierPrefixWeightFull m (z k).1 (fun j ↦ z (k.succAbove j)) δFn) *
            |φ (z k).1|
          ≤ ((m + 1 : ℝ)⁻¹ * (m + 1 : ℝ)) * |φ (z k).1| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (kaplanMeierPrefixWeightFull_le_succ _ _ _ _)
                (by positivity))
              (abs_nonneg _)
        _ = |φ (z k).1| := by rw [inv_mul_cancel₀ (by positivity : (m + 1 : ℝ) ≠ 0), one_mul]
    · rw [abs_zero]; exact abs_nonneg _
  have h_term_eq : ∀ k : Fin (m + 1),
      (∫ z : Fin (m + 1) → ℝ × ℝ,
        (if (z k).1 < (z k).2 then
          ((m + 1 : ℝ)⁻¹) *
            kaplanMeierPrefixWeightFull m (z k).1 (fun j ↦ z (k.succAbove j)) δFn * φ (z k).1
         else 0) ∂(Measure.pi fun _ ↦ ν)) =
      ((m + 1 : ℝ)⁻¹) * ∫ x, φ x * (1 - cdf μY x) * w x ∂μX := fun k ↦ by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ × ℝ) k
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) k
    let F : (ℝ × ℝ) × (Fin m → ℝ × ℝ) → ℝ := fun q ↦
      if q.1.1 < q.1.2 then
        ((m + 1 : ℝ)⁻¹) * kaplanMeierPrefixWeightFull m q.1.1 q.2 δFn * φ q.1.1
      else 0
    have hFm : Measurable F := Measurable.ite
      (measurableSet_lt (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst))
      ((measurable_const.mul ((measurable_kaplanMeierPrefixWeightFull_uncurry m δFn hδm).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
        (hφm.comp (measurable_fst.comp measurable_fst)))
      measurable_const
    have hF_int : Integrable F (ν.prod (Measure.pi fun _ : Fin m ↦ ν)) := by
      have hdom : Integrable (fun q : (ℝ × ℝ) × (Fin m → ℝ × ℝ) ↦ |φ q.1.1|)
          (ν.prod (Measure.pi fun _ : Fin m ↦ ν)) :=
        ((measurePreserving_fst (μ := μX) (ν := μY)).comp
          measurePreserving_fst).integrable_comp_of_integrable hφ_int.abs
      refine hdom.mono hFm.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp only [F]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
      split_ifs
      · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (kaplanMeierPrefixWeightFull_nonneg _ _ _ _)]
        calc ((m + 1 : ℝ)⁻¹ * kaplanMeierPrefixWeightFull m q.1.1 q.2 δFn) * |φ q.1.1|
            ≤ ((m + 1 : ℝ)⁻¹ * (m + 1 : ℝ)) * |φ q.1.1| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (kaplanMeierPrefixWeightFull_le_succ _ _ _ _)
                  (by positivity))
                (abs_nonneg _)
          _ = |φ q.1.1| := by rw [inv_mul_cancel₀ (by positivity : (m + 1 : ℝ) ≠ 0), one_mul]
      · rw [abs_zero]; exact abs_nonneg _
    rw [show (fun z : Fin (m + 1) → ℝ × ℝ ↦
        if (z k).1 < (z k).2 then
          ((m + 1 : ℝ)⁻¹) *
            kaplanMeierPrefixWeightFull m (z k).1 (fun j ↦ z (k.succAbove j)) δFn * φ (z k).1
        else 0) = fun z ↦ F (e z) from rfl, hmp.integral_comp' F, integral_prod F hF_int]
    have h_inner : (fun p : ℝ × ℝ ↦ ∫ q : Fin m → ℝ × ℝ, F (p, q) ∂(Measure.pi fun _ ↦ ν)) =
        fun p : ℝ × ℝ ↦ if p.1 < p.2 then ((m + 1 : ℝ)⁻¹) * (φ p.1 * w p.1) else 0 := by
      ext p; by_cases hp : p.1 < p.2
      · have hsec : (fun q ↦ F (p, q)) =
            fun q ↦ (((m + 1 : ℝ)⁻¹ * φ p.1) * kaplanMeierPrefixWeightFull m p.1 q δFn) := by
          ext q; dsimp only [F]; rw [ite_eq_left hp]; ring
        rw [hsec, integral_const_mul, ite_eq_left hp]; dsimp only [w]; ring
      · have hsec : (fun q ↦ F (p, q)) = fun _ ↦ 0 := by
          ext q; dsimp only [F]; exact ite_eq_right hp
        rw [hsec, integral_zero, ite_eq_right hp]
    rw [h_inner]
    have hp_int : Integrable (fun p : ℝ × ℝ ↦
        if p.1 < p.2 then ((m + 1 : ℝ)⁻¹) * (φ p.1 * w p.1) else 0) (μX.prod μY) := by
      have hm_p : Measurable (fun p : ℝ × ℝ ↦
          if p.1 < p.2 then ((m + 1 : ℝ)⁻¹) * (φ p.1 * w p.1) else 0) :=
        Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
          (measurable_const.mul ((hφm.comp measurable_fst).mul (hwm.comp measurable_fst)))
          measurable_const
      refine (measurePreserving_fst.integrable_comp_of_integrable hφ_int.abs).mono
        hm_p.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.comp_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
      split_ifs
      · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hw_nonneg _)]
        calc (m + 1 : ℝ)⁻¹ * (|φ p.1| * w p.1)
            ≤ (m + 1 : ℝ)⁻¹ * (|φ p.1| * (m + 1 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hw_le _) (abs_nonneg _)) (by positivity)
          _ = |φ p.1| := by field_simp [(by positivity : (m + 1 : ℝ) ≠ 0)]
      · rw [abs_zero]; exact abs_nonneg _
    rw [integral_prod _ hp_int]
    have hsec_x : ∀ x : ℝ, ∫ y : ℝ,
        (if x < y then ((m + 1 : ℝ)⁻¹) * (φ x * w x) else 0) ∂μY =
        ((m + 1 : ℝ)⁻¹) * (φ x * (1 - cdf μY x) * w x) := fun x ↦ by
      rw [show (fun y : ℝ ↦ if x < y then ((m + 1 : ℝ)⁻¹) * (φ x * w x) else 0) =
          (Set.Ioi x).indicator (fun _ ↦ ((m + 1 : ℝ)⁻¹) * (φ x * w x)) by
          ext y; simp [Set.indicator_apply],
        integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
        Measure.measureReal_Ioi_eq_one_sub_cdf]
      ring
    simp_rw [hsec_x, integral_const_mul]
  rw [integral_congr_ae hG_eq, integral_finsetSum Finset.univ fun k _ ↦ h_term_int k]
  simp_rw [h_term_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0), one_mul]

private lemma stute_kaplanMeier_bias_bounds_gen {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] {X Y : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hX : ∀ i, HasLaw (X i) μX P) (hY : ∀ i, HasLaw (Y i) μY P) (hXY : ∀ i, X i ⟂ᵢ[P] Y i)
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    (δFn : ℝ → ℝ → Bool) (hδm : Measurable (Function.uncurry δFn))
    (hδ_ae : ∀ᵐ p ∂(μX.prod μY), δFn p.1 p.2 = decide (p.1 < p.2))
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ_int : Integrable φ μX) :
    -∫ x, φ x * cdf μY x *
        cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) x ^ (Fintype.card ι - 1) ∂μX ≤
      (∫ ω, (∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ δFn (X i ω) (Y i ω))).measure) ∂P) - ∫ x, φ x ∂μX ∧
    (∫ ω, (∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ δFn (X i ω) (Y i ω))).measure) ∂P) - ∫ x, φ x ∂μX ≤ 0 := by
  let m := Fintype.card ι - 1
  let ν := μX.prod μY
  let μZ := ν.map fun p : ℝ × ℝ ↦ min p.1 p.2
  have hmin : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
  have _ : IsProbabilityMeasure μZ := isProbabilityMeasure_map_min μX μY
  let w : ℝ → ℝ := fun x ↦
    ∫ q : Fin m → ℝ × ℝ, kaplanMeierPrefixWeightFull m x q δFn ∂(Measure.pi fun _ : Fin m ↦ ν)
  have hwm : Measurable w :=
    (measurable_kaplanMeierPrefixWeightFull_uncurry m δFn
      hδm).stronglyMeasurable.integral_prod_right'.measurable
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦
    integral_nonneg fun q ↦ kaplanMeierPrefixWeightFull_nonneg m x q δFn
  rw [stute_kaplanMeier_expectation_eq hindep hX hY hXY hZ δFn hδm hδ_ae hφm hφ_int]
  have h_env := fun x ↦ stuteEnvelopeU_tendsto_bounds hZ δFn hδm hδ_ae m x
  have h_int_w : Integrable (fun x ↦ φ x * (1 - cdf μY x) * w x) μX := by
    refine hφ_int.mono
      ((hφm.mul (measurable_const.sub (measurable_cdf' μY))).mul hwm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hw_x_nn : 0 ≤ (1 - cdf μY x) * w x :=
      mul_nonneg (sub_nonneg.mpr (cdf_le_one _ _)) (hw_nonneg x)
    rw [Real.norm_of_nonneg (by rw [mul_assoc]; exact mul_nonneg (hφ0 x) hw_x_nn),
      Real.norm_of_nonneg (hφ0 x), mul_assoc]
    exact mul_le_of_le_one_right (hφ0 x) (h_env x).2
  have h_int_low : Integrable (fun x ↦ φ x * cdf μY x * cdf μZ x ^ m) μX := by
    refine hφ_int.mono
      ((hφm.mul (measurable_cdf' μY)).mul ((measurable_cdf' μZ).pow_const m)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have h_mul_le : cdf μY x * cdf μZ x ^ m ≤ 1 :=
      Bound.mul_le_one (cdf_le_one _ _) (pow_le_one₀ (cdf_nonneg _ _) (cdf_le_one _ _))
        (Or.inr (pow_nonneg (cdf_nonneg _ _) _))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hφ0 x) (cdf_nonneg _ _))
        (pow_nonneg (cdf_nonneg _ _) _)),
      Real.norm_of_nonneg (hφ0 x), mul_assoc]
    exact mul_le_of_le_one_right (hφ0 x) h_mul_le
  have h_upper : ∫ x, φ x * (1 - cdf μY x) * w x ∂μX ≤ ∫ x, φ x ∂μX := by
    refine integral_mono h_int_w hφ_int fun x ↦ ?_
    rw [mul_assoc]; exact mul_le_of_le_one_right (hφ0 x) (h_env x).2
  have h_lower : (∫ x, φ x ∂μX) - ∫ x, φ x * cdf μY x * cdf μZ x ^ m ∂μX ≤
      ∫ x, φ x * (1 - cdf μY x) * w x ∂μX := by
    rw [← integral_sub hφ_int h_int_low]
    refine integral_mono (hφ_int.sub h_int_low) h_int_w fun x ↦ ?_
    have h_mul := mul_le_mul_of_nonneg_left (h_env x).1 (hφ0 x)
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma measurable_decide_lt :
    Measurable (Function.uncurry fun x y : ℝ ↦ decide (x < y)) := by
  rw [show (Function.uncurry fun x y : ℝ ↦ decide (x < y)) =
      fun p : ℝ × ℝ ↦ if p.1 < p.2 then true else false by
    ext p; dsimp [Function.uncurry]; by_cases h : p.1 < p.2 <;> simp [h]]
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
    measurable_const measurable_const

private lemma measurable_decide_le :
    Measurable (Function.uncurry fun x y : ℝ ↦ decide (x ≤ y)) := by
  rw [show (Function.uncurry fun x y : ℝ ↦ decide (x ≤ y)) =
      fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then true else false by
    ext p; dsimp [Function.uncurry]; by_cases h : p.1 ≤ p.2 <;> simp [h]]
  exact Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    measurable_const measurable_const

private lemma ae_decide_le_eq_decide_lt {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY]
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2))) :
    ∀ᵐ p : ℝ × ℝ ∂(μX.prod μY), decide (p.1 ≤ p.2) = decide (p.1 < p.2) := by
  have hae_ne : ∀ᵐ p : ℝ × ℝ ∂(μX.prod μY), p.1 ≠ p.2 := by
    have h0 :=
      prod_measure_diag_eq_zero (measure_singleton_eq_zero_or_of_continuous_cdf_map_min μX μY hZ)
    rw [ae_iff]; simpa using h0
  exact hae_ne.mono fun p hp ↦ by
    by_cases hlt : p.1 < p.2
    · simp [hlt, hlt.le]
    · have hgt : p.2 < p.1 := lt_of_le_of_ne (not_lt.mp hlt) hp.symm
      simp [hlt, hgt.not_ge]

/-- **Stute (1994) Corollary 1.1 (strict indicator)**: finite-sample Kaplan–Meier bias bounds for
any nonnegative Borel function `φ` with `Integrable φ μX` under independent censoring and
continuous observed-minimum CDF `cdf μZ`. -/
theorem stute_kaplanMeier_bias_bounds {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] {X Y : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hX : ∀ i, HasLaw (X i) μX P) (hY : ∀ i, HasLaw (Y i) μY P) (hXY : ∀ i, X i ⟂ᵢ[P] Y i)
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ_int : Integrable φ μX) :
    -∫ x, φ x * cdf μY x *
        cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) x ^ (Fintype.card ι - 1) ∂μX ≤
      (∫ ω, (∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ decide (X i ω < Y i ω))).measure) ∂P) - ∫ x, φ x ∂μX ∧
    (∫ ω, (∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ decide (X i ω < Y i ω))).measure) ∂P) - ∫ x, φ x ∂μX ≤ 0 :=
  stute_kaplanMeier_bias_bounds_gen hindep hX hY hXY hZ
    (fun x y ↦ decide (x < y)) measurable_decide_lt (Filter.Eventually.of_forall fun _ ↦ rfl)
    hφm hφ0 hφ_int

/-- **Stute (1994) Corollary 1.1 (weak indicator `X i ω ≤ Y i ω`)**: finite-sample Kaplan–Meier
bias bounds when censoring ties are treated as uncensored events (`decide (X i ω ≤ Y i ω)`). -/
theorem stute_kaplanMeier_le_bias_bounds {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] {X Y : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hX : ∀ i, HasLaw (X i) μX P) (hY : ∀ i, HasLaw (Y i) μY P) (hXY : ∀ i, X i ⟂ᵢ[P] Y i)
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ_int : Integrable φ μX) :
    -∫ x, φ x * cdf μY x *
        cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) x ^ (Fintype.card ι - 1) ∂μX ≤
      (∫ ω, (∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ decide (X i ω ≤ Y i ω))).measure) ∂P) - ∫ x, φ x ∂μX ∧
    (∫ ω, (∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ decide (X i ω ≤ Y i ω))).measure) ∂P) - ∫ x, φ x ∂μX ≤ 0 :=
  stute_kaplanMeier_bias_bounds_gen hindep hX hY hXY hZ
    (fun x y ↦ decide (x ≤ y)) measurable_decide_le (ae_decide_le_eq_decide_lt hZ)
    hφm hφ0 hφ_int

end BiasBounds

/-! ### Finite-sample bias bounds for Kaplan–Meier restricted mean survival time -/

section RmstBounds

private lemma kaplanMeierRmst_bias_bounds_gen {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] {X Y : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hX : ∀ i, HasLaw (X i) μX P) (hY : ∀ i, HasLaw (Y i) μY P) (hXY : ∀ i, X i ⟂ᵢ[P] Y i)
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    (δFn : ℝ → ℝ → Bool) (hδm : Measurable (Function.uncurry δFn))
    (hδ_ae : ∀ᵐ p ∂(μX.prod μY), δFn p.1 p.2 = decide (p.1 < p.2))
    (hδ_le : ∀ x y, δFn x y = true → x ≤ y) {a : ℝ} (ha : 0 ≤ a) :
    -∫ x in Set.Icc 0 a, x * cdf μY x *
        cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) x ^ (Fintype.card ι - 1) ∂μX ≤
      (∫ ω, kaplanMeierRmst (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ δFn (X i ω) (Y i ω)) a ∂P) - rmst μX a ∧
    (∫ ω, kaplanMeierRmst (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ δFn (X i ω) (Y i ω)) a ∂P) - rmst μX a ≤
      ∫ x in Set.Iic a, a * cdf μY x *
        cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) x ^ (Fintype.card ι - 1) ∂μX := by
  let μZ := (μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2
  let φ₁ : ℝ → ℝ := (Set.Iic a).indicator (fun _ ↦ (1 : ℝ))
  let φ₂ : ℝ → ℝ := (Set.Icc 0 a).indicator id
  have hφ₁_m : Measurable φ₁ := measurable_const.indicator measurableSet_Iic
  have hφ₂_m : Measurable φ₂ := measurable_id.indicator measurableSet_Icc
  have hφ₁_0 : ∀ x, 0 ≤ φ₁ x := fun x ↦ by
    dsimp only [φ₁]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  have hφ₂_0 : ∀ x, 0 ≤ φ₂ x := fun x ↦ by
    dsimp only [φ₂]; rw [Set.indicator_apply]; split_ifs with hx
    · exact hx.1
    · exact le_rfl
  have hφ₁_int : Integrable φ₁ μX := by
    refine Integrable.of_bound hφ₁_m.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hφ₁_0 x)]; dsimp only [φ₁]; rw [Set.indicator_apply]
    split_ifs <;> norm_num
  have hφ₂_int : Integrable φ₂ μX := by
    refine Integrable.of_bound hφ₂_m.aestronglyMeasurable a (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hφ₂_0 x)]; dsimp only [φ₂]; rw [Set.indicator_apply]
    split_ifs with hx
    · exact hx.2
    · exact ha
  have hYa : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hY i).aemeasurable
  have hint₁ : Integrable (fun ω ↦ ∫ u, φ₁ u ∂(kaplanMeierCdf
      (fun i ↦ min (X i ω) (Y i ω)) (fun i ↦ δFn (X i ω) (Y i ω))).measure) P :=
    integrable_integral_kaplanMeierCdf hX hYa hφ₁_m hφ₁_int δFn hδm hδ_le
  have hint₂ : Integrable (fun ω ↦ ∫ u, φ₂ u ∂(kaplanMeierCdf
      (fun i ↦ min (X i ω) (Y i ω)) (fun i ↦ δFn (X i ω) (Y i ω))).measure) P :=
    integrable_integral_kaplanMeierCdf hX hYa hφ₂_m hφ₂_int δFn hδm hδ_le
  have hrmst_eq : ∀ ω, kaplanMeierRmst (fun i ↦ min (X i ω) (Y i ω))
      (fun i ↦ δFn (X i ω) (Y i ω)) a =
      (∫ u, φ₂ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ δFn (X i ω) (Y i ω))).measure) + a -
      a * (∫ u, φ₁ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ δFn (X i ω) (Y i ω))).measure) := fun ω ↦ by
    have hkm : kaplanMeier (fun i ↦ min (X i ω) (Y i ω)) (fun i ↦ δFn (X i ω) (Y i ω)) a =
        1 - (kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
          (fun i ↦ δFn (X i ω) (Y i ω))) a := by
      rw [kaplanMeierCdf_apply]; ring
    rw [kaplanMeierRmst_eq_setIntegral_id_Icc_add _ _ ha,
      ← integral_indicator measurableSet_Icc, hkm, ← setIntegral_one_Iic_kaplanMeierCdf _ _ a,
      ← integral_indicator measurableSet_Iic]
    change (∫ u, φ₂ u ∂(kaplanMeierCdf _ _).measure) + a * (1 - ∫ u, φ₁ u ∂_) = _
    ring
  have hpop_eq : rmst μX a =
      (∫ x, φ₂ x ∂μX) + a - a * (∫ x, φ₁ x ∂μX) := by
    have h1 := setIntegral_id_Icc_eq_add_rmst (μ := μX) ha
    have h2 : ∫ x, φ₁ x ∂μX = cdf μX a := by
      rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
        ← cdf_eq_real]
    rw [← integral_indicator measurableSet_Icc] at h1
    change ∫ x, φ₂ x ∂μX = a * cdf μX a - a + rmst μX a at h1
    rw [← h2] at h1
    linarith
  have hE_eq : (∫ ω, kaplanMeierRmst (fun i ↦ min (X i ω) (Y i ω))
      (fun i ↦ δFn (X i ω) (Y i ω)) a ∂P) =
      (∫ ω, ∫ u, φ₂ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ δFn (X i ω) (Y i ω))).measure ∂P) + a -
      a * (∫ ω, ∫ u, φ₁ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ δFn (X i ω) (Y i ω))).measure ∂P) := by
    simp_rw [hrmst_eq]
    have hadd : Integrable (fun ω ↦ (∫ u, φ₂ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ δFn (X i ω) (Y i ω))).measure) + a) P := hint₂.add (integrable_const a)
    have hmul : Integrable (fun ω ↦ a * ∫ u, φ₁ u ∂(kaplanMeierCdf
        (fun i ↦ min (X i ω) (Y i ω)) (fun i ↦ δFn (X i ω) (Y i ω))).measure) P :=
      hint₁.const_mul a
    rw [integral_sub hadd hmul, integral_add hint₂ (integrable_const a), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hb₁ := stute_kaplanMeier_bias_bounds_gen hindep hX hY hXY hZ δFn hδm hδ_ae
    hφ₁_m hφ₁_0 hφ₁_int
  have hb₂ := stute_kaplanMeier_bias_bounds_gen hindep hX hY hXY hZ δFn hδm hδ_ae
    hφ₂_m hφ₂_0 hφ₂_int
  have hrew₁ : (∫ x, φ₁ x * cdf μY x * cdf μZ x ^ (Fintype.card ι - 1) ∂μX) =
      ∫ x in Set.Iic a, cdf μY x * cdf μZ x ^ (Fintype.card ι - 1) ∂μX := by
    rw [← integral_indicator measurableSet_Iic]
    congr 1; ext x; dsimp only [φ₁]; rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> ring
  have hrew₁' : a * (∫ x in Set.Iic a, cdf μY x * cdf μZ x ^ (Fintype.card ι - 1) ∂μX) =
      ∫ x in Set.Iic a, a * cdf μY x * cdf μZ x ^ (Fintype.card ι - 1) ∂μX := by
    rw [← integral_const_mul]
    congr 1; ext x; ring
  have hrew₂ : (∫ x, φ₂ x * cdf μY x * cdf μZ x ^ (Fintype.card ι - 1) ∂μX) =
      ∫ x in Set.Icc 0 a, x * cdf μY x * cdf μZ x ^ (Fintype.card ι - 1) ∂μX := by
    rw [← integral_indicator measurableSet_Icc]
    congr 1; ext x; dsimp only [φ₂]; rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs <;> simp [id_eq]
  rw [hrew₁] at hb₁
  rw [hrew₂] at hb₂
  rw [hE_eq, hpop_eq]
  have hdiff : (∫ ω, ∫ u, φ₂ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ δFn (X i ω) (Y i ω))).measure ∂P) + a -
      a * (∫ ω, ∫ u, φ₁ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ δFn (X i ω) (Y i ω))).measure ∂P) -
      ((∫ x, φ₂ x ∂μX) + a - a * ∫ x, φ₁ x ∂μX) =
      ((∫ ω, ∫ u, φ₂ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
          (fun i ↦ δFn (X i ω) (Y i ω))).measure ∂P) - ∫ x, φ₂ x ∂μX) -
      a * ((∫ ω, ∫ u, φ₁ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
          (fun i ↦ δFn (X i ω) (Y i ω))).measure ∂P) - ∫ x, φ₁ x ∂μX) := by ring
  rw [hdiff, ← hrew₁']
  exact ⟨by nlinarith [hb₁.2, hb₂.1], by nlinarith [hb₁.1, hb₂.2]⟩

/-- Finite-sample bias bounds for `kaplanMeierRmst` under the strict event indicator
`decide (X i ω < Y i ω)` and horizon `0 ≤ a`. -/
theorem kaplanMeierRmst_bias_bounds {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] {X Y : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hX : ∀ i, HasLaw (X i) μX P) (hY : ∀ i, HasLaw (Y i) μY P) (hXY : ∀ i, X i ⟂ᵢ[P] Y i)
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {a : ℝ} (ha : 0 ≤ a) :
    -∫ x in Set.Icc 0 a, x * cdf μY x *
        cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) x ^ (Fintype.card ι - 1) ∂μX ≤
      (∫ ω, kaplanMeierRmst (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ decide (X i ω < Y i ω)) a ∂P) - rmst μX a ∧
    (∫ ω, kaplanMeierRmst (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ decide (X i ω < Y i ω)) a ∂P) - rmst μX a ≤
      ∫ x in Set.Iic a, a * cdf μY x *
        cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) x ^ (Fintype.card ι - 1) ∂μX :=
  kaplanMeierRmst_bias_bounds_gen hindep hX hY hXY hZ (fun x y ↦ decide (x < y))
    measurable_decide_lt (Filter.Eventually.of_forall fun _ ↦ rfl)
    (fun _ _ h ↦ (decide_eq_true_eq.mp h).le) ha

/-- Finite-sample bias bounds for `kaplanMeierRmst` under the weak event indicator
`decide (X i ω ≤ Y i ω)` and horizon `0 ≤ a`. -/
theorem kaplanMeierRmst_le_bias_bounds {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] {X Y : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hX : ∀ i, HasLaw (X i) μX P) (hY : ∀ i, HasLaw (Y i) μY P) (hXY : ∀ i, X i ⟂ᵢ[P] Y i)
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {a : ℝ} (ha : 0 ≤ a) :
    -∫ x in Set.Icc 0 a, x * cdf μY x *
        cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) x ^ (Fintype.card ι - 1) ∂μX ≤
      (∫ ω, kaplanMeierRmst (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ decide (X i ω ≤ Y i ω)) a ∂P) - rmst μX a ∧
    (∫ ω, kaplanMeierRmst (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ decide (X i ω ≤ Y i ω)) a ∂P) - rmst μX a ≤
      ∫ x in Set.Iic a, a * cdf μY x *
        cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) x ^ (Fintype.card ι - 1) ∂μX :=
  kaplanMeierRmst_bias_bounds_gen hindep hX hY hXY hZ (fun x y ↦ decide (x ≤ y))
    measurable_decide_le (ae_decide_le_eq_decide_lt hZ)
    (fun _ _ h ↦ decide_eq_true_eq.mp h) ha

private lemma setIntegral_Iic_eq_Icc_of_measure_Iio_eq_zero {μ : Measure ℝ}
    (h0 : μ (Set.Iio 0) = 0) {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ) :
    ∫ x in Set.Iic a, f x ∂μ = ∫ x in Set.Icc 0 a, f x ∂μ := by
  have hcov : Set.Iic a = Set.Iio 0 ∪ Set.Icc 0 a := by
    ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_Icc]
    exact ⟨fun hx ↦ (lt_or_ge x 0).imp id fun h0x ↦ ⟨h0x, hx⟩,
      fun h ↦ h.elim (fun hx ↦ hx.le.trans ha) And.right⟩
  have hdisj : Disjoint (Set.Iio 0) (Set.Icc 0 a) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1 h2.1
  have hrestrict : μ.restrict (Set.Iio 0) = 0 := Measure.restrict_eq_zero.mpr h0
  rw [hcov, ← integral_indicator (measurableSet_Iio.union measurableSet_Icc),
    Set.indicator_union_of_disjoint hdisj]
  have hzero : ∫ x in Set.Iio 0, f x ∂μ = 0 := by simp [hrestrict]
  rw [← integral_indicator measurableSet_Iio] at hzero
  rw [← integral_indicator measurableSet_Icc]
  have hi1 : Integrable (fun x ↦ (Set.Iio 0).indicator f x) μ := by
    rw [integrable_indicator_iff measurableSet_Iio, IntegrableOn, hrestrict]
    exact integrable_zero_measure
  by_cases hi2 : Integrable (fun x ↦ (Set.Icc 0 a).indicator f x) μ
  · rw [integral_add hi1 hi2, hzero, zero_add]
  · have hsum_not : ¬ Integrable (fun x ↦ (Set.Iio 0).indicator f x +
        (Set.Icc 0 a).indicator f x) μ := by
      intro hsum
      exact hi2 ((hsum.sub hi1).congr (Filter.Eventually.of_forall fun _ ↦ by simp))
    rw [integral_undef hsum_not, integral_undef hi2]

/-- Finite-sample bias bounds for `kaplanMeierRmst` (strict indicator) when `μX` is supported on
`[0, ∞)` (`μX (Set.Iio 0) = 0`), collapsing the upper-bound domain `(-∞, a]` to `[0, a]`. -/
theorem kaplanMeierRmst_bias_bounds_of_measure_Iio_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] (h0 : μX (Set.Iio 0) = 0)
    {X Y : ι → Ω → ℝ} (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hX : ∀ i, HasLaw (X i) μX P) (hY : ∀ i, HasLaw (Y i) μY P) (hXY : ∀ i, X i ⟂ᵢ[P] Y i)
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {a : ℝ} (ha : 0 ≤ a) :
    -∫ x in Set.Icc 0 a, x * cdf μY x *
        cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) x ^ (Fintype.card ι - 1) ∂μX ≤
      (∫ ω, kaplanMeierRmst (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ decide (X i ω < Y i ω)) a ∂P) - rmst μX a ∧
    (∫ ω, kaplanMeierRmst (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ decide (X i ω < Y i ω)) a ∂P) - rmst μX a ≤
      ∫ x in Set.Icc 0 a, a * cdf μY x *
        cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) x ^ (Fintype.card ι - 1) ∂μX := by
  have hb := kaplanMeierRmst_bias_bounds hindep hX hY hXY hZ ha
  rw [setIntegral_Iic_eq_Icc_of_measure_Iio_eq_zero h0 ha] at hb
  exact hb

/-- Finite-sample bias bounds for `kaplanMeierRmst` (weak indicator `X i ω ≤ Y i ω`) when `μX`
is supported on `[0, ∞)` (`μX (Set.Iio 0) = 0`). -/
theorem kaplanMeierRmst_le_bias_bounds_of_measure_Iio_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] (h0 : μX (Set.Iio 0) = 0)
    {X Y : ι → Ω → ℝ} (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hX : ∀ i, HasLaw (X i) μX P) (hY : ∀ i, HasLaw (Y i) μY P) (hXY : ∀ i, X i ⟂ᵢ[P] Y i)
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {a : ℝ} (ha : 0 ≤ a) :
    -∫ x in Set.Icc 0 a, x * cdf μY x *
        cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) x ^ (Fintype.card ι - 1) ∂μX ≤
      (∫ ω, kaplanMeierRmst (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ decide (X i ω ≤ Y i ω)) a ∂P) - rmst μX a ∧
    (∫ ω, kaplanMeierRmst (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ decide (X i ω ≤ Y i ω)) a ∂P) - rmst μX a ≤
      ∫ x in Set.Icc 0 a, a * cdf μY x *
        cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) x ^ (Fintype.card ι - 1) ∂μX := by
  have hb := kaplanMeierRmst_le_bias_bounds hindep hX hY hXY hZ ha
  rw [setIntegral_Iic_eq_Icc_of_measure_Iio_eq_zero h0 ha] at hb
  exact hb

end RmstBounds

/-! ### Unit-sample sharpness, zero-censoring unbiasedness, and counterexamples -/

section SharpnessAndWitnesses

/-- **Exact unit-sample bias (`|ι| = 1`)**: when the sample size is `1`, the lower bound of Stute
(1994) Corollary 1.1 holds with exact equality `-∫ x, φ x * cdf μY x ∂μX` under the strict event
indicator, even without assuming continuity of the minimum CDF. -/
theorem stute_kaplanMeier_bias_eq_of_card_one {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (hcard : Fintype.card ι = 1) {P : Measure Ω} [IsProbabilityMeasure P] {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] {X Y : ι → Ω → ℝ}
    (hX : ∀ i, HasLaw (X i) μX P) (hY : ∀ i, HasLaw (Y i) μY P) (hXY : ∀ i, X i ⟂ᵢ[P] Y i)
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ_int : Integrable φ μX) :
    (∫ ω, (∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ decide (X i ω < Y i ω))).measure) ∂P) - ∫ x, φ x ∂μX =
      -∫ x, φ x * cdf μY x ∂μX := by
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have hsingle : ∀ (Z : ι → ℝ) (δ : ι → Bool),
      ∫ u, φ u ∂(kaplanMeierCdf Z δ).measure = if δ i₀ then φ (Z i₀) else 0 := fun Z δ ↦ by
    rw [integral_kaplanMeierCdf]
    by_cases hδ : δ i₀ = true
    · have hfin : eventTimeFinset Z δ = {Z i₀} := by
        ext u; rw [mem_eventTimeFinset_iff, Finset.mem_singleton]
        exact ⟨fun ⟨i, _, hi⟩ ↦ hi₀ i ▸ hi.symm, fun hu ↦ ⟨i₀, hδ, hu.symm⟩⟩
      have hev : eventCountAt Z δ (Z i₀) = 1 := by
        rw [eventCountAt_def, show Finset.univ.filter (fun i ↦ Z i = Z i₀ ∧ δ i = true) = {i₀} by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun _ ↦ hi₀ i, fun hi ↦ by subst hi; exact ⟨rfl, hδ⟩⟩, Finset.card_singleton]
      have har : atRiskCount Z (Z i₀) = 1 := by
        rw [atRiskCount_def, show Finset.univ.filter (fun i ↦ Z i₀ ≤ Z i) = {i₀} by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun _ ↦ hi₀ i, fun hi ↦ hi ▸ le_rfl⟩, Finset.card_singleton]
      have hleft : leftLim (kaplanMeier Z δ) (Z i₀) = 1 := by
        rw [leftLim_kaplanMeier]
        refine Finset.prod_eq_one fun u hu ↦ absurd (Finset.mem_filter.mp hu).2 ?_
        have hu' : u ∈ eventTimeFinset Z δ := (Finset.mem_filter.mp hu).1
        rw [hfin, Finset.mem_singleton] at hu'
        rw [hu']
        exact lt_irrefl _
      rw [hfin, Finset.sum_singleton, kaplanMeierJump_eq_mul_div, hleft, hev, har]
      simp [hδ]
    · have hfin : eventTimeFinset Z δ = ∅ := Finset.eq_empty_of_forall_notMem fun u hu ↦ by
        obtain ⟨i, hδi, _⟩ := mem_eventTimeFinset_iff.mp hu
        rw [hi₀ i] at hδi; exact hδ hδi
      rw [hfin, Finset.sum_empty, ite_eq_right hδ]
  have h_eq : (fun ω ↦ ∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
      (fun i ↦ decide (X i ω < Y i ω))).measure) =
      fun ω ↦ if X i₀ ω < Y i₀ ω then φ (X i₀ ω) else 0 := by
    ext ω; rw [hsingle]
    by_cases hlt : X i₀ ω < Y i₀ ω
    · simp [hlt, min_eq_left hlt.le]
    · simp [hlt]
  have hpair : HasLaw (fun ω ↦ (X i₀ ω, Y i₀ ω)) (μX.prod μY) P :=
    (hXY i₀).hasLaw_prod (hX i₀) (hY i₀)
  have hm_f : Measurable (fun p : ℝ × ℝ ↦ if p.1 < p.2 then φ p.1 else 0) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (hφm.comp measurable_fst) measurable_const
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ if p.1 < p.2 then φ p.1 else 0) (μX.prod μY) :=
    (measurePreserving_fst (μ := μX) (ν := μY)).integrable_comp_of_integrable hφ_int.abs |>.mono
      hm_f.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [Function.comp_apply]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
        split_ifs <;> simp [abs_nonneg])
  rw [h_eq, show (fun ω ↦ if X i₀ ω < Y i₀ ω then φ (X i₀ ω) else 0) =
      (fun p : ℝ × ℝ ↦ if p.1 < p.2 then φ p.1 else 0) ∘ (fun ω ↦ (X i₀ ω, Y i₀ ω)) from rfl,
    hpair.integral_comp hm_f.aestronglyMeasurable, integral_prod _ hint_prod]
  have hinner : ∀ x : ℝ, ∫ y : ℝ, (if x < y then φ x else 0) ∂μY = φ x * (1 - cdf μY x) :=
    fun x ↦ by
      rw [show (fun y : ℝ ↦ if x < y then φ x else 0) = (Set.Ioi x).indicator (fun _ ↦ φ x) by
          ext y; simp [Set.indicator_apply],
        integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
        Measure.measureReal_Ioi_eq_one_sub_cdf, mul_comm]
  simp_rw [hinner]
  have hcdf_int : Integrable (fun x ↦ φ x * cdf μY x) μX :=
    hφ_int.mono (hφm.mul (measurable_cdf' μY)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (cdf_nonneg _ _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (cdf_le_one _ _))
  have hsub_eq : (fun x ↦ φ x * (1 - cdf μY x)) = fun x ↦ φ x - φ x * cdf μY x := by
    ext x; ring
  rw [hsub_eq, integral_sub hφ_int hcdf_int]
  ring

/-- **Zero-censoring unbiasedness for Kaplan–Meier integrals**: if `φ` is supported on `(-∞, a]`
and no censoring occurs on `(-∞, a]` (`cdf μY a = 0`), then the Kaplan–Meier Stieltjes integral
is strictly unbiased. -/
theorem stute_kaplanMeier_unbiased_of_cdf_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] {X Y : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hX : ∀ i, HasLaw (X i) μX P) (hY : ∀ i, HasLaw (Y i) μY P) (hXY : ∀ i, X i ⟂ᵢ[P] Y i)
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ_int : Integrable φ μX)
    {a : ℝ} (hsupp : ∀ x, a < x → φ x = 0) (hG0 : cdf μY a = 0) :
    (∫ ω, (∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ decide (X i ω < Y i ω))).measure) ∂P) = ∫ x, φ x ∂μX := by
  have hb := stute_kaplanMeier_bias_bounds hindep hX hY hXY hZ hφm hφ0 hφ_int
  have hzero : ∫ x, φ x * cdf μY x *
      cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) x ^ (Fintype.card ι - 1) ∂μX = 0 := by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    rcases le_or_gt x a with hxa | hax
    · have hGx : cdf μY x = 0 := le_antisymm ((monotone_cdf μY hxa).trans_eq hG0) (cdf_nonneg _ _)
      simp [hGx]
    · simp [hsupp x hax]
  rw [hzero, neg_zero] at hb
  linarith [hb.1, hb.2]

/-- **Zero-censoring unbiasedness for `kaplanMeierRmst`**: if no censoring occurs on `(-∞, a]`
(`cdf μY a = 0`), then `kaplanMeierRmst ... a` is an unbiased estimator of `rmst μX a`. -/
theorem kaplanMeierRmst_unbiased_of_cdf_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] {X Y : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hX : ∀ i, HasLaw (X i) μX P) (hY : ∀ i, HasLaw (Y i) μY P) (hXY : ∀ i, X i ⟂ᵢ[P] Y i)
    (hZ : Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {a : ℝ} (hG0 : cdf μY a = 0) :
    (∫ ω, kaplanMeierRmst (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ decide (X i ω < Y i ω)) a ∂P) = rmst μX a := by
  rcases le_or_gt a 0 with ha | ha
  · simp_rw [kaplanMeierRmst_of_nonpos _ _ ha]
    rw [rmst_of_nonpos ha, integral_zero]
  · have hb := kaplanMeierRmst_bias_bounds hindep hX hY hXY hZ ha.le
    have hcdf0 : ∀ x ≤ a, cdf μY x = 0 := fun x hx ↦
      le_antisymm ((monotone_cdf μY hx).trans_eq hG0) (cdf_nonneg _ _)
    have hlow : ∫ x in Set.Icc 0 a, x * cdf μY x *
        cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) x ^ (Fintype.card ι - 1) ∂μX = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hcdf0 x hx.2]
    have hup : ∫ x in Set.Iic a, a * cdf μY x *
        cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2) x ^ (Fintype.card ι - 1) ∂μX = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hcdf0 x hx]
    rw [hlow, neg_zero, hup] at hb
    linarith [hb.1, hb.2]

private lemma continuous_cdf_uniformMeasure {a b : ℝ} (hab : a < b) :
    Continuous (cdf (TauCeti.Probability.uniformMeasure a b)) := by
  have heq : ⇑(cdf (TauCeti.Probability.uniformMeasure a b)) =
      fun x ↦ max 0 (min 1 ((x - a) / (b - a))) := by
    ext x
    rw [TauCeti.Probability.cdf_uniformMeasure hab]
    have hba : 0 < b - a := sub_pos.mpr hab
    split_ifs with h1 h2
    · have hle : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) hba.le
      rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
    · have hge : 1 ≤ (x - a) / (b - a) := (one_le_div hba).mpr (by linarith)
      rw [min_eq_left hge, max_eq_right zero_le_one]
    · have hgt : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith) hba.le
      have hlt : (x - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
      rw [min_eq_right hlt, max_eq_right hgt]
  rw [heq]
  exact continuous_const.max
    (continuous_const.min ((continuous_id.sub continuous_const).div_const _))

/-- **Strict negative bias witness (`N = 2`)**: for `N = 2` i.i.d. `Uniform(0, 1)` event and
censoring pairs, all hypotheses of `stute_kaplanMeier_bias_bounds` hold jointly and the bias of
the Kaplan–Meier integral of `φ = 1` is strictly negative (`< 0`). -/
theorem exists_strict_negative_kaplanMeier_bias :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μX μY : Measure ℝ) (_ : IsProbabilityMeasure μX) (_ : IsProbabilityMeasure μY)
      (X Y : Fin 2 → Ω → ℝ) (φ : ℝ → ℝ),
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P ∧
      (∀ i, HasLaw (X i) μX P) ∧ (∀ i, HasLaw (Y i) μY P) ∧ (∀ i, X i ⟂ᵢ[P] Y i) ∧
      Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)) ∧
      Measurable φ ∧ (∀ x, 0 ≤ φ x) ∧ Integrable φ μX ∧
      (∫ ω, (∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ decide (X i ω < Y i ω))).measure) ∂P) - ∫ x, φ x ∂μX < 0 := by
  let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hμ_prob : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by norm_num)
  let ν : Measure (ℝ × ℝ) := μ.prod μ
  let P : Measure (Fin 2 → ℝ × ℝ) := Measure.pi fun _ : Fin 2 ↦ ν
  let X : Fin 2 → (Fin 2 → ℝ × ℝ) → ℝ := fun i z ↦ (z i).1
  let Y : Fin 2 → (Fin 2 → ℝ × ℝ) → ℝ := fun i z ↦ (z i).2
  let φ : ℝ → ℝ := fun _ ↦ 1
  have hindep : iIndepFun (fun i z ↦ (X i z, Y i z)) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id'
  have hpair : ∀ i, HasLaw (fun z ↦ (X i z, Y i z)) ν P := fun i ↦
    ⟨measurable_pi_apply i |>.aemeasurable,
      (measurePreserving_eval (fun _ : Fin 2 ↦ ν) i).map_eq⟩
  have hX : ∀ i, HasLaw (X i) μ P := fun i ↦
    ⟨(measurable_fst.comp (measurable_pi_apply i)).aemeasurable, by
      rw [show X i = Prod.fst ∘ fun z ↦ (X i z, Y i z) from rfl,
        ← Measure.map_map measurable_fst (measurable_pi_apply i), (hpair i).map_eq,
        Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hY : ∀ i, HasLaw (Y i) μ P := fun i ↦
    ⟨(measurable_snd.comp (measurable_pi_apply i)).aemeasurable, by
      rw [show Y i = Prod.snd ∘ fun z ↦ (X i z, Y i z) from rfl,
        ← Measure.map_map measurable_snd (measurable_pi_apply i), (hpair i).map_eq,
        Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hXY : ∀ i, X i ⟂ᵢ[P] Y i := fun i ↦ by
    refine (indepFun_iff_map_prod_eq_prod_map_map (hX i).aemeasurable
      (hY i).aemeasurable (μ := P)).mpr ?_
    rw [(hpair i).map_eq, (hX i).map_eq, (hY i).map_eq]
  have hZ : Continuous (cdf (ν.map fun p : ℝ × ℝ ↦ min p.1 p.2)) := by
    have hcont := continuous_cdf_uniformMeasure (a := (0 : ℝ)) (b := 1) (by norm_num)
    have h_eq : ⇑(cdf (ν.map fun p : ℝ × ℝ ↦ min p.1 p.2)) =
        fun t ↦ 1 - (1 - cdf μ t) * (1 - cdf μ t) := by
      ext t; exact cdf_map_min_prod μ μ t
    rw [h_eq]
    exact continuous_const.sub ((continuous_const.sub hcont).mul (continuous_const.sub hcont))
  let F : (Fin 2 → ℝ × ℝ) → ℝ := fun z ↦
    ∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ min (X i z) (Y i z))
      (fun i ↦ decide (X i z < Y i z))).measure
  have hFm : Measurable F := measurable_integral_kaplanMeierCdf
    (fun i ↦ (measurable_fst.comp (measurable_pi_apply i)).min
      (measurable_snd.comp (measurable_pi_apply i)))
    (fun i ↦ measurable_decide_lt.comp (measurable_pi_apply i)) measurable_const
  have hF_le : ∀ z, F z ≤ 1 := fun z ↦ by
    dsimp only [F, φ]
    rw [integral_kaplanMeierCdf]
    simp_rw [mul_one]
    rcases (eventTimeFinset (fun i ↦ min (X i z) (Y i z))
        (fun i ↦ decide (X i z < Y i z))).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty]; exact zero_le_one
    · let M := (eventTimeFinset (fun i ↦ min (X i z) (Y i z))
        (fun i ↦ decide (X i z < Y i z))).max' hne
      calc ∑ u ∈ eventTimeFinset _ _, kaplanMeierJump _ _ u
          = ∑ u ∈ (eventTimeFinset _ _).filter (· ≤ M), kaplanMeierJump _ _ u := by
            congr 1; exact (Finset.filter_eq_self.mpr fun u hu ↦ Finset.le_max' _ u hu).symm
        _ = kaplanMeierCdf _ _ M := sum_kaplanMeierJump_Iic _ _ M
        _ ≤ 1 := kaplanMeierCdf_le_one _ _ M
  have hF_nn : ∀ z, 0 ≤ F z := fun z ↦ by
    dsimp only [F, φ]
    rw [integral_kaplanMeierCdf]
    exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (kaplanMeierJump_nonneg _ _ u) zero_le_one
  have hF_int : Integrable F P := Integrable.of_bound hFm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hF_nn z)]; exact hF_le z)
  let S : Set (Fin 2 → ℝ × ℝ) :=
    Set.univ.pi fun _ ↦ (Set.Ioc (1 / 2 : ℝ) 1) ×ˢ (Set.Ioc (0 : ℝ) (1 / 2))
  have hSm : MeasurableSet S :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc.prod measurableSet_Ioc
  have hS_pos : 0 < P S := by
    have hsub1 : (0 : ℝ≥0∞) < μ (Set.Ioc (1 / 2 : ℝ) 1) := by
      rw [TauCeti.Probability.uniformMeasure_apply,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (by norm_num) le_rfl)]
      norm_num [Real.volume_Ioc]
    have hsub2 : (0 : ℝ≥0∞) < μ (Set.Ioc (0 : ℝ) (1 / 2)) := by
      rw [TauCeti.Probability.uniformMeasure_apply,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc le_rfl (by norm_num))]
      norm_num [Real.volume_Ioc]
    have hν_pos : 0 < ν ((Set.Ioc (1 / 2 : ℝ) 1) ×ˢ (Set.Ioc (0 : ℝ) (1 / 2))) := by
      rw [Measure.prod_prod]; exact ENNReal.mul_pos hsub1.ne' hsub2.ne'
    rw [show P S = (ν ((Set.Ioc (1 / 2 : ℝ) 1) ×ˢ (Set.Ioc (0 : ℝ) (1 / 2)))) ^ 2 by
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_fin]]
    exact ENNReal.pow_pos hν_pos 2
  have hF_zero : ∀ z ∈ S, F z = 0 := fun z hz ↦ by
    have hz_lt : ∀ i : Fin 2, (z i).2 < (z i).1 := fun i ↦ by
      have hi := Set.mem_univ_pi.mp hz i
      exact hi.2.2.trans_lt hi.1.1
    dsimp only [F]
    rw [integral_kaplanMeierCdf]
    have hemp : eventTimeFinset (fun i ↦ min (X i z) (Y i z))
        (fun i ↦ decide (X i z < Y i z)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun u hu ↦ by
        obtain ⟨i, hδ, _⟩ := mem_eventTimeFinset_iff.mp hu
        exact (hz_lt i).not_gt (decide_eq_true_eq.mp hδ)
    rw [hemp, Finset.sum_empty]
  have hint_lt : ∫ z, F z ∂P < 1 := by
    have hsplit : ∫ z, F z ∂P = (∫ z in S, F z ∂P) + ∫ z in Sᶜ, F z ∂P := by
      rw [← setIntegral_union disjoint_compl_right hSm.compl hF_int.integrableOn
        hF_int.integrableOn, Set.union_compl_self S, setIntegral_univ]
    have hS0 : ∫ z in S, F z ∂P = 0 := setIntegral_eq_zero_of_forall_eq_zero hF_zero
    have hSc_le : ∫ z in Sᶜ, F z ∂P ≤ P.real Sᶜ := by
      calc ∫ z in Sᶜ, F z ∂P ≤ ∫ _ in Sᶜ, (1 : ℝ) ∂P :=
            setIntegral_mono_on hF_int.integrableOn (integrable_const 1).integrableOn hSm.compl
              fun z _ ↦ hF_le z
        _ = P.real Sᶜ := by rw [setIntegral_const, smul_eq_mul, mul_one]
    have hP_pos : 0 < P.real S := ENNReal.toReal_pos hS_pos.ne' (measure_ne_top P S)
    have hP_compl : P.real Sᶜ = 1 - P.real S := probReal_compl_eq_one_sub hSm
    linarith
  have hphi_int_val : ∫ x, φ x ∂μ = 1 := by
    have _ : IsProbabilityMeasure μ := hμ_prob
    simp [φ]
  refine ⟨Fin 2 → ℝ × ℝ, inferInstance, P, inferInstance, μ, μ, hμ_prob, hμ_prob, X, Y, φ,
    hindep, hX, hY, hXY, hZ, measurable_const, fun _ ↦ zero_le_one,
    (integrable_const (1 : ℝ)).mono' (measurable_const.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ by norm_num), ?_⟩
  rw [hphi_int_val]
  exact sub_lt_zero.mpr hint_lt

/-- **Dependent-censoring positive-bias counterexample (`N = 2`)**: for `N = 2` i.i.d. pairs
`(X i, Y i)` where `X i ~ Uniform(0, 2)` and `Y i = if X i ≤ 1 then X i + 1 else X i - 1`, all
marginal, sample-independence, and continuous-minimum-CDF hypotheses of
`stute_kaplanMeier_bias_bounds` hold (only `X i ⟂ᵢ[P] Y i` fails), yet the Kaplan–Meier integral
of `φ = 1_{(-∞, 1]}` has strictly positive bias (`> 0`). -/
theorem exists_pos_kaplanMeier_bias_of_dependent :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μX μY : Measure ℝ) (_ : IsProbabilityMeasure μX) (_ : IsProbabilityMeasure μY)
      (X Y : Fin 2 → Ω → ℝ) (φ : ℝ → ℝ),
      iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P ∧
      (∀ i, HasLaw (X i) μX P) ∧ (∀ i, HasLaw (Y i) μY P) ∧
      Continuous (cdf ((μX.prod μY).map fun p : ℝ × ℝ ↦ min p.1 p.2)) ∧
      Measurable φ ∧ (∀ x, 0 ≤ φ x) ∧ Integrable φ μX ∧
      0 < (∫ ω, (∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
        (fun i ↦ decide (X i ω < Y i ω))).measure) ∂P) - ∫ x, φ x ∂μX := by
  let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 2
  have hμ_prob : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by norm_num)
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ
  let g : ℝ → ℝ := fun x ↦ if x ≤ 1 then x + 1 else x - 1
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Iic (measurable_id.add_const 1) (measurable_id.sub_const 1)
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  let Y : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ g (ω i)
  let φ : ℝ → ℝ := (Set.Iic (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  have hφm : Measurable φ := measurable_const.indicator measurableSet_Iic
  have hφ0 : ∀ x, 0 ≤ φ x := fun x ↦ by
    dsimp only [φ]; rw [Set.indicator_apply]; split_ifs <;> norm_num
  have hφ_int : Integrable φ μ := Integrable.of_bound hφm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hφ0 x)]; dsimp only [φ]; rw [Set.indicator_apply]
      split_ifs <;> norm_num)
  have hindep_X : iIndepFun X P := iIndepFun_pi fun _ ↦ aemeasurable_id'
  have hindep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P :=
    hindep_X.comp (fun _ x ↦ (x, g x)) fun _ ↦ measurable_id.prodMk hg_meas
  have hX : ∀ i, HasLaw (X i) μ P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ : Fin 2 ↦ μ) i).map_eq⟩
  have hmap_g : μ.map g = μ := by
    ext s hs
    rw [Measure.map_apply hg_meas hs]
    have hsplit : g ⁻¹' s ∩ Set.Ioc 0 2 =
        (g ⁻¹' s ∩ Set.Ioc 0 1) ∪ (g ⁻¹' s ∩ Set.Ioc 1 2) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro ⟨hx1, h0, h2⟩
        rcases le_or_gt x 1 with hle | hgt
        · exact Or.inl ⟨hx1, h0, hle⟩
        · exact Or.inr ⟨hx1, hgt, h2⟩
      · rintro (⟨hx1, h0, h1⟩ | ⟨hx1, h1, h2⟩)
        · exact ⟨hx1, h0, h1.trans (by norm_num)⟩
        · exact ⟨hx1, (by norm_num : (0 : ℝ) < 1).trans h1, h2⟩
    have hpre1 : g ⁻¹' s ∩ Set.Ioc 0 1 = (fun x : ℝ ↦ x + 1) ⁻¹' (s ∩ Set.Ioc 1 2) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, g]
      constructor
      · rintro ⟨hgs, h0, h1⟩
        rw [ite_eq_left h1] at hgs
        exact ⟨hgs, by linarith, by linarith⟩
      · rintro ⟨hs1, h1, h2⟩
        have hx1 : x ≤ 1 := by linarith
        exact ⟨by rwa [ite_eq_left hx1], by linarith, hx1⟩
    have hpre2 : g ⁻¹' s ∩ Set.Ioc 1 2 = (fun x : ℝ ↦ x - 1) ⁻¹' (s ∩ Set.Ioc 0 1) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, g]
      constructor
      · rintro ⟨hgs, h1, h2⟩
        rw [ite_eq_right (not_le_of_gt h1)] at hgs
        exact ⟨hgs, by linarith, by linarith⟩
      · rintro ⟨hs1, h0, h1⟩
        have hx1 : 1 < x := by linarith
        exact ⟨by rwa [ite_eq_right (not_le_of_gt hx1)], hx1, by linarith⟩
    have hdisj_pre : Disjoint (g ⁻¹' s ∩ Set.Ioc 0 1) (g ⁻¹' s ∩ Set.Ioc 1 2) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.2.1 h1.2.2
    have hdisj_img : Disjoint (s ∩ Set.Ioc 1 2) (s ∩ Set.Ioc 0 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2.1 h2.2.2
    have hunion_img : s ∩ Set.Ioc 0 2 = (s ∩ Set.Ioc 1 2) ∪ (s ∩ Set.Ioc 0 1) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro ⟨hxs, h0, h2⟩
        rcases le_or_gt x 1 with hle | hgt
        · exact Or.inr ⟨hxs, h0, hle⟩
        · exact Or.inl ⟨hxs, hgt, h2⟩
      · rintro (⟨hxs, h1, h2⟩ | ⟨hxs, h0, h1⟩)
        · exact ⟨hxs, (by norm_num : (0 : ℝ) < 1).trans h1, h2⟩
        · exact ⟨hxs, h0, h1.trans (by norm_num)⟩
    have hm1 : volume ((fun x : ℝ ↦ x + 1) ⁻¹' (s ∩ Set.Ioc 1 2)) = volume (s ∩ Set.Ioc 1 2) :=
      (measurePreserving_add_right volume (1 : ℝ)).measure_preimage
        (hs.inter measurableSet_Ioc).nullMeasurableSet
    have hm2 : volume ((fun x : ℝ ↦ x - 1) ⁻¹' (s ∩ Set.Ioc 0 1)) = volume (s ∩ Set.Ioc 0 1) :=
      (measurePreserving_sub_right volume (1 : ℝ)).measure_preimage
        (hs.inter measurableSet_Ioc).nullMeasurableSet
    rw [TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply,
      hsplit, measure_union hdisj_pre ((hg_meas hs).inter measurableSet_Ioc),
      hpre1, hpre2, hm1, hm2, ← measure_union hdisj_img (hs.inter measurableSet_Ioc),
      ← hunion_img]
  have hY : ∀ i, HasLaw (Y i) μ P := fun i ↦ by
    refine ⟨(hg_meas.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    rw [show Y i = g ∘ X i from rfl, ← Measure.map_map hg_meas (measurable_pi_apply i),
      (hX i).map_eq, hmap_g]
  have hZ : Continuous (cdf ((μ.prod μ).map fun p : ℝ × ℝ ↦ min p.1 p.2)) := by
    have hcont := continuous_cdf_uniformMeasure (a := (0 : ℝ)) (b := 2) (by norm_num)
    have h_eq : ⇑(cdf ((μ.prod μ).map fun p : ℝ × ℝ ↦ min p.1 p.2)) =
        fun t ↦ 1 - (1 - cdf μ t) * (1 - cdf μ t) := by
      ext t; exact cdf_map_min_prod μ μ t
    rw [h_eq]
    exact continuous_const.sub ((continuous_const.sub hcont).mul (continuous_const.sub hcont))
  let F : (Fin 2 → ℝ) → ℝ := fun ω ↦
    ∫ u, φ u ∂(kaplanMeierCdf (fun i ↦ min (X i ω) (Y i ω))
      (fun i ↦ decide (X i ω < Y i ω))).measure
  have hF_eq : ∀ ω, F ω = 1 - kaplanMeier (fun i ↦ min (X i ω) (Y i ω))
      (fun i ↦ decide (X i ω < Y i ω)) 1 := fun ω ↦ by
    dsimp only [F, φ]
    rw [integral_indicator measurableSet_Iic, setIntegral_one_Iic_kaplanMeierCdf,
      kaplanMeierCdf_apply]
  have hFm : Measurable F := measurable_integral_kaplanMeierCdf
    (fun i ↦ (measurable_pi_apply i).min (hg_meas.comp (measurable_pi_apply i)))
    (fun i ↦ measurable_decide_lt.comp ((measurable_pi_apply i).prodMk
      (hg_meas.comp (measurable_pi_apply i)))) hφm
  have hF_nn : ∀ ω, 0 ≤ F ω := fun ω ↦ by
    rw [hF_eq]; exact sub_nonneg.mpr (kaplanMeier_le_one _ _ 1)
  have hF_le : ∀ ω, F ω ≤ 1 := fun ω ↦ by
    rw [hF_eq]; exact sub_le_self _ (kaplanMeier_nonneg _ _ 1)
  have hF_int : Integrable F P := Integrable.of_bound hFm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hF_nn ω)]; exact hF_le ω)
  let rect : Set ℝ → Set ℝ → Set (Fin 2 → ℝ) := fun A B ↦
    {ω : Fin 2 → ℝ | ω 0 ∈ A ∧ ω 1 ∈ B}
  have hrect_meas : ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      MeasurableSet (rect A B) := fun {A B} hA hB ↦ by
    rw [show rect A B = Set.univ.pi ![A, B] from by
      ext ω; simp only [rect, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_two]
      rfl]
    exact MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> assumption
  have hP_rect : ∀ (A B : Set ℝ), P.real (rect A B) = μ.real A * μ.real B := fun A B ↦ by
    rw [show rect A B = Set.univ.pi ![A, B] from by
      ext ω; simp only [rect, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_two]
      rfl,
      Measure.real_def, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
    rfl
  have hμ_Ioc_real : ∀ {c d : ℝ}, 0 ≤ c → c ≤ d → d ≤ 2 →
      μ.real (Set.Ioc c d) = (d - c) / 2 := fun {c d} hc hcd hd ↦ by
    rw [Measure.real_def, TauCeti.Probability.uniformMeasure_apply,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc hc hd), Real.volume_Ioc,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]
    ring
  let Q₁₁ := rect (Set.Ioc 0 1) (Set.Ioc 0 1)
  let Q₁₂ := rect (Set.Ioc 0 1) (Set.Ioc 1 2)
  let Q₂₁ := rect (Set.Ioc 1 2) (Set.Ioc 0 1)
  let R₁₂ := rect (Set.Ioc (1 / 2) 1) (Set.Ioc 1 (3 / 2))
  have hQ₁₁m : MeasurableSet Q₁₁ := hrect_meas measurableSet_Ioc measurableSet_Ioc
  have hQ₁₂m : MeasurableSet Q₁₂ := hrect_meas measurableSet_Ioc measurableSet_Ioc
  have hQ₂₁m : MeasurableSet Q₂₁ := hrect_meas measurableSet_Ioc measurableSet_Ioc
  have hR₁₂m : MeasurableSet R₁₂ := hrect_meas measurableSet_Ioc measurableSet_Ioc
  have hF_Q₁₁ : ∀ ω ∈ Q₁₁, F ω = 1 := fun ω hω ↦ by
    rcases hω with ⟨h0, h1⟩
    have hZ0 : min (X 0 ω) (Y 0 ω) = ω 0 := by
      dsimp only [X, Y, g]; rw [ite_eq_left h0.2]; exact min_eq_left (by linarith)
    have hZ1 : min (X 1 ω) (Y 1 ω) = ω 1 := by
      dsimp only [X, Y, g]; rw [ite_eq_left h1.2]; exact min_eq_left (by linarith)
    have hδ0 : decide (X 0 ω < Y 0 ω) = true :=
      decide_eq_true (by dsimp only [X, Y, g]; rw [ite_eq_left h0.2]; linarith)
    have hδ1 : decide (X 1 ω < Y 1 ω) = true :=
      decide_eq_true (by dsimp only [X, Y, g]; rw [ite_eq_left h1.2]; linarith)
    let Z : Fin 2 → ℝ := fun i ↦ min (X i ω) (Y i ω)
    let δ : Fin 2 → Bool := fun i ↦ decide (X i ω < Y i ω)
    have hδ_all : ∀ i, δ i = true := fun i ↦ by fin_cases i <;> assumption
    let M := max (Z 0) (Z 1)
    have hM_le : M ≤ 1 := max_le (by dsimp [Z]; linarith [hZ0, h0.2])
      (by dsimp [Z]; linarith [hZ1, h1.2])
    have hM_mem : M ∈ (eventTimeFinset Z δ).filter (· ≤ 1) := by
      rw [Finset.mem_filter]
      refine ⟨mem_eventTimeFinset_iff.mpr ?_, hM_le⟩
      rcases le_total (Z 0) (Z 1) with hle | hle
      · exact ⟨1, hδ_all 1, by simp [M, max_eq_right hle]⟩
      · exact ⟨0, hδ_all 0, by simp [M, max_eq_left hle]⟩
    have hev_eq : eventCountAt Z δ M = atRiskCount Z M := by
      rw [eventCountAt_def, atRiskCount_def]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hZi, _⟩ ↦ hZi.ge, fun hle ↦ ⟨le_antisymm ?_ hle, hδ_all i⟩⟩
      fin_cases i <;> simp [M]
    have hpos : (0 : ℝ) < atRiskCount Z M := by
      exact_mod_cast atRiskCount_pos_of_mem_eventTimeFinset (Finset.mem_filter.mp hM_mem).1
    have hkm0 : kaplanMeier Z δ 1 = 0 := by
      rw [kaplanMeier_def]
      refine Finset.prod_eq_zero hM_mem ?_
      rw [hev_eq, div_self hpos.ne', sub_self]
    rw [hF_eq, hkm0, sub_zero]
  have hhalf_of_unique : ∀ ω (i₀ i₁ : Fin 2), i₀ ≠ i₁ →
      min (X i₀ ω) (Y i₀ ω) ≤ 1 → decide (X i₀ ω < Y i₀ ω) = true →
      decide (X i₁ ω < Y i₁ ω) = false → 1 / 2 ≤ F ω := fun ω i₀ i₁ hne hZ₀ hδ₀ hδ₁ ↦ by
    let Z : Fin 2 → ℝ := fun i ↦ min (X i ω) (Y i ω)
    let δ : Fin 2 → Bool := fun i ↦ decide (X i ω < Y i ω)
    have hcases : ∀ i : Fin 2, i = i₀ ∨ i = i₁ := fun i ↦ by
      fin_cases i <;> fin_cases i₀ <;> fin_cases i₁ <;> simp_all
    have hfin : eventTimeFinset Z δ = {Z i₀} := by
      ext u; rw [mem_eventTimeFinset_iff, Finset.mem_singleton]
      refine ⟨fun ⟨i, hδi, hZi⟩ ↦ ?_, fun hu ↦ ⟨i₀, hδ₀, hu.symm⟩⟩
      rcases hcases i with rfl | rfl
      · exact hZi.symm
      · exact absurd hδi (by dsimp only [δ]; rw [hδ₁]; simp)
    have hev : eventCountAt Z δ (Z i₀) = 1 := by
      rw [eventCountAt_def, show Finset.univ.filter (fun i ↦ Z i = Z i₀ ∧ δ i = true) = {i₀} by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨_, hδi⟩ ↦ ?_, fun hi ↦ by subst hi; exact ⟨rfl, hδ₀⟩⟩
        rcases hcases i with rfl | rfl
        · rfl
        · exact absurd hδi (by dsimp only [δ]; rw [hδ₁]; simp), Finset.card_singleton]
    have har_pos : 0 < atRiskCount Z (Z i₀) :=
      atRiskCount_pos_of_mem_eventTimeFinset (by rw [hfin]; exact Finset.mem_singleton_self _)
    have har_le : atRiskCount Z (Z i₀) ≤ 2 := by
      rw [atRiskCount_def]
      exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin 2)
    have hkm_le : kaplanMeier Z δ 1 ≤ 1 / 2 := by
      rw [kaplanMeier_def, hfin, Finset.filter_singleton, ite_eq_left hZ₀, Finset.prod_singleton,
        hev, Nat.cast_one]
      have har_real : (atRiskCount Z (Z i₀) : ℝ) ≤ 2 := by exact_mod_cast har_le
      have har_pos_r : (0 : ℝ) < atRiskCount Z (Z i₀) := by exact_mod_cast har_pos
      have hdiv : (1 / 2 : ℝ) ≤ 1 / (atRiskCount Z (Z i₀) : ℝ) :=
        one_div_le_one_div_of_le har_pos_r har_real
      linarith
    rw [hF_eq]; change 1 / 2 ≤ 1 - kaplanMeier Z δ 1; linarith
  have hF_Q₁₂ : ∀ ω ∈ Q₁₂, 1 / 2 ≤ F ω := fun ω ⟨h0, h1⟩ ↦ by
    refine hhalf_of_unique ω 0 1 (by decide) ?_ ?_ ?_
    · dsimp only [X, Y, g]; rw [ite_eq_left h0.2]; exact (min_le_left _ _).trans h0.2
    · exact decide_eq_true (by dsimp only [X, Y, g]; rw [ite_eq_left h0.2]; linarith)
    · exact decide_eq_false
        (by dsimp only [X, Y, g]; rw [ite_eq_right (not_le_of_gt h1.1)]; linarith)
  have hF_Q₂₁ : ∀ ω ∈ Q₂₁, 1 / 2 ≤ F ω := fun ω ⟨h0, h1⟩ ↦ by
    refine hhalf_of_unique ω 1 0 (by decide) ?_ ?_ ?_
    · dsimp only [X, Y, g]; rw [ite_eq_left h1.2]; exact (min_le_left _ _).trans h1.2
    · exact decide_eq_true (by dsimp only [X, Y, g]; rw [ite_eq_left h1.2]; linarith)
    · exact decide_eq_false
        (by dsimp only [X, Y, g]; rw [ite_eq_right (not_le_of_gt h0.1)]; linarith)
  have hF_R₁₂ : ∀ ω ∈ R₁₂, F ω = 1 := fun ω ⟨h0, h1⟩ ↦ by
    let Z : Fin 2 → ℝ := fun i ↦ min (X i ω) (Y i ω)
    let δ : Fin 2 → Bool := fun i ↦ decide (X i ω < Y i ω)
    have hZ0 : Z 0 = ω 0 := by
      dsimp only [Z, X, Y, g]; rw [ite_eq_left h0.2]; exact min_eq_left (by linarith)
    have hZ1 : Z 1 = ω 1 - 1 := by
      dsimp only [Z, X, Y, g]; rw [ite_eq_right (not_le_of_gt h1.1)]
      exact min_eq_right (by linarith)
    have hδ0 : δ 0 = true :=
      decide_eq_true (by dsimp only [X, Y, g]; rw [ite_eq_left h0.2]; linarith)
    have hδ1 : δ 1 = false :=
      decide_eq_false (by dsimp only [X, Y, g]; rw [ite_eq_right (not_le_of_gt h1.1)]; linarith)
    have hZ0_le : Z 0 ≤ 1 := by rw [hZ0]; exact h0.2
    have hZ_lt : Z 1 < Z 0 := by rw [hZ0, hZ1]; linarith [h0.1, h1.2]
    have hfin : eventTimeFinset Z δ = {Z 0} := by
      ext u; rw [mem_eventTimeFinset_iff, Finset.mem_singleton]
      refine ⟨fun ⟨i, hδi, hZi⟩ ↦ ?_, fun hu ↦ ⟨0, hδ0, hu.symm⟩⟩
      fin_cases i
      · exact hZi.symm
      · exact absurd hδi (by simp [hδ1])
    have hev : eventCountAt Z δ (Z 0) = 1 := by
      rw [eventCountAt_def, show Finset.univ.filter (fun i ↦ Z i = Z 0 ∧ δ i = true) = {0} by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨_, hδi⟩ ↦ ?_, fun hi ↦ by subst hi; exact ⟨rfl, hδ0⟩⟩
        fin_cases i
        · rfl
        · exact absurd hδi (by simp [hδ1]), Finset.card_singleton]
    have har : atRiskCount Z (Z 0) = 1 := by
      rw [atRiskCount_def, show Finset.univ.filter (fun i : Fin 2 ↦ Z 0 ≤ Z i) = {0} by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun hle ↦ ?_, fun hi ↦ hi ▸ le_rfl⟩
        fin_cases i
        · rfl
        · exact absurd hle (not_le_of_gt hZ_lt), Finset.card_singleton]
    rw [hF_eq]; change 1 - kaplanMeier Z δ 1 = 1
    rw [kaplanMeier_def, hfin, Finset.filter_singleton, ite_eq_left hZ0_le, Finset.prod_singleton,
      hev, har]
    norm_num
  have hR_sub : R₁₂ ⊆ Q₁₂ := fun _ ⟨h0, h1⟩ ↦
    ⟨⟨(by norm_num : (0 : ℝ) < 1 / 2).trans h0.1, h0.2⟩,
     ⟨h1.1, h1.2.trans (by norm_num)⟩⟩
  have hI_Q₁₁ : ∫ ω in Q₁₁, F ω ∂P = 1 / 4 := by
    rw [setIntegral_congr_fun hQ₁₁m hF_Q₁₁, setIntegral_const, smul_eq_mul, mul_one,
      hP_rect, hμ_Ioc_real le_rfl (by norm_num) (by norm_num)]
    norm_num
  have hI_Q₁₂ : 5 / 32 ≤ ∫ ω in Q₁₂, F ω ∂P := by
    have hsp : Q₁₂ = R₁₂ ∪ (Q₁₂ \ R₁₂) := (Set.union_sdiff_cancel hR_sub).symm
    have hdisj : Disjoint R₁₂ (Q₁₂ \ R₁₂) := disjoint_sdiff_self_right
    have hI_split : ∫ ω in Q₁₂, F ω ∂P =
        (∫ ω in R₁₂, F ω ∂P) + ∫ ω in Q₁₂ \ R₁₂, F ω ∂P := by
      conv_lhs => rw [hsp]
      exact setIntegral_union hdisj (hQ₁₂m.diff hR₁₂m) hF_int.integrableOn hF_int.integrableOn
    have hI_R : ∫ ω in R₁₂, F ω ∂P = 1 / 16 := by
      rw [setIntegral_congr_fun hR₁₂m hF_R₁₂, setIntegral_const, smul_eq_mul, mul_one, hP_rect,
        hμ_Ioc_real (by norm_num) (by norm_num) (by norm_num),
        hμ_Ioc_real (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    have hI_diff : 3 / 32 ≤ ∫ ω in Q₁₂ \ R₁₂, F ω ∂P := by
      have hmono : ∫ _ in Q₁₂ \ R₁₂, (1 / 2 : ℝ) ∂P ≤ ∫ ω in Q₁₂ \ R₁₂, F ω ∂P :=
        setIntegral_mono_on (integrable_const _).integrableOn hF_int.integrableOn
          (hQ₁₂m.diff hR₁₂m) fun ω hω ↦ hF_Q₁₂ ω hω.1
      have hP_diff : P.real (Q₁₂ \ R₁₂) = 3 / 16 := by
        rw [measureReal_sdiff hR_sub hR₁₂m, hP_rect, hP_rect,
          hμ_Ioc_real le_rfl (by norm_num) (by norm_num),
          hμ_Ioc_real (by norm_num) (by norm_num) (by norm_num),
          hμ_Ioc_real (by norm_num) (by norm_num) (by norm_num),
          hμ_Ioc_real (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      rw [setIntegral_const, smul_eq_mul, hP_diff] at hmono
      linarith
    linarith
  have hI_Q₂₁ : 1 / 8 ≤ ∫ ω in Q₂₁, F ω ∂P := by
    have hmono : ∫ _ in Q₂₁, (1 / 2 : ℝ) ∂P ≤ ∫ ω in Q₂₁, F ω ∂P :=
      setIntegral_mono_on (integrable_const _).integrableOn hF_int.integrableOn hQ₂₁m hF_Q₂₁
    rw [setIntegral_const, smul_eq_mul, hP_rect,
      hμ_Ioc_real (by norm_num) (by norm_num) (by norm_num),
      hμ_Ioc_real le_rfl (by norm_num) (by norm_num)] at hmono
    linarith
  have hdisj12 : Disjoint Q₁₁ Q₁₂ :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.2.1 h1.2.2
  have hdisj123 : Disjoint (Q₁₁ ∪ Q₁₂) Q₂₁ := by
    refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1.1 h1.1.2
    · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1.1 h1.1.2
  have hint_gt : 1 / 2 < ∫ ω, F ω ∂P := by
    have huni : Set.univ = (Q₁₁ ∪ Q₁₂ ∪ Q₂₁) ∪ (Q₁₁ ∪ Q₁₂ ∪ Q₂₁)ᶜ :=
      (Set.union_compl_self _).symm
    have hm123 : MeasurableSet (Q₁₁ ∪ Q₁₂ ∪ Q₂₁) := (hQ₁₁m.union hQ₁₂m).union hQ₂₁m
    have hsp_all : ∫ ω, F ω ∂P =
        (∫ ω in (Q₁₁ ∪ Q₁₂ ∪ Q₂₁), F ω ∂P) + ∫ ω in (Q₁₁ ∪ Q₁₂ ∪ Q₂₁)ᶜ, F ω ∂P := by
      rw [← setIntegral_univ, huni]
      exact setIntegral_union disjoint_compl_right hm123.compl
        hF_int.integrableOn hF_int.integrableOn
    have hsp_123 : ∫ ω in (Q₁₁ ∪ Q₁₂ ∪ Q₂₁), F ω ∂P =
        (∫ ω in Q₁₁, F ω ∂P) + (∫ ω in Q₁₂, F ω ∂P) + ∫ ω in Q₂₁, F ω ∂P := by
      rw [setIntegral_union hdisj123 hQ₂₁m hF_int.integrableOn hF_int.integrableOn,
        setIntegral_union hdisj12 hQ₁₂m hF_int.integrableOn hF_int.integrableOn]
    have hcomp_nn : 0 ≤ ∫ ω in (Q₁₁ ∪ Q₁₂ ∪ Q₂₁)ᶜ, F ω ∂P :=
      setIntegral_nonneg hm123.compl fun ω _ ↦ hF_nn ω
    linarith
  have hphi_int_val : ∫ x, φ x ∂μ = 1 / 2 := by
    dsimp only [φ]
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      ← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure (by norm_num)]
    norm_num
  refine ⟨Fin 2 → ℝ, inferInstance, P, inferInstance, μ, μ, hμ_prob, hμ_prob, X, Y, φ,
    hindep, hX, hY, hZ, hφm, hφ0, hφ_int, ?_⟩
  rw [hphi_int_val]
  linarith

end SharpnessAndWitnesses

end ProbabilityTheory
