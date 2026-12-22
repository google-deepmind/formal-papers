module

public import PaperLib.Probability.AffineTermStructure.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Kawazu–Watanabe Conservativeness Criterion for CBI Parameters

This module defines the Kawazu–Watanabe / Grey conservativeness (non-explosion) criterion
`CBIParams.IsConservative` ($\int_{(0, \varepsilon)} (\max(0, \mathcal{R}_P(y)))^{-1}
\,\mathrm{d}y = \infty$ for every $\varepsilon > 0$), proves that finite large-jump first moment
($\int_{(1, \infty)} y\,\mu(\mathrm{d}y) < \infty$) implies conservativeness, establishes
conservativeness for `CBIParams.zero`, `CBIParams.deterministic`, and `CBIParams.cir`, and
constructs an explicit non-conservative heavy-tailed parameter tuple
`exists_not_isConservative_cbiParams` ($\mu(\mathrm{d}z) = z^{-3/2}\mathbf{1}_{(1, \infty)}(z)
\,\mathrm{d}z$).

## Main declarations

* `ProbabilityTheory.CBIParams.IsConservative`,
  `ProbabilityTheory.CBIParams.isConservative_of_integrableOn_Ioi_one`,
  `ProbabilityTheory.CBIParams.isConservative_zero`,
  `ProbabilityTheory.CBIParams.isConservative_deterministic`,
  `ProbabilityTheory.CBIParams.isConservative_cir`,
  `ProbabilityTheory.exists_not_isConservative_cbiParams`.

## References

* Michał Barski, Rafał Łochowski, *Affine term structure models driven by independent Lévy
  processes*, arXiv:2402.07503 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Kawazu–Watanabe Conservativeness Criterion and Heavy-Tailed Counterexample -/

/-- **Kawazu–Watanabe / Grey conservativeness (non-explosion) criterion** for `P : CBIParams`:
for every $\varepsilon > 0$,
$\int_{(0, \varepsilon)} \bigl(\max(0, \mathcal{R}_P(y))\bigr)^{-1}\,\mathrm{d}y = \infty$. -/
def CBIParams.IsConservative (P : CBIParams) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∫⁻ y in Ioo 0 ε, (ENNReal.ofReal (max 0 (P.branchingMechanism y)))⁻¹ = ∞

lemma CBIParams.isConservative_def (P : CBIParams) :
    P.IsConservative =
      (∀ ⦃ε : ℝ⦄, 0 < ε →
        ∫⁻ y in Ioo 0 ε, (ENNReal.ofReal (max 0 (P.branchingMechanism y)))⁻¹ = ∞) := rfl

@[simp, grind =]
lemma CBIParams.isConservative_iff {P : CBIParams} :
    P.IsConservative ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∫⁻ y in Ioo 0 ε, (ENNReal.ofReal (max 0 (P.branchingMechanism y)))⁻¹ = ∞ := Iff.rfl

/-- Every admissible CBI parameter tuple whose branching measure integrates $y$ on $(1, \infty)$ is
conservative in the sense of Kawazu–Watanabe. -/
theorem CBIParams.isConservative_of_integrableOn_Ioi_one (P : CBIParams)
    (hmom : IntegrableOn (fun y : ℝ ↦ y) (Ioi 1) P.branchMeasure) :
    P.IsConservative := by
  intro ε hε
  let M : ℝ := max 1 (P.linDrift + ∫ z in Ioi 1, (z - 1) ∂P.branchMeasure)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_le : ∀ y ∈ Ioo 0 ε, max 0 (P.branchingMechanism y) ≤ M * y := fun y hy ↦ by
    refine max_le (mul_nonneg hM_pos.le hy.1.le) ?_
    rw [P.branchingMechanism_eq_linearComp hmom hy.1.le]
    have hquad : -P.diffCoeff * y ^ 2 ≤ 0 := by nlinarith [P.diffCoeff_nonneg, sq_nonneg y]
    have hint_nn : 0 ≤ ∫ z in Ioi 0, (Real.exp (-y * z) - 1 + y * z) ∂P.branchMeasure :=
      setIntegral_nonneg measurableSet_Ioi fun z _ ↦ by
        linarith [Real.add_one_le_exp (-y * z)]
    have hlin : (P.linDrift + ∫ z in Ioi 1, (z - 1) ∂P.branchMeasure) * y ≤ M * y :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hy.1.le
    linarith
  have hdiv_top : ∫⁻ y in Ioo 0 ε, ENNReal.ofReal (y⁻¹) = ∞ := by
    by_contra hlt
    push Not at hlt
    have hint_rpow : IntegrableOn (fun y : ℝ ↦ y ^ (-1 : ℝ)) (Ioo 0 ε) volume := by
      have hcont : ContinuousOn (fun y : ℝ ↦ y ^ (-1 : ℝ)) (Ioo 0 ε) :=
        continuousOn_id.rpow_const fun y hy ↦ Or.inl hy.1.ne'
      refine ⟨hcont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
      rw [HasFiniteIntegral]
      refine (setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_).trans_lt hlt.lt_top
      rw [Real.rpow_neg_one, Real.eNorm_eq_ofReal (inv_pos.mpr hy.1).le]
    exact absurd ((intervalIntegral.integrableOn_Ioo_rpow_iff hε).mp hint_rpow) (lt_irrefl _)
  have hlower : ENNReal.ofReal (M⁻¹) * ∫⁻ y in Ioo 0 ε, ENNReal.ofReal (y⁻¹) ≤
      ∫⁻ y in Ioo 0 ε, (ENNReal.ofReal (max 0 (P.branchingMechanism y)))⁻¹ := by
    rw [← lintegral_const_mul _ (measurable_inv.ennreal_ofReal)]
    refine setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ?_
    have hMy_pos : 0 < M * y := mul_pos hM_pos hy.1
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le), ← mul_inv,
      ENNReal.ofReal_inv_of_pos hMy_pos]
    exact ENNReal.inv_le_inv' (ENNReal.ofReal_le_ofReal (hR_le y hy))
  have hMinv_ne : ENNReal.ofReal (M⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hM_pos)).ne'
  rw [hdiv_top, ENNReal.mul_top hMinv_ne] at hlower
  exact top_unique hlower

theorem CBIParams.isConservative_zero : CBIParams.zero.IsConservative :=
  CBIParams.zero.isConservative_of_integrableOn_Ioi_one
    (by simp [IntegrableOn])

theorem CBIParams.isConservative_deterministic (a b : ℝ) (hb : 0 ≤ b) :
    (CBIParams.deterministic a b hb).IsConservative :=
  (CBIParams.deterministic a b hb).isConservative_of_integrableOn_Ioi_one
    (by simp [IntegrableOn])

theorem CBIParams.isConservative_cir (c a b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    (CBIParams.cir c a b hc hb).IsConservative :=
  (CBIParams.cir c a b hc hb).isConservative_of_integrableOn_Ioi_one
    (by simp [IntegrableOn])

/-- Sharpness of Kawazu–Watanabe conservativeness: there exists an admissible parameter tuple
`P : CBIParams` (with heavy-tailed branching jump measure
$\mu(\mathrm{d}z) = z^{-3/2}\mathbf{1}_{(1, \infty)}(z)\,\mathrm{d}z$) such that
`¬ P.IsConservative`. -/
theorem exists_not_isConservative_cbiParams : ∃ P : CBIParams, ¬ P.IsConservative := by
  let w : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (z ^ (-(3 / 2 : ℝ)))
  have hw_meas : Measurable w := (measurable_id.pow_const _).ennreal_ofReal
  let μ : Measure ℝ := (volume.restrict (Ioi 1)).withDensity w
  have hint_32 : IntegrableOn (fun z : ℝ ↦ z ^ (-(3 / 2 : ℝ))) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hμ_Iic_one : μ (Iic 1) = 0 := by
    change ((volume.restrict (Ioi 1)).withDensity w) (Iic 1) = 0
    rw [withDensity_apply _ measurableSet_Iic, setLIntegral_measure_zero _ _]
    rw [Measure.restrict_apply' measurableSet_Ioi]
    have hempty : Iic (1 : ℝ) ∩ Ioi 1 = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun z hz ↦ not_lt_of_ge hz.1 hz.2
    rw [hempty, measure_empty]
  have hμ_Ioi_one : μ (Ioi 1) < ∞ := by
    change ((volume.restrict (Ioi 1)).withDensity w) (Ioi 1) < ∞
    rw [withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_self]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_).trans_lt
      hint_32.hasFiniteIntegral
    have hz0 : 0 < z := zero_lt_one.trans hz
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hz0.le _)]
  have hμ_sp : IsSpectrallyPositiveLevyMeasure μ := by
    refine isSpectrallyPositiveLevyMeasure_iff_Ioi.mpr ⟨?_, ?_⟩
    · exact measure_mono_null (Iic_subset_Iic.mpr zero_le_one) hμ_Iic_one
    · have hdecomp : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hdecomp, lintegral_union measurableSet_Ioi
        (disjoint_left.mpr fun z (hz1 : z ∈ Ioc 0 1) (hz2 : z ∈ Ioi 1) ↦ not_lt_of_ge hz1.2 hz2)]
      have h0 : ∫⁻ z in Ioc 0 1, ENNReal.ofReal (min 1 (z ^ 2)) ∂μ = 0 :=
        setLIntegral_measure_zero _ _ (measure_mono_null Ioc_subset_Iic_self hμ_Iic_one)
      rw [h0, zero_add]
      calc
        ∫⁻ z in Ioi 1, ENNReal.ofReal (min 1 (z ^ 2)) ∂μ
            ≤ ∫⁻ _ in Ioi (1 : ℝ), (1 : ℝ≥0∞) ∂μ :=
              setLIntegral_mono' measurableSet_Ioi fun z _ ↦
                ENNReal.ofReal_le_one.mpr (min_le_left 1 (z ^ 2))
        _ = μ (Ioi 1) := setLIntegral_one _
        _ < ∞ := hμ_Ioi_one
  let P : CBIParams :=
    { diffCoeff := 0
      linDrift := 0
      immDrift := 0
      immMeasure := 0
      branchMeasure := μ
      isSubordinator_imm := CBIParams.zero.isSubordinator_imm
      isSpectrallyPositive_branch := hμ_sp }
  refine ⟨P, fun hcons ↦ ?_⟩
  let ε : ℝ := 1 / 64
  have hε : 0 < ε := by norm_num [ε]
  have hR_lower : ∀ y ∈ Ioo 0 ε, (1 / 4 : ℝ) * y ^ (1 / 2 : ℝ) ≤ P.branchingMechanism y := by
    intro y ⟨hy0, hyε⟩
    have hy_lt1 : y < 1 / 4 := by dsimp [ε] at hyε; linarith
    have h2y_gt1 : 1 < 2 / y := by
      rw [lt_div_iff₀ hy0]; linarith
    have hR_eq : P.branchingMechanism y =
        ∫ z in Ioi 1, (1 - Real.exp (-y * z) - y) * z ^ (-(3 / 2 : ℝ)) := by
      simp only [CBIParams.branchingMechanism_def, P, neg_zero, zero_mul, add_zero, zero_add]
      have hsplit : ∫ z in Ioi 0, (1 - Real.exp (-y * z) - y * min 1 z) ∂μ =
          ∫ z in Ioi 1, (1 - Real.exp (-y * z) - y * min 1 z) ∂μ := by
        have hdecomp : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
        have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
          disjoint_left.mpr fun z (hz1 : z ∈ Ioc 0 1) (hz2 : z ∈ Ioi 1) ↦ not_lt_of_ge hz1.2 hz2
        have hint0 := P.integrableOn_branchingKernel hy0.le
        change IntegrableOn (fun z ↦ 1 - Real.exp (-y * z) - y * min 1 z) (Ioi 0) μ at hint0
        rw [hdecomp] at hint0 ⊢
        rw [setIntegral_union hd measurableSet_Ioi hint0.left_of_union hint0.right_of_union]
        have hnull : μ.restrict (Ioc 0 1) = 0 :=
          Measure.restrict_eq_zero.mpr (measure_mono_null Ioc_subset_Iic_self hμ_Iic_one)
        rw [show ∫ z in Ioc 0 1, (1 - Real.exp (-y * z) - y * min 1 z) ∂μ = 0 by
          rw [hnull, integral_zero_measure], zero_add]
      rw [hsplit]
      have hfin_ae : ∀ᵐ z ∂(volume.restrict (Ioi 1)), w z < ∞ :=
        ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
      change ∫ z, (1 - Real.exp (-y * z) - y * min 1 z) ∂(μ.restrict (Ioi 1)) = _
      have hμ_rest : μ.restrict (Ioi 1) = (volume.restrict (Ioi 1)).withDensity w := by
        ext s hs
        rw [Measure.restrict_apply hs, withDensity_apply _ (hs.inter measurableSet_Ioi),
          withDensity_apply _ hs]
        change ∫⁻ z, w z ∂((volume.restrict (Ioi 1)).restrict (s ∩ Ioi 1)) =
          ∫⁻ z, w z ∂((volume.restrict (Ioi 1)).restrict s)
        rw [Measure.restrict_restrict (hs.inter measurableSet_Ioi), Measure.restrict_restrict hs,
          inter_assoc, inter_self]
      rw [hμ_rest, integral_withDensity_eq_integral_toReal_smul hw_meas hfin_ae]
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      have hz0 : 0 < z := zero_lt_one.trans hz
      rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hz0.le _),
        min_eq_left (le_of_lt hz), mul_one, mul_comm]
    rw [hR_eq]
    have hlow_fn : IntegrableOn (fun z : ℝ ↦
        ((1 / 2 : ℝ) * (Ioi (2 / y)).indicator (fun _ ↦ (1 : ℝ)) z - y) *
          z ^ (-(3 / 2 : ℝ))) (Ioi 1) volume := by
      have hi1 : IntegrableOn (fun z : ℝ ↦
          (1 / 2 : ℝ) * (Ioi (2 / y)).indicator (fun _ ↦ (1 : ℝ)) z * z ^ (-(3 / 2 : ℝ)))
          (Ioi 1) volume := by
        refine (hint_32.const_mul (1 / 2)).mono'
          (((measurable_const.indicator measurableSet_Ioi).const_mul (1 / 2)).mul
            (measurable_id.pow_const _)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        have hz0 : 0 < z := zero_lt_one.trans hz
        by_cases hm : z ∈ Ioi (2 / y) <;>
          simp [hm, Real.norm_of_nonneg (Real.rpow_nonneg hz0.le _), Real.rpow_nonneg hz0.le]
      refine (hi1.sub (hint_32.const_mul y)).congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
      dsimp only [Pi.sub_apply]; ring
    have hupp_fn : IntegrableOn (fun z : ℝ ↦
        (1 - Real.exp (-y * z) - y) * z ^ (-(3 / 2 : ℝ))) (Ioi 1) volume := by
      refine (hint_32.const_mul (1 + y)).mono'
        (((continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).sub continuous_const).continuousOn.mul
          (continuousOn_id.rpow_const fun z (hz : z ∈ Ioi 1) ↦
            Or.inl (zero_lt_one.trans hz).ne') |>.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz0 : 0 < z := zero_lt_one.trans hz
      have h01 : 0 ≤ 1 - Real.exp (-y * z) ∧ 1 - Real.exp (-y * z) ≤ 1 :=
        ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)),
          by linarith [Real.exp_pos (-y * z)]⟩
      have habs : |1 - Real.exp (-y * z) - y| ≤ 1 + y := by
        rw [abs_le]; constructor <;> linarith [h01.1, h01.2]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hz0.le _)]
      nlinarith [Real.rpow_nonneg hz0.le (-(3 / 2 : ℝ))]
    have hmono := setIntegral_mono_on hlow_fn hupp_fn measurableSet_Ioi fun z hz ↦ by
      have hz0 : 0 < z := zero_lt_one.trans hz
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hz0.le _)
      by_cases hm : z ∈ Ioi (2 / y)
      · rw [indicator_of_mem hm, mul_one]
        have hyz : 2 < y * z := by linarith [(div_lt_iff₀ hy0).mp hm]
        have hexp2 : 3 ≤ Real.exp (y * z) := by linarith [Real.add_one_le_exp (y * z)]
        have hexp_neg : Real.exp (-y * z) ≤ 1 / 3 := by
          rw [show -y * z = -(y * z) by ring, Real.exp_neg,
            inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith
        linarith
      · rw [indicator_of_notMem hm, mul_zero]
        have hnn : 0 ≤ 1 - Real.exp (-y * z) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
        linarith
    have hlow_eval : ∫ z in Ioi 1,
        ((1 / 2 : ℝ) * (Ioi (2 / y)).indicator (fun _ ↦ (1 : ℝ)) z - y) *
          z ^ (-(3 / 2 : ℝ)) =
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * y ^ (1 / 2 : ℝ) - 2 * y := by
      have hrew : (fun z : ℝ ↦
          ((1 / 2 : ℝ) * (Ioi (2 / y)).indicator (fun _ ↦ (1 : ℝ)) z - y) *
            z ^ (-(3 / 2 : ℝ))) =
          fun z ↦ (1 / 2 : ℝ) * (Ioi (2 / y)).indicator (fun z ↦ z ^ (-(3 / 2 : ℝ))) z -
            y * z ^ (-(3 / 2 : ℝ)) := funext fun z ↦ by
        by_cases hm : z ∈ Ioi (2 / y)
        · simp [hm]; ring
        · simp [hm]
      have hind_int : IntegrableOn ((Ioi (2 / y)).indicator (fun z : ℝ ↦ z ^ (-(3 / 2 : ℝ))))
          (Ioi 1) volume := by
        change Integrable _ (volume.restrict (Ioi 1))
        rw [integrable_indicator_iff measurableSet_Ioi]
        change Integrable _ ((volume.restrict (Ioi 1)).restrict (Ioi (2 / y)))
        rw [Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_self_of_subset_left (Ioi_subset_Ioi h2y_gt1.le)]
        exact integrableOn_Ioi_rpow_of_lt (by norm_num) (div_pos zero_lt_two hy0)
      rw [hrew, integral_sub (hind_int.const_mul (1 / 2)) (hint_32.const_mul y),
        integral_const_mul, integral_const_mul,
        integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_self_of_subset_left (Ioi_subset_Ioi h2y_gt1.le),
        integral_Ioi_rpow_of_lt (by norm_num) (div_pos zero_lt_two hy0),
        integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
      have hpow_eq : (2 / y) ^ (-(3 / 2 : ℝ) + 1) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * y ^ (1 / 2 : ℝ) := by
        rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, div_eq_mul_inv,
          Real.mul_rpow zero_le_two (inv_nonneg.mpr hy0.le),
          Real.inv_rpow hy0.le, ← Real.rpow_neg hy0.le, neg_neg]
      rw [hpow_eq]
      norm_num
      ring
    rw [hlow_eval] at hmono
    have h2_half : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow,
        show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      refine (inv_le_inv₀ (by norm_num) (Real.sqrt_pos.mpr zero_lt_two)).mpr ?_
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hy_sqrt_lt : y ^ (1 / 2 : ℝ) < 1 / 8 := by
      rw [show (1 / 8 : ℝ) = (1 / 64 : ℝ) ^ (1 / 2 : ℝ) by
        rw [show (1 / 64 : ℝ) = (1 / 8 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num)]; norm_num]
      exact Real.rpow_lt_rpow hy0.le hyε (by norm_num)
    have hy_eq_sq : y = y ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hy0]; norm_num
    have hy_pos_rpow : 0 < y ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hy0 _
    nlinarith
  have hfin : ∫⁻ y in Ioo 0 ε, (ENNReal.ofReal (max 0 (P.branchingMechanism y)))⁻¹ < ∞ := by
    have hint_neg_half : IntegrableOn (fun y : ℝ ↦ 4 * y ^ (-(1 / 2 : ℝ))) (Ioo 0 ε) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hε).mpr (by norm_num)).const_mul 4
    refine (setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ?_).trans_lt
      hint_neg_half.hasFiniteIntegral
    have hpos_low : 0 < (1 / 4 : ℝ) * y ^ (1 / 2 : ℝ) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos hy.1 _)
    have hle_max : (1 / 4 : ℝ) * y ^ (1 / 2 : ℝ) ≤ max 0 (P.branchingMechanism y) :=
      (hR_lower y hy).trans (le_max_right _ _)
    have hinv_eq : ((1 / 4 : ℝ) * y ^ (1 / 2 : ℝ))⁻¹ = 4 * y ^ (-(1 / 2 : ℝ)) := by
      rw [mul_inv, show ((1 / 4 : ℝ))⁻¹ = 4 by norm_num, ← Real.rpow_neg hy.1.le]
    rw [Real.eNorm_eq_ofReal (mul_nonneg (by norm_num) (Real.rpow_nonneg hy.1.le _)),
      ← hinv_eq, ENNReal.ofReal_inv_of_pos hpos_low]
    exact ENNReal.inv_le_inv' (ENNReal.ofReal_le_ofReal hle_max)
  exact hfin.ne (hcons hε)

end ProbabilityTheory
