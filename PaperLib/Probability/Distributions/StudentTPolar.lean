module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.BetaPrime.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.BetaPrime.Gamma
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.StudentT.Cdf
import TauCeti.Probability.Distributions.StudentT.ChiSquared

/-!
# Polar and Inversion Representations of Student's t-Distribution

This module develops stochastic representations and distributional identities for Student's
$t$-distribution on canonical `Mathlib` and `TauCeti` measure carriers, using standard Lean axioms:

- Gaussian/gamma ratio representation of Student's $t$ (`hasLaw_studentT_of_gaussian_gamma`);
- beta-prime law of $T^2 / a$ (`hasLaw_sq_div_of_hasLaw_studentT`) and its factorization as the
  product of independent $\mathrm{Beta}(1/2, 1/2)$ and $\mathrm{Beta}'(1, a/2)$ variables
  (`hasLaw_mul_of_beta_half_betaPrime`, `hasLaw_sin_pi_sq_mul_rpow_of_uniform`);
- Bailey's polar representation from two independent $\mathrm{Uniform}(0, 1)$ variables
  (`uniformMeasure_prod_map_bailey_polar`, `hasLaw_studentT_bailey_polar`);
- inverse-CDF uniform representations for $t_1$ / standard Cauchy
  (`hasLaw_studentT_one_of_uniform`, `hasLaw_cauchy_of_uniform`) and $t_2$
  (`cdf_studentTMeasure_two`, `hasLaw_studentT_two_of_uniform`).
-/

public section

noncomputable section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal NNReal

private lemma ae_mem_Ioo_uniformMeasure_zero_one :
    ∀ᵐ u ∂TauCeti.Probability.uniformMeasure 0 1, u ∈ Set.Ioo (0 : ℝ) 1 := by
  have hIoc := TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)
  have hne : ∀ᵐ u ∂TauCeti.Probability.uniformMeasure 0 1, u ≠ 1 := by
    rw [ae_iff]
    have hsub : {u : ℝ | ¬u ≠ 1} = ({1} : Set ℝ) := by ext u; simp
    rw [hsub, TauCeti.Probability.uniformMeasure_apply]
    simp
  filter_upwards [hIoc, hne] with u hu h1 using ⟨hu.1, lt_of_le_of_ne hu.2 h1⟩

private lemma measurable_sin_mul_sq (c : ℝ) : Measurable (fun u : ℝ ↦ Real.sin (c * u) ^ 2) :=
  ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).measurable

private lemma integral_rpow_half_one_sub_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ t in (0 : ℝ)..x, t ^ (1 / 2 - 1 : ℝ) * (1 - t) ^ (1 / 2 - 1 : ℝ) =
      2 * Real.arcsin (Real.sqrt x) := by
  let F : ℝ → ℝ := fun y ↦ 2 * Real.arcsin (Real.sqrt y)
  have hcont : ContinuousOn F (Set.Icc 0 x) :=
    ((Real.continuous_arcsin.comp Real.continuous_sqrt).const_mul 2).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo 0 x,
      HasDerivAt F (t ^ (1 / 2 - 1 : ℝ) * (1 - t) ^ (1 / 2 - 1 : ℝ)) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := lt_of_lt_of_le ht.2 hx1
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have harc := Real.hasDerivAt_arcsin (by linarith [Real.sqrt_nonneg t])
      (ne_of_lt ((Real.sqrt_lt' one_pos).mpr (by simpa using ht1)))
    have hcomp : HasDerivAt F
        (2 * (1 / Real.sqrt (1 - Real.sqrt t ^ 2) * (1 / (2 * Real.sqrt t)))) t :=
      (harc.comp t (Real.hasDerivAt_sqrt (ne_of_gt ht0))).const_mul 2
    convert hcomp using 1
    rw [Real.sq_sqrt ht0.le, show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg ht0.le, Real.rpow_neg h1t.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hst : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht0)
    have hs1t : Real.sqrt (1 - t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1t)
    field_simp
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (1 / 2 - 1 : ℝ) * (1 - t) ^ (1 / 2 - 1 : ℝ)) volume 0 x :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by norm_num) (by norm_num)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0 hcont hderiv hint
  simp only [F, Real.sqrt_zero, Real.arcsin_zero, mul_zero, sub_zero] at heq
  exact heq

private lemma beta_half_half : beta (1 / 2) (1 / 2) = Real.pi := by
  rw [← TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) (by norm_num),
    integral_rpow_half_one_sub_half zero_le_one le_rfl, Real.sqrt_one, Real.arcsin_one]
  ring

private lemma regularizedIncompleteBeta_half_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    TauCeti.regularizedIncompleteBeta (1 / 2) (1 / 2) x =
      2 / Real.pi * Real.arcsin (Real.sqrt x) := by
  rw [TauCeti.regularizedIncompleteBeta_def_of_mem_Icc (by norm_num) (by norm_num) ⟨hx0, hx1⟩,
    integral_rpow_half_one_sub_half hx0 hx1, beta_half_half]
  ring

private lemma map_sin_pi_sq_uniformMeasure :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun u : ℝ ↦ Real.sin (Real.pi * u) ^ 2) =
      betaMeasure (1 / 2) (1 / 2) := by
  let f : ℝ → ℝ := fun u ↦ Real.sin (Real.pi * u) ^ 2
  have hm : Measurable f := measurable_sin_mul_sq Real.pi
  have hprob : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 1).map f) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hbeta : IsProbabilityMeasure (betaMeasure (1 / 2) (1 / 2)) :=
    isProbabilityMeasureBeta (by norm_num) (by norm_num)
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [Measure.cdf_map _ _ hm.aemeasurable x,
    TauCeti.Probability.cdf_betaMeasure_eq (by norm_num) (by norm_num) x]
  by_cases hx0 : x ≤ 0
  · rw [TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos (by norm_num) (1 / 2) hx0,
      measureReal_eq_zero_iff]
    refine measure_mono_null (t := (Set.Ioo (0 : ℝ) 1)ᶜ) ?_
      (ae_iff.mp ae_mem_Ioo_uniformMeasure_zero_one)
    intro u hu hmem
    simp only [Set.mem_preimage, Set.mem_Iic, f] at hu
    have hsin : 0 < Real.sin (Real.pi * u) :=
      Real.sin_pos_of_mem_Ioo ⟨mul_pos Real.pi_pos hmem.1, by nlinarith [Real.pi_pos, hmem.2]⟩
    linarith [sq_pos_of_pos hsin]
  push Not at hx0
  by_cases hx1 : 1 ≤ x
  · rw [TauCeti.regularizedIncompleteBeta_eq_one_of_one_le (by norm_num) (by norm_num) hx1]
    have huniv : f ⁻¹' Set.Iic x = Set.univ := by
      ext u; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true, f]
      exact (Real.sin_sq_le_one (Real.pi * u)).trans hx1
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
  push Not at hx1
  rw [regularizedIncompleteBeta_half_half hx0.le hx1.le]
  let u0 : ℝ := Real.arcsin (Real.sqrt x) / Real.pi
  have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx1 : Real.sqrt x < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hx1)
  have hu0_pos : 0 < u0 := div_pos (Real.arcsin_pos.mpr hsx0) Real.pi_pos
  have hu0_half : u0 < 1 / 2 := by
    rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]
    linarith [Real.arcsin_lt_pi_div_two.mpr hsx1]
  have hu0_lt : u0 < 1 - u0 := by linarith
  have hset_ae :
      (f ⁻¹' Set.Iic x : Set ℝ) =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
        (Set.Ioc 0 u0 ∪ Set.Ico (1 - u0) 1 : Set ℝ) := by
    filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with u hu
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_Ioc, Set.mem_Ico, f]
    have hsin_pos : 0 < Real.sin (Real.pi * u) :=
      Real.sin_pos_of_mem_Ioo ⟨mul_pos Real.pi_pos hu.1, by nlinarith [Real.pi_pos, hu.2]⟩
    have hsq_iff : Real.sin (Real.pi * u) ^ 2 ≤ x ↔ Real.sin (Real.pi * u) ≤ Real.sqrt x := by
      nth_rw 1 [← Real.sq_sqrt hx0.le]
      rw [sq_le_sq, abs_of_pos hsin_pos, abs_of_pos hsx0]
    rw [hsq_iff]
    by_cases hu_half : u ≤ 1 / 2
    · have hmem1 : Real.pi * u ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu_half]⟩
      have hle_iff : Real.sin (Real.pi * u) ≤ Real.sqrt x ↔ u ≤ u0 := by
        nth_rw 1 [← Real.sin_arcsin (by linarith : -1 ≤ Real.sqrt x) hsx1.le]
        rw [Real.strictMonoOn_sin.le_iff_le hmem1 (Real.arcsin_mem_Icc _)]
        dsimp only [u0]
        exact (le_div_iff₀' Real.pi_pos).symm
      rw [hle_iff]
      exact ⟨fun h ↦ Or.inl ⟨hu.1, h⟩, fun h ↦ h.elim And.right fun h' ↦ by exfalso; linarith⟩
    · push Not at hu_half
      have hmem1 : Real.pi * (1 - u) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by nlinarith [Real.pi_pos, hu.2], by nlinarith [Real.pi_pos, hu_half]⟩
      have hle_iff : Real.sin (Real.pi * u) ≤ Real.sqrt x ↔ 1 - u0 ≤ u := by
        have hsin_symm : Real.sin (Real.pi * u) = Real.sin (Real.pi * (1 - u)) := by
          rw [mul_sub, mul_one, Real.sin_pi_sub]
        rw [hsin_symm]
        nth_rw 1 [← Real.sin_arcsin (by linarith : -1 ≤ Real.sqrt x) hsx1.le]
        rw [Real.strictMonoOn_sin.le_iff_le hmem1 (Real.arcsin_mem_Icc _)]
        dsimp only [u0]
        rw [← (le_div_iff₀' Real.pi_pos)]
        constructor <;> intro h <;> linarith
      rw [hle_iff]
      exact ⟨fun h ↦ Or.inr ⟨h, hu.2⟩, fun h ↦ h.elim (fun h' ↦ by exfalso; linarith) And.left⟩
  rw [measureReal_def, measure_congr hset_ae]
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) u0) (Set.Ico (1 - u0) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  rw [measure_union hdisj measurableSet_Ico]
  have hm1 : TauCeti.Probability.uniformMeasure 0 1 (Set.Ioc 0 u0) = ENNReal.ofReal u0 := by
    rw [TauCeti.Probability.uniformMeasure_apply,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right (by linarith)), Real.volume_Ioc]
    simp
  have hm2 : TauCeti.Probability.uniformMeasure 0 1 (Set.Ico (1 - u0) 1) = ENNReal.ofReal u0 := by
    have hsub : Set.Ico (1 - u0) 1 ⊆ Set.Ioc 0 1 := fun z hz ↦ ⟨by linarith [hz.1], hz.2.le⟩
    rw [TauCeti.Probability.uniformMeasure_apply, Set.inter_eq_left.mpr hsub, Real.volume_Ico]
    simp [sub_sub_cancel]
  rw [hm1, hm2, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hu0_pos.le]
  simp only [u0]; ring

private lemma map_sin_two_pi_sq_uniformMeasure :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun u : ℝ ↦ Real.sin (2 * Real.pi * u) ^ 2) =
      betaMeasure (1 / 2) (1 / 2) := by
  let h1 : ℝ → ℝ := fun u ↦ Real.sin (Real.pi * u) ^ 2
  let h2 : ℝ → ℝ := fun u ↦ Real.sin (2 * Real.pi * u) ^ 2
  have hm2 : Measurable h2 := measurable_sin_mul_sq (2 * Real.pi)
  have hunif_split : TauCeti.Probability.uniformMeasure (0 : ℝ) 1 =
      (2⁻¹ : ℝ≥0∞) • TauCeti.Probability.uniformMeasure 0 (1 / 2) +
        (2⁻¹ : ℝ≥0∞) • TauCeti.Probability.uniformMeasure (1 / 2) 1 := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, TauCeti.Probability.uniformMeasure_eq_smul,
      TauCeti.Probability.uniformMeasure_eq_smul]
    have hc0 : (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ = 1 := by simp
    have hc1 : (ENNReal.ofReal ((1 / 2 : ℝ) - 0))⁻¹ = 2 := by
      rw [show (1 / 2 : ℝ) - 0 = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
        inv_inv]
      norm_num
    have hc2 : (ENNReal.ofReal ((1 : ℝ) - 1 / 2))⁻¹ = 2 := by
      rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
        inv_inv]
      norm_num
    rw [hc0, hc1, hc2, one_smul, smul_smul, smul_smul, ENNReal.inv_mul_cancel two_ne_zero
      ENNReal.ofNat_ne_top, one_smul, one_smul]
    have hunion : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 (1 / 2) ∪ Set.Ioc (1 / 2) 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioc (1 / 2) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    rw [hunion, Measure.restrict_union hdisj measurableSet_Ioc]
  rw [hunif_split, Measure.map_add _ _ hm2, Measure.map_smul _ hm2.aemeasurable,
    Measure.map_smul _ hm2.aemeasurable]
  have hleft : (TauCeti.Probability.uniformMeasure 0 (1 / 2)).map h2 =
      (TauCeti.Probability.uniformMeasure 0 1).map h1 := by
    rw [← TauCeti.Probability.map_uniformMeasure_affine (a := (0 : ℝ)) (b := 1 / 2) (by norm_num),
      Measure.map_map hm2 (by fun_prop)]
    congr 1; ext v; simp only [Function.comp_apply, h2, h1]; ring_nf
  have hright : (TauCeti.Probability.uniformMeasure (1 / 2) 1).map h2 =
      (TauCeti.Probability.uniformMeasure 0 1).map h1 := by
    rw [← TauCeti.Probability.map_uniformMeasure_affine (a := (1 / 2 : ℝ)) (b := 1) (by norm_num),
      Measure.map_map hm2 (by fun_prop)]
    congr 1; ext v; simp only [Function.comp_apply, h2, h1]
    have hpi : 2 * Real.pi * (1 / 2 + (1 - 1 / 2) * v) = Real.pi * v + Real.pi := by ring
    rw [hpi, Real.sin_add_pi, neg_sq]
  rw [hleft, hright, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
  exact map_sin_pi_sq_uniformMeasure

private lemma map_rpow_sub_one_uniformMeasure {a : ℝ} (ha : 0 < a) :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun u : ℝ ↦ u ^ (-(2 / a)) - 1) =
      TauCeti.Probability.betaPrimeMeasure 1 (a / 2) := by
  let f : ℝ → ℝ := fun u ↦ u ^ (-(2 / a)) - 1
  have hm : Measurable f := (measurable_id.pow_const _).sub measurable_const
  have hprob : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 1).map f) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hbp : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure 1 (a / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure zero_lt_one (half_pos ha)
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [Measure.cdf_map _ _ hm.aemeasurable x,
    TauCeti.Probability.cdf_betaPrimeMeasure_eq zero_lt_one (half_pos ha) x]
  by_cases hx : x ≤ 0
  · rw [ite_eq_left hx, measureReal_eq_zero_iff]
    refine measure_mono_null (t := (Set.Ioo (0 : ℝ) 1)ᶜ) ?_
      (ae_iff.mp ae_mem_Ioo_uniformMeasure_zero_one)
    intro u hu hmem
    simp only [Set.mem_preimage, Set.mem_Iic, f] at hu
    have hgt1 : 1 < u ^ (-(2 / a)) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hmem.1 hmem.2 (neg_lt_zero.mpr (div_pos two_pos ha))
    linarith
  push Not at hx
  rw [ite_eq_right hx.not_ge]
  have hden : 0 < 1 + x := by linarith
  have hx0 : 0 ≤ x / (1 + x) := div_nonneg hx.le hden.le
  have hx1 : x / (1 + x) ≤ 1 := (div_le_one hden).mpr (by linarith)
  rw [TauCeti.regularizedIncompleteBeta_one_left (half_pos ha) hx0 hx1]
  have hsub1 : 1 - x / (1 + x) = (1 + x)⁻¹ := by field_simp; ring
  rw [hsub1, Real.inv_rpow hden.le, ← Real.rpow_neg hden.le]
  let t0 : ℝ := (1 + x) ^ (-(a / 2))
  have ht0_pos : 0 < t0 := Real.rpow_pos_of_pos hden _
  have ht0_lt1 : t0 ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr (half_pos ha).le)
  have hset_ae :
      (f ⁻¹' Set.Iic x : Set ℝ) =ᵐ[TauCeti.Probability.uniformMeasure 0 1] Set.Ici t0 := by
    filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with u hu
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, f]
    have hneg : -(2 / a) < 0 := neg_lt_zero.mpr (div_pos two_pos ha)
    have hpow : t0 ^ (-(2 / a)) = 1 + x := by
      simp only [t0, ← Real.rpow_mul hden.le]
      have hexp : -(a / 2) * -(2 / a) = 1 := by field_simp
      rw [hexp, Real.rpow_one]
    constructor
    · intro hle; exact (Real.rpow_le_rpow_iff_of_neg hu.1 ht0_pos hneg).mp (by linarith)
    · intro hge
      have h1 := (Real.rpow_le_rpow_iff_of_neg hu.1 ht0_pos hneg).mpr hge; linarith
  rw [measureReal_def, measure_congr hset_ae,
    TauCeti.Probability.uniformMeasure_Ici zero_lt_one ht0_pos.le,
    ENNReal.toReal_ofReal (by linarith)]
  simp only [t0]; ring

/-- The ratio of an independent standard normal random variable to the square root of a scaled
$\mathrm{Gamma}(a/2, 1)$ random variable follows Student's $t$-distribution with $a$ degrees
of freedom. -/
theorem hasLaw_studentT_of_gaussian_gamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N G : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hNG : IndepFun N G P)
    (hN : HasLaw N (gaussianReal 0 1) P) (hG : HasLaw G (gammaMeasure (a / 2) 1) P) :
    HasLaw (fun ω ↦ N ω / Real.sqrt (G ω / (a / 2)))
      (TauCeti.Probability.studentTMeasure a) P := by
  have hmap : (gammaMeasure (a / 2) 1).map (2 * ·) = TauCeti.Probability.chiSquaredMeasure a := by
    rw [TauCeti.Probability.gammaMeasure_map_const_mul (by norm_num : (0 : ℝ) < 2),
      TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure ha]
  have hV : HasLaw (fun ω ↦ 2 * G ω) (TauCeti.Probability.chiSquaredMeasure a) P := by
    have h2 : HasLaw (2 * ·) (TauCeti.Probability.chiSquaredMeasure a)
        (gammaMeasure (a / 2) 1) := by
      rw [← hmap]; exact hasLaw_map (measurable_const_mul (2 : ℝ)).aemeasurable
    exact h2.fun_comp hG
  have hNV : IndepFun N (fun ω ↦ 2 * G ω) P :=
    hNG.comp measurable_id (measurable_const_mul (2 : ℝ))
  have ht := TauCeti.Probability.hasLaw_studentT_of_gaussian_chiSquared ha hNV hN hV
  convert ht using 2 with ω
  ring_nf

/-- If $T$ follows Student's $t$-distribution with $a > 0$ degrees of freedom, then $T^2 / a$
follows the beta-prime distribution $\mathrm{Beta}'(1/2, a/2)$. -/
theorem hasLaw_sq_div_of_hasLaw_studentT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hT : HasLaw T (TauCeti.Probability.studentTMeasure a) P) :
    HasLaw (fun ω ↦ T ω ^ 2 / a) (TauCeti.Probability.betaPrimeMeasure (1 / 2) (a / 2)) P := by
  have hsq : HasLaw (fun ω ↦ T ω ^ 2) (TauCeti.Probability.fisherSnedecorMeasure 1 a) P := by
    have hm : HasLaw (fun x : ℝ ↦ x ^ 2) (TauCeti.Probability.fisherSnedecorMeasure 1 a)
        (TauCeti.Probability.studentTMeasure a) := by
      rw [← TauCeti.Probability.studentTMeasure_map_sq a]
      exact hasLaw_map (measurable_id.pow_const 2).aemeasurable
    exact hm.fun_comp hT
  have hbp : TauCeti.Probability.betaPrimeMeasure (1 / 2) (a / 2) =
      (TauCeti.Probability.fisherSnedecorMeasure 1 a).map (fun y ↦ y / a) := by
    rw [TauCeti.Probability.betaPrimeMeasure_eq_map_fisherSnedecorMeasure]
    have h1 : (2 : ℝ) * (1 / 2) = 1 := by ring
    have h2 : (2 : ℝ) * (a / 2) = a := by ring
    rw [h1, h2]
    congr 1; ext y; field_simp
  rw [hbp]
  exact (hasLaw_map (measurable_div_const a).aemeasurable).fun_comp hsq

private lemma map_mul_beta_half_betaPrime {a : ℝ} (ha : 0 < a) :
    ((betaMeasure (1 / 2) (1 / 2)).prod (TauCeti.Probability.betaPrimeMeasure 1 (a / 2))).map
      (fun z : ℝ × ℝ ↦ z.1 * z.2) =
      TauCeti.Probability.betaPrimeMeasure (1 / 2) (a / 2) := by
  let g1 : Measure ℝ := gammaMeasure (1 / 2) 1
  let g2 : Measure ℝ := gammaMeasure (a / 2) 1
  have hg1 : IsProbabilityMeasure g1 := isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
  have hg2 : IsProbabilityMeasure g2 := isProbabilityMeasure_gammaMeasure (half_pos ha) zero_lt_one
  have h1 : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have hb : IsProbabilityMeasure (betaMeasure (1 / 2) (1 / 2)) :=
    isProbabilityMeasureBeta (by norm_num) (by norm_num)
  let μ : Measure ((ℝ × ℝ) × ℝ) := (g1.prod g1).prod g2
  let gba : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1 / (z.1 + z.2), z.1 + z.2)
  let gdiv : ℝ × ℝ → ℝ := fun z ↦ z.1 / z.2
  let gmul : ℝ × ℝ → ℝ := fun z ↦ z.1 * z.2
  have hgba : Measurable gba := by fun_prop
  have hgdiv : Measurable gdiv := by fun_prop
  have hgmul : Measurable gmul := by fun_prop
  let f1 : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := Prod.map gba id
  let f2 : ℝ × ℝ × ℝ → ℝ × ℝ := Prod.map id gdiv
  have hf1_m : Measurable f1 := hgba.prodMap measurable_id
  have hf2_m : Measurable f2 := measurable_id.prodMap hgdiv
  have hμ1 : μ.map f1 = ((betaMeasure (1 / 2) (1 / 2)).prod (gammaMeasure 1 1)).prod g2 := by
    rw [← Measure.map_prod_map _ _ hgba measurable_id, Measure.map_id]
    have hgb := TauCeti.Probability.map_div_add_prod_gammaMeasure
      (a := (1 / 2 : ℝ)) (b := 1 / 2) (r := 1) (by norm_num) (by norm_num) zero_lt_one
    norm_num at hgb
    rw [show (g1.prod g1).map gba = (betaMeasure (1 / 2) (1 / 2)).prod (gammaMeasure 1 1) from hgb]
  have hμ2 : (μ.map f1).map MeasurableEquiv.prodAssoc =
      (betaMeasure (1 / 2) (1 / 2)).prod ((gammaMeasure 1 1).prod g2) := by
    rw [hμ1]; exact Measure.prodAssoc_prod
  have hμ3 : ((μ.map f1).map MeasurableEquiv.prodAssoc).map f2 =
      (betaMeasure (1 / 2) (1 / 2)).prod (TauCeti.Probability.betaPrimeMeasure 1 (a / 2)) := by
    rw [hμ2, ← Measure.map_prod_map _ _ measurable_id hgdiv, Measure.map_id,
      TauCeti.Probability.map_div_gammaMeasure zero_lt_one (half_pos ha) zero_lt_one]
  have hmap_lhs : (((μ.map f1).map MeasurableEquiv.prodAssoc).map f2).map gmul =
      μ.map (fun z ↦ gmul (f2 (MeasurableEquiv.prodAssoc (f1 z)))) := by
    rw [Measure.map_map hgmul hf2_m,
      Measure.map_map (hgmul.comp hf2_m) MeasurableEquiv.prodAssoc.measurable,
      Measure.map_map ((hgmul.comp hf2_m).comp MeasurableEquiv.prodAssoc.measurable) hf1_m]
    rfl
  rw [← hμ3, hmap_lhs]
  have hae : ∀ᵐ z ∂μ, 0 < z.1.1 ∧ 0 < z.1.2 ∧ 0 < z.2 := by
    have a12 : ∀ᵐ z ∂μ, 0 < z.1.1 ∧ 0 < z.1.2 := by
      have hfst : Measure.map Prod.fst μ = g1.prod g1 := by simp [μ, Measure.map_fst_prod]
      have h12 : ∀ᵐ w ∂(g1.prod g1), 0 < w.1 ∧ 0 < w.2 := by
        have hfst1 : Measure.map Prod.fst (g1.prod g1) = g1 := by simp [Measure.map_fst_prod]
        have hsnd1 : Measure.map Prod.snd (g1.prod g1) = g1 := by simp [Measure.map_snd_prod]
        have a1 : ∀ᵐ w ∂(g1.prod g1), 0 < w.1 :=
          (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioi).mp
            (by rw [hfst1]; exact TauCeti.Probability.ae_pos_gammaMeasure _ _)
        have a2 : ∀ᵐ w ∂(g1.prod g1), 0 < w.2 :=
          (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioi).mp
            (by rw [hsnd1]; exact TauCeti.Probability.ae_pos_gammaMeasure _ _)
        filter_upwards [a1, a2] with w hw1 hw2 using ⟨hw1, hw2⟩
      exact (ae_map_iff measurable_fst.aemeasurable
        (measurableSet_Ioi.prod measurableSet_Ioi)).mp (by rw [hfst]; exact h12)
    have a3 : ∀ᵐ z ∂μ, 0 < z.2 := by
      have hsnd : Measure.map Prod.snd μ = g2 := by simp [μ, Measure.map_snd_prod]
      exact (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioi).mp
        (by rw [hsnd]; exact TauCeti.Probability.ae_pos_gammaMeasure _ _)
    filter_upwards [a12, a3] with z hz12 hz3 using ⟨hz12.1, hz12.2, hz3⟩
  have hmap_congr :
      μ.map (fun z ↦ gmul (f2 (MeasurableEquiv.prodAssoc (f1 z)))) =
        μ.map (fun z : (ℝ × ℝ) × ℝ ↦ gdiv (Prod.map Prod.fst id z)) := by
    refine Measure.map_congr ?_
    filter_upwards [hae] with z hz
    change (z.1.1 / (z.1.1 + z.1.2)) * ((z.1.1 + z.1.2) / z.2) = z.1.1 / z.2
    have hsum : z.1.1 + z.1.2 ≠ 0 := ne_of_gt (add_pos hz.1 hz.2.1)
    field_simp
  rw [hmap_congr, show (fun z : (ℝ × ℝ) × ℝ ↦ gdiv (Prod.map Prod.fst id z)) =
      gdiv ∘ Prod.map Prod.fst id from rfl,
    ← Measure.map_map hgdiv (measurable_fst.prodMap measurable_id)]
  have hproj : μ.map (Prod.map Prod.fst id) = g1.prod g2 := by
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id]; simp [Measure.map_fst_prod]
  rw [hproj]
  exact TauCeti.Probability.map_div_gammaMeasure (by norm_num) (half_pos ha) zero_lt_one

/-- The product of independent $\mathrm{Beta}(1/2, 1/2)$ and $\mathrm{Beta}'(1, a/2)$ random
variables follows $\mathrm{Beta}'(1/2, a/2)$. -/
theorem hasLaw_mul_of_beta_half_betaPrime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B H : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hBH : IndepFun B H P)
    (hB : HasLaw B (betaMeasure (1 / 2) (1 / 2)) P)
    (hH : HasLaw H (TauCeti.Probability.betaPrimeMeasure 1 (a / 2)) P) :
    HasLaw (fun ω ↦ B ω * H ω) (TauCeti.Probability.betaPrimeMeasure (1 / 2) (a / 2)) P := by
  have hb : IsProbabilityMeasure (betaMeasure (1 / 2) (1 / 2)) :=
    isProbabilityMeasureBeta (by norm_num) (by norm_num)
  have hbp : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure 1 (a / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure zero_lt_one (half_pos ha)
  have hP : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hprod : HasLaw (fun ω ↦ (B ω, H ω))
      ((betaMeasure (1 / 2) (1 / 2)).prod (TauCeti.Probability.betaPrimeMeasure 1 (a / 2))) P :=
    (indepFun_iff_hasLaw_prodMk_prod hB hH).mp hBH
  have hmul : HasLaw (fun z : ℝ × ℝ ↦ z.1 * z.2)
      (TauCeti.Probability.betaPrimeMeasure (1 / 2) (a / 2))
      ((betaMeasure (1 / 2) (1 / 2)).prod (TauCeti.Probability.betaPrimeMeasure 1 (a / 2))) := by
    rw [← map_mul_beta_half_betaPrime ha]
    exact hasLaw_map (measurable_fst.mul measurable_snd).aemeasurable
  exact hmul.fun_comp hprod

/-- If $U$ and $U'$ are independent $\mathrm{Uniform}(0, 1)$ random variables, then
$\sin^2(\pi U') (U^{-2/a} - 1)$ has the same law as $T^2 / a$ for $T \sim t_a$. -/
theorem hasLaw_sin_pi_sq_mul_rpow_of_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U U' : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hUU' : IndepFun U U' P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hU' : HasLaw U' (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ Real.sin (Real.pi * U' ω) ^ 2 * (U ω ^ (-(2 / a)) - 1))
      ((TauCeti.Probability.studentTMeasure a).map (fun x : ℝ ↦ x ^ 2 / a)) P := by
  let f1 : ℝ → ℝ := fun u ↦ Real.sin (Real.pi * u) ^ 2
  let f2 : ℝ → ℝ := fun u ↦ u ^ (-(2 / a)) - 1
  have hm1 : Measurable f1 := measurable_sin_mul_sq Real.pi
  have hm2 : Measurable f2 := (measurable_id.pow_const _).sub measurable_const
  have hB : HasLaw (fun ω ↦ f1 (U' ω)) (betaMeasure (1 / 2) (1 / 2)) P := by
    have hf1 : HasLaw f1 (betaMeasure (1 / 2) (1 / 2)) (TauCeti.Probability.uniformMeasure 0 1) :=
      by rw [← map_sin_pi_sq_uniformMeasure]; exact hasLaw_map hm1.aemeasurable
    exact hf1.fun_comp hU'
  have hH : HasLaw (fun ω ↦ f2 (U ω)) (TauCeti.Probability.betaPrimeMeasure 1 (a / 2)) P := by
    have hf2 : HasLaw f2 (TauCeti.Probability.betaPrimeMeasure 1 (a / 2))
        (TauCeti.Probability.uniformMeasure 0 1) := by
      rw [← map_rpow_sub_one_uniformMeasure ha]; exact hasLaw_map hm2.aemeasurable
    exact hf2.fun_comp hU
  have hBH : IndepFun (fun ω ↦ f1 (U' ω)) (fun ω ↦ f2 (U ω)) P := hUU'.symm.comp hm1 hm2
  have hbp : (TauCeti.Probability.studentTMeasure a).map (fun x : ℝ ↦ x ^ 2 / a) =
      TauCeti.Probability.betaPrimeMeasure (1 / 2) (a / 2) :=
    (hasLaw_sq_div_of_hasLaw_studentT ha HasLaw.id).map_eq
  rw [hbp]
  exact hasLaw_mul_of_beta_half_betaPrime ha hBH hB hH

private lemma uniformMeasure_zero_one_map_one_sub :
    (TauCeti.Probability.uniformMeasure (0 : ℝ) 1).map (fun x : ℝ ↦ 1 - x) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  have hm : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
  have hprob : IsProbabilityMeasure
      ((TauCeti.Probability.uniformMeasure (0 : ℝ) 1).map (fun x : ℝ ↦ 1 - x)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [Measure.cdf_map _ _ hm.aemeasurable x, TauCeti.Probability.cdf_uniformMeasure zero_lt_one x]
  by_cases hx0 : x ≤ 0
  · rw [ite_eq_left hx0, measureReal_eq_zero_iff]
    refine measure_mono_null (t := (Set.Ioo (0 : ℝ) 1)ᶜ) ?_
      (ae_iff.mp ae_mem_Ioo_uniformMeasure_zero_one)
    intro u hu hmem
    simp only [Set.mem_preimage, Set.mem_Iic] at hu
    linarith [hmem.2]
  push Not at hx0
  by_cases hx1 : 1 ≤ x
  · rw [ite_eq_right hx0.not_ge, ite_eq_left hx1]
    have huniv : (fun u : ℝ ↦ 1 - u) ⁻¹' Set.Iic x ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
        and_iff_right_iff_imp]; intro hu; linarith [hu.1]
    rw [measureReal_def, TauCeti.Probability.uniformMeasure_apply, huniv]; simp
  push Not at hx1
  rw [ite_eq_right hx0.not_ge, ite_eq_right hx1.not_ge]
  have hset : (fun u : ℝ ↦ 1 - u) ⁻¹' Set.Iic x = Set.Ici (1 - x) := by
    ext u; simp only [Set.mem_preimage, Set.mem_Iic,
      Set.mem_Ici]; constructor <;> intro h <;> linarith
  rw [hset, measureReal_def, TauCeti.Probability.uniformMeasure_Ici zero_lt_one (by linarith),
    ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma eq_studentTMeasure_of_isNegInvariant_of_map_sq_div {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [μ.IsNegInvariant] {a : ℝ} (ha : 0 < a)
    (hsq : μ.map (fun x : ℝ ↦ x ^ 2 / a) =
      TauCeti.Probability.betaPrimeMeasure (1 / 2) (a / 2)) :
    μ = TauCeti.Probability.studentTMeasure a := by
  let σ : Measure ℝ := TauCeti.Probability.studentTMeasure a
  have hσ : IsProbabilityMeasure σ := TauCeti.Probability.isProbabilityMeasure_studentTMeasure ha
  have hσ_sq : σ.map (fun x : ℝ ↦ x ^ 2 / a) =
      TauCeti.Probability.betaPrimeMeasure (1 / 2) (a / 2) :=
    (hasLaw_sq_div_of_hasLaw_studentT ha HasLaw.id).map_eq
  have hm_abs : Measurable (fun y : ℝ ↦ |y|) := continuous_abs.measurable
  have h_abs : μ.map (|·|) = σ.map (|·|) := by
    have hμa : IsProbabilityMeasure (μ.map (|·|)) :=
      (Measure.isProbabilityMeasure_map_iff hm_abs.aemeasurable).mpr inferInstance
    have hσa : IsProbabilityMeasure (σ.map (|·|)) :=
      (Measure.isProbabilityMeasure_map_iff hm_abs.aemeasurable).mpr inferInstance
    refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun y ↦ ?_)
    by_cases hy : y < 0
    · rw [Measure.cdf_map_abs_of_neg μ hy, Measure.cdf_map_abs_of_neg σ hy]
    push Not at hy
    rw [Measure.cdf_map _ _ hm_abs.aemeasurable y, Measure.cdf_map _ _ hm_abs.aemeasurable y]
    have hpre : (fun z : ℝ ↦ |z|) ⁻¹' Set.Iic y =
        (fun x : ℝ ↦ x ^ 2 / a) ⁻¹' Set.Iic (y ^ 2 / a) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic]
      rw [div_le_div_iff_of_pos_right ha, sq_le_sq, abs_of_nonneg hy]
    have hm_sq : Measurable (fun x : ℝ ↦ x ^ 2 / a) := (measurable_id.pow_const 2).div_const a
    rw [show (|·| : ℝ → ℝ) ⁻¹' Set.Iic y = (fun z : ℝ ↦ |z|) ⁻¹' Set.Iic y from rfl, hpre,
      ← Measure.cdf_map _ _ hm_sq.aemeasurable (y ^ 2 / a),
      ← Measure.cdf_map _ _ hm_sq.aemeasurable (y ^ 2 / a), hsq, hσ_sq]
  have hnull : ∀ x : ℝ, μ {x} = 0 := by
    intro x
    have hle1 : μ {x} ≤ μ ((fun y : ℝ ↦ |y|) ⁻¹' {|x|}) :=
      measure_mono (fun z hz ↦ by simp_all)
    have hle2 : μ ((fun y : ℝ ↦ |y|) ⁻¹' {|x|}) = (μ.map (|·|)) {|x|} :=
      (Measure.map_apply hm_abs (measurableSet_singleton _)).symm
    have hle3 : (σ.map (|·|)) {|x|} = σ ((fun y : ℝ ↦ |y|) ⁻¹' {|x|}) :=
      Measure.map_apply hm_abs (measurableSet_singleton _)
    have hσ0 : σ ((fun y : ℝ ↦ |y|) ⁻¹' {|x|}) = 0 := by
      refine TauCeti.Probability.studentTMeasure_absolutelyContinuous a ?_
      have hsub : (fun y : ℝ ↦ |y|) ⁻¹' {|x|} ⊆ {x} ∪ {-x} := by
        intro z hz
        simp only [Set.mem_preimage, Set.mem_singleton_iff, abs_eq_abs] at hz
        exact hz
      have hvol : volume ({x} ∪ ({-x} : Set ℝ)) = 0 :=
        le_antisymm ((measure_union_le _ _).trans (by simp)) bot_le
      exact measure_mono_null hsub hvol
    exact le_antisymm (hle1.trans_eq (hle2.trans (by rw [h_abs, hle3, hσ0]))) bot_le
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  by_cases hx : 0 ≤ x
  · have hm1 := Measure.cdf_map_abs_of_isNegInvariant μ hx
    have hm2 := Measure.cdf_map_abs_of_isNegInvariant σ hx
    rw [h_abs] at hm1; linarith
  push Not at hx
  have hx_pos : 0 ≤ -x := by linarith
  have hneg1 := Measure.cdf_neg_of_measure_singleton_eq_zero (μ := μ) (hnull (-x))
  have hσnull : σ {-x} = 0 :=
    TauCeti.Probability.studentTMeasure_absolutelyContinuous a (by simp)
  have hneg2 := Measure.cdf_neg_of_measure_singleton_eq_zero (μ := σ) hσnull
  have hpos_eq : cdf μ (-x) = cdf σ (-x) := by
    have hm1 := Measure.cdf_map_abs_of_isNegInvariant μ hx_pos
    have hm2 := Measure.cdf_map_abs_of_isNegInvariant σ hx_pos
    rw [h_abs] at hm1; linarith
  rw [← Measure.neg_eq_self μ, hneg1, hpos_eq, ← hneg2, Measure.neg_eq_self σ]

private lemma measurable_baileyPolar (a : ℝ) :
    Measurable (fun z : ℝ × ℝ ↦ Real.sqrt a * Real.sin (2 * Real.pi * z.2) *
      Real.sqrt (z.1 ^ (-(2 / a)) - 1)) :=
  (measurable_const.mul (Real.continuous_sin.measurable.comp
    (measurable_const.mul measurable_snd))).mul
    (Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const _).sub measurable_const))

/-- Bailey's polar representation of Student's $t_a$ measure as the pushforward of
$\mathrm{Uniform}(0, 1) \otimes \mathrm{Uniform}(0, 1)$ under
$(u, u') \mapsto \sqrt{a} \sin(2\pi u') \sqrt{u^{-2/a} - 1}$. -/
theorem uniformMeasure_prod_map_bailey_polar {a : ℝ} (ha : 0 < a) :
    ((TauCeti.Probability.uniformMeasure 0 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)).map
      (fun z : ℝ × ℝ ↦ Real.sqrt a * Real.sin (2 * Real.pi * z.2) *
        Real.sqrt (z.1 ^ (-(2 / a)) - 1)) = TauCeti.Probability.studentTMeasure a := by
  let g : ℝ × ℝ → ℝ := fun z ↦
    Real.sqrt a * Real.sin (2 * Real.pi * z.2) * Real.sqrt (z.1 ^ (-(2 / a)) - 1)
  have hm_g : Measurable g := measurable_baileyPolar a
  let μ0 : Measure (ℝ × ℝ) :=
    (TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)
  let μ : Measure ℝ := μ0.map g
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm_g.aemeasurable).mpr inferInstance
  have hneg : μ.IsNegInvariant := by
    constructor
    change μ.map (fun x ↦ -x) = μ
    let osub : ℝ → ℝ := fun u ↦ 1 - u
    have hosub : Measurable osub := measurable_const.sub measurable_id
    have hsw : μ0.map (Prod.map id osub) = μ0 := by
      rw [← Measure.map_prod_map _ _ measurable_id hosub, Measure.map_id,
        uniformMeasure_zero_one_map_one_sub]
    have hneg_eq : (fun x : ℝ ↦ -x) ∘ g = g ∘ Prod.map id osub := by
      ext z
      dsimp only [Function.comp_apply, Prod.map, id_eq, osub, g]
      have hsin : Real.sin (2 * Real.pi * (1 - z.2)) = -Real.sin (2 * Real.pi * z.2) := by
        have : 2 * Real.pi * (1 - z.2) = 2 * Real.pi - 2 * Real.pi * z.2 := by ring
        rw [this, Real.sin_two_pi_sub]
      rw [hsin]; ring
    calc
      μ.map (fun x ↦ -x) = μ0.map ((fun x : ℝ ↦ -x) ∘ g) := Measure.map_map measurable_neg hm_g
      _ = μ0.map (g ∘ Prod.map id osub) := by rw [hneg_eq]
      _ = (μ0.map (Prod.map id osub)).map g :=
        (Measure.map_map hm_g (measurable_id.prodMap hosub)).symm
      _ = μ := by rw [hsw]
  have hsq : μ.map (fun x : ℝ ↦ x ^ 2 / a) =
      TauCeti.Probability.betaPrimeMeasure (1 / 2) (a / 2) := by
    have hm_sq : Measurable (fun x : ℝ ↦ x ^ 2 / a) := (measurable_id.pow_const 2).div_const a
    rw [Measure.map_map hm_sq hm_g]
    have hae1 : ∀ᵐ z ∂μ0, z.1 ∈ Set.Ioo (0 : ℝ) 1 := by
      have hfst : Measure.map Prod.fst μ0 = TauCeti.Probability.uniformMeasure 0 1 := by
        simp [μ0, Measure.map_fst_prod]
      exact (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioo).mp
        (by rw [hfst]; exact ae_mem_Ioo_uniformMeasure_zero_one)
    have hcongr : μ0.map ((fun x : ℝ ↦ x ^ 2 / a) ∘ g) =
        μ0.map (fun z : ℝ × ℝ ↦ Real.sin (2 * Real.pi * z.2) ^ 2 * (z.1 ^ (-(2 / a)) - 1)) := by
      refine Measure.map_congr ?_
      filter_upwards [hae1] with z hz1
      simp only [Function.comp_apply, g]
      have hgt1 : 1 < z.1 ^ (-(2 / a)) :=
        Real.one_lt_rpow_of_pos_of_lt_one_of_neg hz1.1 hz1.2 (neg_lt_zero.mpr (div_pos two_pos ha))
      rw [mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt (by linarith)]
      field_simp
    rw [hcongr]
    let k : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
    let f1 : ℝ → ℝ := fun u ↦ Real.sin (2 * Real.pi * u) ^ 2
    let f2 : ℝ → ℝ := fun u ↦ u ^ (-(2 / a)) - 1
    let pmap : ℝ × ℝ → ℝ × ℝ := fun z ↦ (f1 z.2, f2 z.1)
    have hm_k : Measurable k := measurable_fst.mul measurable_snd
    have hm1 : Measurable f1 := measurable_sin_mul_sq (2 * Real.pi)
    have hm2 : Measurable f2 := (measurable_id.pow_const _).sub measurable_const
    have hm_pmap : Measurable pmap := (hm1.comp measurable_snd).prodMk (hm2.comp measurable_fst)
    have hpush : μ0.map pmap =
        (betaMeasure (1 / 2) (1 / 2)).prod (TauCeti.Probability.betaPrimeMeasure 1 (a / 2)) := by
      have hpmap_eq : pmap = Prod.map f1 f2 ∘ Prod.swap := by ext z <;> rfl
      rw [hpmap_eq, ← Measure.map_map (hm1.prodMap hm2) measurable_swap, Measure.prod_swap,
        ← Measure.map_prod_map _ _ hm1 hm2,
        map_sin_two_pi_sq_uniformMeasure, map_rpow_sub_one_uniformMeasure ha]
    have hcomp : (fun z : ℝ × ℝ ↦ Real.sin (2 * Real.pi * z.2) ^ 2 * (z.1 ^ (-(2 / a)) - 1)) =
        k ∘ pmap := rfl
    rw [hcomp, ← Measure.map_map hm_k hm_pmap, hpush]
    exact map_mul_beta_half_betaPrime ha
  exact eq_studentTMeasure_of_isNegInvariant_of_map_sq_div ha hsq

/-- For independent $\mathrm{Uniform}(0, 1)$ random variables $U, U'$ and $a > 0$,
$\sqrt{a} \sin(2\pi U') \sqrt{U^{-2/a} - 1}$ follows Student's $t_a$ distribution. -/
theorem hasLaw_studentT_bailey_polar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U U' : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hUU' : IndepFun U U' P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hU' : HasLaw U' (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ Real.sqrt a * Real.sin (2 * Real.pi * U' ω) *
      Real.sqrt (U ω ^ (-(2 / a)) - 1)) (TauCeti.Probability.studentTMeasure a) P := by
  have hP : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hprod : HasLaw (fun ω ↦ (U ω, U' ω))
      ((TauCeti.Probability.uniformMeasure 0 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hU hU').mp hUU'
  have hg : HasLaw (fun z : ℝ × ℝ ↦ Real.sqrt a * Real.sin (2 * Real.pi * z.2) *
        Real.sqrt (z.1 ^ (-(2 / a)) - 1)) (TauCeti.Probability.studentTMeasure a)
      ((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)) := by
    rw [← uniformMeasure_prod_map_bailey_polar ha]
    exact hasLaw_map (measurable_baileyPolar a).aemeasurable
  exact hg.fun_comp hprod

/-- If $U \sim \mathrm{Uniform}(0, 1)$, then $\tan(\pi (U - 1/2))$ follows the standard Cauchy
distribution $\mathrm{Cauchy}(0, 1)$. -/
theorem hasLaw_cauchy_of_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ Real.tan (Real.pi * (U ω - 1 / 2))) (cauchyMeasure 0 1) P := by
  let g : ℝ → ℝ := fun u ↦ Real.tan (Real.pi * (u - 1 / 2))
  have hm_tan : Measurable Real.tan := by
    have htan : Real.tan = fun x ↦ Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
    rw [htan]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  have hm : Measurable g := hm_tan.comp (measurable_const.mul (measurable_id.sub_const _))
  have hmap : (TauCeti.Probability.uniformMeasure 0 1).map g = cauchyMeasure 0 1 := by
    have hprob : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 1).map g) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
    rw [Measure.cdf_map _ _ hm.aemeasurable x,
      TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero x,
      sub_zero, NNReal.coe_one, div_one]
    let u0 : ℝ := 1 / 2 + Real.arctan x / Real.pi
    have harc := Real.arctan_mem_Ioo x
    have hu0_pos : 0 < u0 := by
      dsimp only [u0]
      have : -(1 / 2 : ℝ) < Real.arctan x / Real.pi := by
        rw [lt_div_iff₀ Real.pi_pos]; linarith [harc.1]
      linarith
    have hu0_lt1 : u0 < 1 := by
      dsimp only [u0]
      have : Real.arctan x / Real.pi < 1 / 2 := by
        rw [div_lt_iff₀ Real.pi_pos]; linarith [harc.2]
      linarith
    have hset_ae :
        (g ⁻¹' Set.Iic x : Set ℝ) =ᵐ[TauCeti.Probability.uniformMeasure 0 1] Set.Iic u0 := by
      filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with u hu
      simp only [Set.mem_preimage, Set.mem_Iic, g]
      have hmem : Real.pi * (u - 1 / 2) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu.2]⟩
      nth_rw 1 [← Real.tan_arctan x]
      rw [Real.strictMonoOn_tan.le_iff_le hmem harc]
      simp only [u0]
      constructor <;> intro h
      · have : u - 1 / 2 ≤ Real.arctan x / Real.pi := (le_div_iff₀' Real.pi_pos).mpr h; linarith
      · exact (le_div_iff₀' Real.pi_pos).mp (by linarith)
    rw [measureReal_def, measure_congr hset_ae, ← measureReal_def, ← cdf_eq_real,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one u0,
      ite_eq_right hu0_pos.not_ge, ite_eq_right hu0_lt1.not_ge]
    simp only [u0]; ring
  have hg : HasLaw g (cauchyMeasure 0 1) (TauCeti.Probability.uniformMeasure 0 1) := by
    rw [← hmap]; exact hasLaw_map hm.aemeasurable
  exact hg.fun_comp hU

/-- If $U \sim \mathrm{Uniform}(0, 1)$, then $\tan(\pi (U - 1/2))$ follows Student's $t_1$
distribution. -/
theorem hasLaw_studentT_one_of_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ Real.tan (Real.pi * (U ω - 1 / 2)))
      (TauCeti.Probability.studentTMeasure 1) P := by
  rw [TauCeti.Probability.studentTMeasure_one]
  exact hasLaw_cauchy_of_uniform hU

/-- Closed-form cumulative distribution function of Student's $t_2$ distribution:
$\mathrm{cdf}(t_2, x) = (1 + x / \sqrt{x^2 + 2}) / 2$. -/
theorem cdf_studentTMeasure_two (x : ℝ) :
    cdf (TauCeti.Probability.studentTMeasure 2) x = (1 + x / Real.sqrt (x ^ 2 + 2)) / 2 := by
  rw [TauCeti.Probability.cdf_studentTMeasure_eq (by norm_num : (0 : ℝ) < 2) x]
  have htwo_div : (2 : ℝ) / 2 = 1 := by norm_num
  have hden : 0 < 2 + x ^ 2 := by positivity
  have ht0 : 0 ≤ 2 / (2 + x ^ 2) := div_nonneg (by norm_num) hden.le
  have ht1 : 2 / (2 + x ^ 2) ≤ 1 := (div_le_one hden).mpr (by linarith [sq_nonneg x])
  rw [htwo_div, TauCeti.regularizedIncompleteBeta_one_left (by norm_num) ht0 ht1]
  have hsub : 1 - 2 / (2 + x ^ 2) = x ^ 2 / (x ^ 2 + 2) := by field_simp; ring
  have hrpow : (x ^ 2 / (x ^ 2 + 2)) ^ (1 / 2 : ℝ) = |x| / Real.sqrt (x ^ 2 + 2) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg x), Real.sqrt_sq_eq_abs]
  rw [hsub, hrpow]
  by_cases hx : x < 0
  · rw [ite_eq_left hx, abs_of_neg hx]; ring
  · push Not at hx; rw [ite_eq_right hx.not_gt, abs_of_nonneg hx]; ring

/-- If $U \sim \mathrm{Uniform}(0, 1)$, then $(2 U - 1) / \sqrt{2 U (1 - U)}$ follows Student's
$t_2$ distribution. -/
theorem hasLaw_studentT_two_of_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ (2 * U ω - 1) / Real.sqrt (2 * U ω * (1 - U ω)))
      (TauCeti.Probability.studentTMeasure 2) P := by
  let g : ℝ → ℝ := fun u ↦ (2 * u - 1) / Real.sqrt (2 * u * (1 - u))
  have hm : Measurable g :=
    ((measurable_const.mul measurable_id).sub_const 1).div
      (Real.continuous_sqrt.measurable.comp
        ((measurable_const.mul measurable_id).mul (measurable_const.sub measurable_id)))
  have hmap : (TauCeti.Probability.uniformMeasure 0 1).map g =
      TauCeti.Probability.studentTMeasure 2 := by
    have hprob : IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure 0 1).map g) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    have ht2 : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure 2) :=
      TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num)
    refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
    rw [Measure.cdf_map _ _ hm.aemeasurable x]
    have hmono := TauCeti.Probability.strictMono_cdf_studentTMeasure (by norm_num : (0 : ℝ) < 2)
    have hset_ae : (g ⁻¹' Set.Iic x : Set ℝ) =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
        Set.Iic (cdf (TauCeti.Probability.studentTMeasure 2) x) := by
      filter_upwards [ae_mem_Ioo_uniformMeasure_zero_one] with u hu
      simp only [Set.mem_preimage, Set.mem_Iic]
      rw [← hmono.le_iff_le]
      have hcdf_gu : cdf (TauCeti.Probability.studentTMeasure 2) (g u) = u := by
        rw [cdf_studentTMeasure_two]
        have hpos : 0 < 2 * u * (1 - u) := mul_pos (mul_pos two_pos hu.1) (sub_pos.mpr hu.2)
        have hu0 : u ≠ 0 := hu.1.ne'
        have hu1 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
        have hsq : g u ^ 2 + 2 = (2 * u * (1 - u))⁻¹ := by
          simp only [g]; rw [div_pow, Real.sq_sqrt hpos.le]; field_simp; ring
        rw [hsq, Real.sqrt_inv]
        simp only [g]
        have hs : Real.sqrt (2 * u * (1 - u)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
        field_simp; ring
      rw [hcdf_gu]
    rw [measureReal_def, measure_congr hset_ae, ← measureReal_def, ← cdf_eq_real,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
    have hc0 : 0 ≤ cdf (TauCeti.Probability.studentTMeasure 2) x := cdf_nonneg _ _
    have hc1 : cdf (TauCeti.Probability.studentTMeasure 2) x ≤ 1 := cdf_le_one _ _
    split_ifs with h0 h1
    · exact (le_antisymm h0 hc0).symm
    · exact (le_antisymm hc1 h1).symm
    · ring
  have hg : HasLaw g (TauCeti.Probability.studentTMeasure 2)
      (TauCeti.Probability.uniformMeasure 0 1) := by
    rw [← hmap]; exact hasLaw_map hm.aemeasurable
  exact hg.fun_comp hU

end ProbabilityTheory
