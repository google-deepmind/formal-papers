module

public import PaperLib.Probability.Gaussian.OrderStatSlepian

import PaperLib.Probability.Distributions.BivariateGaussian.Limits
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Quantitative Gaussian Comparison Inequalities for Order Statistics

This module establishes quantitative Gaussian comparison inequalities for the joint lower-tail
probabilities of row order statistics of Gaussian arrays with independent columns, proved under
standard Lean axioms by bivariate normal convolution identities and smooth Gaussian interpolation.

## Main declarations

* `ProbabilityTheory.orderStatComparisonConst`, `ProbabilityTheory.orderStatComparisonConst_def`,
  `ProbabilityTheory.orderStatComparisonConst_pos`: explicit positive comparison constant
  depending only on the number of columns `d`, rank `r`, and correlation bound `δ ∈ [0, 1)`.
* `ProbabilityTheory.orderStat_gaussian_comparison_le`,
  `ProbabilityTheory.orderStat_gaussian_comparison_le_of_hasGaussianLaw`: quantitative Gaussian
  comparison inequality bounding the difference in joint lower-tail probabilities of order
  statistics in terms of the columnwise covariance differences and bivariate upper-tail decay.

## References

* Zhijun Ning, Zhongquan Tan, *The asymptotic relation between the first crossing point and the
  last exit time of Gaussian order statistics sequences*, arXiv:2303.01088 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Matrix MatrixOrder NNReal Pointwise RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Univariate and Bivariate Gaussian Convolution Identities -/

section GaussianConvolution

private lemma gaussianPDFReal_zero_one_le_const (z : ℝ) :
    gaussianPDFReal 0 1 z ≤ (√(2 * π))⁻¹ := by
  rw [gaussianPDFReal_zero_one]
  have hexp : Real.exp (-(z ^ 2 / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg z]
  simpa using mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ (√(2 * π))⁻¹)

private lemma integral_one_sub_smoothInd_gaussianReal {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    ∫ p : ℝ, (1 - smoothInd ε u p) ∂(gaussianReal 0 1) =
      gaussianQ (u / √(1 + ε ^ 2)) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let s : ℝ := √(1 + ε ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  let A : Set (ℝ × ℝ) := {q : ℝ × ℝ | u < q.1 + ε * q.2}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_const (measurable_fst.add (measurable_const.mul measurable_snd))
  have hslice (p : ℝ) : 1 - smoothInd ε u p = ∫ w : ℝ, A.indicator 1 (p, w) ∂γ := by
    have hiff : ∀ w : ℝ, u < p + ε * w ↔ (u - p) / ε < w := fun w ↦ by
      rw [div_lt_iff₀ hε]; constructor <;> intro h <;> linarith
    have hind : (fun w : ℝ ↦ A.indicator (1 : ℝ × ℝ → ℝ) (p, w)) =
        (Ioi ((u - p) / ε)).indicator 1 := by
      ext w
      by_cases hw : u < p + ε * w
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem ((hiff w).mp hw)]; rfl
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt (hiff w).mpr hw)]
    rw [hind, integral_indicator_one measurableSet_Ioi,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
    have harg : (0 - (u - p) / ε) / √((1 : ℝ≥0) : ℝ) = -((u - p) / ε) := by simp
    rw [harg, cdf_gaussianReal_zero_one_neg, smoothInd_apply]
  have hA_int : Integrable (A.indicator (1 : ℝ × ℝ → ℝ)) (γ.prod γ) :=
    Integrable.of_bound (measurable_const.indicator hA_meas).aestronglyMeasurable 1
      (ae_of_all _ fun q ↦ (norm_indicator_le_norm_self (1 : ℝ × ℝ → ℝ) q).trans (by norm_num))
  have h1 : ∫ p : ℝ, (1 - smoothInd ε u p) ∂γ = (γ.prod γ).real A := by
    simp_rw [hslice]
    rw [← integral_prod _ hA_int, integral_indicator_one hA_meas]
  have hcomb : (γ.prod γ).map (fun q : ℝ × ℝ ↦ (1 / s) * q.1 + (ε / s) * q.2) = γ := by
    refine TauCeti.Probability.gaussianReal_map_linear_combination (1 / s) (ε / s) ?_
    field_simp [hs_pos.ne']; linarith [hs_sq]
  have hpre : A = (fun q : ℝ × ℝ ↦ (1 / s) * q.1 + (ε / s) * q.2) ⁻¹' Ioi (u / s) := by
    ext q
    change u < q.1 + ε * q.2 ↔ u / s < (1 / s) * q.1 + (ε / s) * q.2
    have hlhs : (1 / s) * q.1 + (ε / s) * q.2 = (q.1 + ε * q.2) / s := by ring
    rw [hlhs, div_lt_div_iff_of_pos_right hs_pos]
  rw [h1, hpre, Measure.real_def, ← Measure.map_apply (by fun_prop) measurableSet_Ioi, hcomb,
    ← Measure.real_def, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero,
    gaussianQ_eq_cdf_neg]
  simp [s]

private lemma map_add_noise_bivariateStdNormal {ρ ε : ℝ} (hρ : |ρ| ≤ 1) (hε : 0 < ε) :
    ((bivariateStdNormal ρ).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))).map
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ((q.1.1 + ε * q.2.1) / √(1 + ε ^ 2), (q.1.2 + ε * q.2.2) / √(1 + ε ^ 2))) =
      bivariateStdNormal (ρ / (1 + ε ^ 2)) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let s : ℝ := √(1 + ε ^ 2)
  let r : ℝ := √(1 - ρ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hr_sq : r ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by rw [← sq_abs]; nlinarith [abs_nonneg ρ])
  have h4 : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4)) 1).map
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ ((x 0, x 1), (x 2, x 3))) =
      (γ.prod γ).prod (γ.prod γ) := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
      Measure.map_map (by fun_prop) (by fun_prop)]
    let f4 : ((ℝ × ℝ) × (ℝ × ℝ)) → (Fin 4 → ℝ) := fun q i ↦
      match i with | 0 => q.1.1 | 1 => q.1.2 | 2 => q.2.1 | 3 => q.2.2
    let g4 : (Fin 4 → ℝ) → ((ℝ × ℝ) × (ℝ × ℝ)) := fun f ↦ ((f 0, f 1), (f 2, f 3))
    have hf4_meas : Measurable f4 :=
      measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> dsimp [f4] <;> fun_prop
    have hg4_meas : Measurable g4 := by dsimp [g4]; fun_prop
    have hEqPi : ((γ.prod γ).prod (γ.prod γ)).map f4 = Measure.pi (fun _ : Fin 4 ↦ γ) := by
      symm
      refine Measure.pi_eq fun t ht ↦ ?_
      rw [Measure.map_apply hf4_meas (MeasurableSet.univ_pi ht)]
      have hpre : f4 ⁻¹' Set.univ.pi t = (t 0 ×ˢ t 1) ×ˢ (t 2 ×ˢ t 3) := by
        ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, f4]
        constructor
        · intro h; exact ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩⟩
        · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ i; fin_cases i <;> assumption
      rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four]
      ring
    have hfun : ((fun x : EuclideanSpace ℝ (Fin 4) ↦ ((x 0, x 1), (x 2, x 3))) ∘ WithLp.toLp 2) =
        g4 := rfl
    have hpi0 : (Measure.pi fun i : Fin 4 ↦ gaussianReal ((0 : EuclideanSpace ℝ (Fin 4)) i) 1) =
        Measure.pi (fun _ : Fin 4 ↦ γ) := rfl
    rw [hfun, hpi0, ← hEqPi, Measure.map_map hg4_meas hf4_meas]
    have hgf : g4 ∘ f4 = id := by ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ <;> rfl
    rw [hgf, Measure.map_id]
  have hprod_map : (bivariateStdNormal ρ).prod (γ.prod γ) =
      ((γ.prod γ).prod (γ.prod γ)).map
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((q.1.1, ρ * q.1.1 + r * q.1.2), q.2)) := by
    rw [bivariateStdGaussian_eq_map_prod_gaussianReal hρ]
    have hmp := Measure.map_prod_map (γ.prod γ) (γ.prod γ)
      (f := fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + r * p.2)) (g := id) (by fun_prop) measurable_id
    have hpm : Prod.map (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + r * p.2)) (id : ℝ × ℝ → ℝ × ℝ) =
        fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((q.1.1, ρ * q.1.1 + r * q.1.2), q.2) := by
      ext ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> rfl
    simpa [Measure.map_id, hpm, γ, r] using hmp
  let L : Matrix (Fin 2) (Fin 4) ℝ := !![s⁻¹, 0, ε / s, 0; ρ / s, r / s, 0, ε / s]
  have hL_cov :
      L * (1 : Matrix (Fin 4) (Fin 4) ℝ) * L.transpose = corrMatrix (ρ / (1 + ε ^ 2)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, Matrix.mul_apply, Fin.sum_univ_four]
    · field_simp [hs_pos.ne']; linarith [hs_sq]
    · field_simp [hs_pos.ne']; rw [← hs_sq]; ring
    · field_simp [hs_pos.ne']; rw [← hs_sq]
    · field_simp [hs_pos.ne']; nlinarith [hr_sq, hs_sq]
  have h_aff :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4)) 1).map
          (fun x ↦ L.toEuclideanLin x + 0) =
        multivariateGaussian 0 (corrMatrix (ρ / (1 + ε ^ 2))) := by
    rw [TauCeti.Probability.map_affine_multivariateGaussian _ Matrix.PosSemidef.one L 0,
      hL_cov, map_zero, add_zero]
  rw [hprod_map, ← h4, bivariateStdNormal_def (ρ / (1 + ε ^ 2)), ← h_aff,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (fun f ↦ (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4)) 1).map f) ?_
  ext x
  · simp [L, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_four]; ring
  · simp [L, s, r, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_four]; ring

private lemma integral_one_sub_smoothInd_mul_bivariateStdNormal
    {ρ ε : ℝ} (hρ : |ρ| ≤ 1) (hε : 0 < ε) (u v : ℝ) :
    ∫ p : ℝ × ℝ, (1 - smoothInd ε u p.1) * (1 - smoothInd ε v p.2) ∂(bivariateStdNormal ρ) =
      (bivariateStdNormal (ρ / (1 + ε ^ 2))).real
        (Ioi (u / √(1 + ε ^ 2)) ×ˢ Ioi (v / √(1 + ε ^ 2))) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let μ : Measure (ℝ × ℝ) := bivariateStdNormal ρ
  let s : ℝ := √(1 + ε ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let A : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {q | u < q.1.1 + ε * q.2.1 ∧ v < q.1.2 + ε * q.2.2}
  have hA_meas : MeasurableSet A :=
    (measurableSet_lt measurable_const
      ((measurable_fst.comp measurable_fst).add
        (measurable_const.mul (measurable_fst.comp measurable_snd)))).inter
    (measurableSet_lt measurable_const
      ((measurable_snd.comp measurable_fst).add
        (measurable_const.mul (measurable_snd.comp measurable_snd))))
  have hslice (p : ℝ × ℝ) :
      (1 - smoothInd ε u p.1) * (1 - smoothInd ε v p.2) =
        ∫ w : ℝ × ℝ, A.indicator 1 (p, w) ∂(γ.prod γ) := by
    have hset1 : ∀ w₁ : ℝ, u < p.1 + ε * w₁ ↔ (u - p.1) / ε < w₁ := fun w₁ ↦ by
      rw [div_lt_iff₀ hε]; constructor <;> intro h <;> linarith
    have hset2 : ∀ w₂ : ℝ, v < p.2 + ε * w₂ ↔ (v - p.2) / ε < w₂ := fun w₂ ↦ by
      rw [div_lt_iff₀ hε]; constructor <;> intro h <;> linarith
    have hind : (fun w : ℝ × ℝ ↦ A.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (p, w)) =
        (Ioi ((u - p.1) / ε) ×ˢ Ioi ((v - p.2) / ε)).indicator 1 := by
      ext ⟨w₁, w₂⟩
      by_cases hw : u < p.1 + ε * w₁ ∧ v < p.2 + ε * w₂
      · have hw' : (w₁, w₂) ∈ Ioi ((u - p.1) / ε) ×ˢ Ioi ((v - p.2) / ε) :=
          ⟨(hset1 w₁).mp hw.1, (hset2 w₂).mp hw.2⟩
        rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw']; rfl
      · have hw' : (w₁, w₂) ∉ Ioi ((u - p.1) / ε) ×ˢ Ioi ((v - p.2) / ε) :=
          fun h ↦ hw ⟨(hset1 w₁).mpr h.1, (hset2 w₂).mpr h.2⟩
        rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
    rw [hind, integral_indicator_one (measurableSet_Ioi.prod measurableSet_Ioi),
      Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
    have h1' : (0 - (u - p.1) / ε) / √((1 : ℝ≥0) : ℝ) = -((u - p.1) / ε) := by simp
    have h2' : (0 - (v - p.2) / ε) / √((1 : ℝ≥0) : ℝ) = -((v - p.2) / ε) := by simp
    rw [h1', h2', cdf_gaussianReal_zero_one_neg, cdf_gaussianReal_zero_one_neg,
      smoothInd_apply, smoothInd_apply]
  have hA_int : Integrable (A.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)) (μ.prod (γ.prod γ)) :=
    Integrable.of_bound (measurable_const.indicator hA_meas).aestronglyMeasurable 1
      (ae_of_all _ fun q ↦
        (norm_indicator_le_norm_self (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) q).trans (by norm_num))
  have h1 : ∫ p : ℝ × ℝ, (1 - smoothInd ε u p.1) * (1 - smoothInd ε v p.2) ∂μ =
      (μ.prod (γ.prod γ)).real A := by
    simp_rw [hslice]
    rw [← integral_prod _ hA_int, integral_indicator_one hA_meas]
  let T : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ :=
    fun q ↦ ((q.1.1 + ε * q.2.1) / s, (q.1.2 + ε * q.2.2) / s)
  have hpre : A = T ⁻¹' (Ioi (u / s) ×ˢ Ioi (v / s)) := by
    ext q
    change (u < q.1.1 + ε * q.2.1 ∧ v < q.1.2 + ε * q.2.2) ↔
      (u / s < (q.1.1 + ε * q.2.1) / s ∧ v / s < (q.1.2 + ε * q.2.2) / s)
    simp only [div_lt_div_iff_of_pos_right hs_pos]
  rw [h1, hpre, Measure.real_def,
    ← Measure.map_apply (by fun_prop) (measurableSet_Ioi.prod measurableSet_Ioi),
    map_add_noise_bivariateStdNormal hρ hε, ← Measure.real_def]

private lemma gaussianPDFReal_eq_scaled (m : ℝ) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    gaussianPDFReal m (NNReal.mk (ε ^ 2) (sq_nonneg ε)) y =
      ε⁻¹ * gaussianPDFReal 0 1 ((y - m) / ε) := by
  have h1 : gaussianPDFReal m (NNReal.mk (ε ^ 2) (sq_nonneg ε)) y =
      (√(2 * π * (ε ^ 2 : ℝ)))⁻¹ * Real.exp (-((y - m) ^ 2 / (2 * (ε ^ 2 : ℝ)))) := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_mk, neg_div]
  rw [h1, gaussianPDFReal_zero_one]
  have hsq : √(2 * π * (ε ^ 2 : ℝ)) = √(2 * π) * ε := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]
  have hexp : -((y - m) ^ 2 / (2 * ε ^ 2)) = -(((y - m) / ε) ^ 2 / 2) := by
    field_simp [hε.ne']
  rw [hsq, hexp]
  ring

private lemma integral_density_mul_bivariateStdNormal
    {ρ ε : ℝ} (hρ : |ρ| < 1) (hε : 0 < ε) (u v : ℝ) :
    ∫ p : ℝ × ℝ, (ε⁻¹ * gaussianPDFReal 0 1 ((u - p.1) / ε)) *
        (ε⁻¹ * gaussianPDFReal 0 1 ((v - p.2) / ε)) ∂(bivariateStdNormal ρ) =
      (1 + ε ^ 2)⁻¹ *
        bivariateStdGaussianPDF (u / √(1 + ε ^ 2)) (v / √(1 + ε ^ 2)) (ρ / (1 + ε ^ 2)) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let μ : Measure (ℝ × ℝ) := bivariateStdNormal ρ
  let s : ℝ := √(1 + ε ^ 2)
  let ρ' : ℝ := ρ / (1 + ε ^ 2)
  let vε : ℝ≥0 := NNReal.mk (ε ^ 2) (sq_nonneg ε)
  have hvε : vε ≠ 0 := fun h ↦ hε.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hρ' : |ρ'| < 1 := by
    dsimp [ρ']
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + ε ^ 2),
      div_lt_one (by positivity : (0 : ℝ) < 1 + ε ^ 2)]
    nlinarith [sq_pos_of_pos hε]
  let φ : ℝ → ℝ → ℝ := fun a b ↦ ε⁻¹ * gaussianPDFReal 0 1 ((a - b) / ε)
  have hφ_nonneg (a b : ℝ) : 0 ≤ φ a b :=
    mul_nonneg (inv_pos.mpr hε).le (gaussianPDFReal_nonneg 0 1 _)
  have hφ_le (a b : ℝ) : φ a b ≤ ε⁻¹ * (√(2 * π))⁻¹ :=
    mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_one_le_const _) (inv_pos.mpr hε).le
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by
    rw [show gaussianPDFReal 0 1 = fun t ↦ (√(2 * π))⁻¹ * Real.exp (-(t ^ 2 / 2)) from
      funext gaussianPDFReal_zero_one]
    fun_prop
  let ψ₁ : ℝ × ℝ → ℝ := fun z ↦ ∫ p : ℝ × ℝ, φ z.1 p.1 * φ z.2 p.2 ∂μ
  let ψ₂ : ℝ × ℝ → ℝ := fun z ↦ (1 + ε ^ 2)⁻¹ * bivariateStdGaussianPDF (z.1 / s) (z.2 / s) ρ'
  let T : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun q ↦ (q.1.1 + ε * q.2.1, q.1.2 + ε * q.2.2)
  let P : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := μ.prod (γ.prod γ)
  have hψ₁_nonneg (z : ℝ × ℝ) : 0 ≤ ψ₁ z :=
    integral_nonneg fun p ↦ mul_nonneg (hφ_nonneg _ _) (hφ_nonneg _ _)
  have hψ₂_nonneg (z : ℝ × ℝ) : 0 ≤ ψ₂ z :=
    mul_nonneg (by positivity) (bivariateStdGaussianPDF_nonneg _ _ _)
  have hnorm_φ (z p : ℝ × ℝ) : ‖φ z.1 p.1 * φ z.2 p.2‖ ≤ (ε⁻¹ * (√(2 * π))⁻¹) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ_nonneg _ _) (hφ_nonneg _ _)), sq]
    exact mul_le_mul (hφ_le _ _) (hφ_le _ _) (hφ_nonneg _ _) (by positivity)
  have hψ₁_cont : Continuous ψ₁ :=
    continuous_of_dominated (bound := fun _ ↦ (ε⁻¹ * (√(2 * π))⁻¹) ^ 2)
      (fun z ↦ ((continuous_const.mul (hpdf_cont.comp (by fun_prop))).mul
        (continuous_const.mul (hpdf_cont.comp (by fun_prop)))).aestronglyMeasurable)
      (fun z ↦ ae_of_all _ (hnorm_φ z)) (integrable_const _)
      (ae_of_all _ fun p ↦ (continuous_const.mul (hpdf_cont.comp (by fun_prop))).mul
        (continuous_const.mul (hpdf_cont.comp (by fun_prop))))
  have hψ₂_cont : Continuous ψ₂ := by
    dsimp [ψ₂]; simp_rw [bivariateStdGaussianPDF_of_abs_lt_one hρ']; fun_prop
  have hside2 : P.map T = volume.withDensity (fun z ↦ ENNReal.ofReal (ψ₂ z)) := by
    have hT_comp : T = (fun z : ℝ × ℝ ↦ s • z) ∘
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((q.1.1 + ε * q.2.1) / s, (q.1.2 + ε * q.2.2) / s)) := by
      ext q <;> simp [T, mul_div_cancel₀ _ hs_pos.ne']
    rw [hT_comp, ← Measure.map_map (by fun_prop) (by fun_prop),
      map_add_noise_bivariateStdNormal hρ.le hε]
    have hvol1_smul : (volume : Measure ℝ).map (fun x : ℝ ↦ s * x) =
        ENNReal.ofReal s⁻¹ • (volume : Measure ℝ) := by
      refine Measure.ext fun A hA ↦ ?_
      rw [Measure.map_apply (by fun_prop) hA, smul_apply, smul_eq_mul]
      have hpre : (fun x : ℝ ↦ s * x) ⁻¹' A = s⁻¹ • A := by
        ext x; simp only [Set.mem_preimage, Set.mem_smul_set, smul_eq_mul]
        exact ⟨fun hx ↦ ⟨s * x, hx, inv_mul_cancel_left₀ hs_pos.ne' x⟩,
          fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, mul_inv_cancel_left₀ hs_pos.ne']; exact hy⟩
      rw [hpre, Measure.addHaar_smul (volume : Measure ℝ) s⁻¹ A]
      simp [abs_of_pos (inv_pos.mpr hs_pos)]
    have hvol_smul : (volume : Measure (ℝ × ℝ)).map (fun z : ℝ × ℝ ↦ s • z) =
        ENNReal.ofReal (1 + ε ^ 2)⁻¹ • (volume : Measure (ℝ × ℝ)) := by
      have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
      have hpm : (fun z : ℝ × ℝ ↦ s • z) = Prod.map (fun x : ℝ ↦ s * x) (fun x : ℝ ↦ s * x) := by
        ext ⟨_, _⟩ <;> rfl
      rw [hvol, hpm, ← Measure.map_prod_map volume volume (by fun_prop) (by fun_prop), hvol1_smul]
      refine Measure.ext fun A hA ↦ ?_
      rw [Measure.prod_apply hA, smul_apply, Measure.prod_apply hA, smul_eq_mul,
        lintegral_smul_measure, smul_eq_mul]
      have hsec : (fun x ↦ (ENNReal.ofReal s⁻¹ • (volume : Measure ℝ)) (Prod.mk x ⁻¹' A)) =
          fun x ↦ ENNReal.ofReal s⁻¹ * volume (Prod.mk x ⁻¹' A) := by
        ext x; rw [smul_apply, smul_eq_mul]
      rw [hsec, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_pos.mpr hs_pos).le, ← mul_inv, ← sq, hs_sq]
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply (by fun_prop) hA, bivariateStdGaussian_eq_withDensity hρ',
      withDensity_apply _ (hA.preimage (by fun_prop)), withDensity_apply _ hA,
      ← lintegral_indicator (hA.preimage (by fun_prop)), ← lintegral_indicator hA]
    have hfg : ((fun z : ℝ × ℝ ↦ s • z) ⁻¹' A).indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivariateStdGaussianPDF p.1 p.2 ρ')) =
        fun z : ℝ × ℝ ↦ A.indicator
          (fun y : ℝ × ℝ ↦ ENNReal.ofReal (bivariateStdGaussianPDF (y.1 / s) (y.2 / s) ρ'))
          (s • z) := by
      ext ⟨z₁, z₂⟩
      by_cases hz : s • (z₁, z₂) ∈ A
      · rw [Set.indicator_of_mem (show (z₁, z₂) ∈ _ from hz), Set.indicator_of_mem hz]
        simp [mul_div_cancel_left₀ _ hs_pos.ne']
      · rw [Set.indicator_of_notMem (show (z₁, z₂) ∉ _ from hz), Set.indicator_of_notMem hz]
    rw [hfg, ← lintegral_map (f := fun y : ℝ × ℝ ↦ A.indicator
        (fun y ↦ ENNReal.ofReal (bivariateStdGaussianPDF (y.1 / s) (y.2 / s) ρ')) y)
      ((Measurable.ennreal_ofReal (by
        have hc : Continuous (fun y : ℝ × ℝ ↦ bivariateStdGaussianPDF (y.1 / s) (y.2 / s) ρ') := by
          simp_rw [bivariateStdGaussianPDF_of_abs_lt_one hρ']; fun_prop
        exact hc.measurable)).indicator hA) (by fun_prop),
      hvol_smul, lintegral_smul_measure, smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ A
    · simp [hy, ψ₂, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (1 + ε ^ 2)⁻¹)]
    · simp [hy]
  have hside1 : P.map T = volume.withDensity (fun z ↦ ENNReal.ofReal (ψ₁ z)) := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply (by fun_prop) hA, withDensity_apply _ hA, ← lintegral_indicator hA,
      ← lintegral_indicator_one (hA.preimage (by fun_prop))]
    dsimp only [P]
    rw [lintegral_prod _ (measurable_one.indicator (hA.preimage (by fun_prop))).aemeasurable]
    have hinner (p : ℝ × ℝ) :
        ∫⁻ w : ℝ × ℝ, (T ⁻¹' A).indicator 1 (p, w) ∂(γ.prod γ) =
        ∫⁻ y : ℝ × ℝ, A.indicator (fun y ↦ ENNReal.ofReal (φ y.1 p.1 * φ y.2 p.2)) y ∂volume := by
      have hm (c : ℝ) : γ.map (fun w ↦ c + ε * w) = gaussianReal c vε := by
        convert TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 c ε using 2
        · simp
        · ext; simp [vε]
      have hmap_p : (γ.prod γ).map (fun w : ℝ × ℝ ↦ (p.1 + ε * w.1, p.2 + ε * w.2)) =
          (gaussianReal p.1 vε).prod (gaussianReal p.2 vε) := by
        rw [← hm p.1, ← hm p.2]
        exact (Measure.map_prod_map γ γ (f := fun w₁ ↦ p.1 + ε * w₁) (g := fun w₂ ↦ p.2 + ε * w₂)
          (by fun_prop) (by fun_prop)).symm
      have hlhs : (∫⁻ w : ℝ × ℝ, (T ⁻¹' A).indicator 1 (p, w) ∂(γ.prod γ)) =
          ((gaussianReal p.1 vε).prod (gaussianReal p.2 vε)) A := by
        rw [← hmap_p, Measure.map_apply (by fun_prop) hA,
          ← lintegral_indicator_one (hA.preimage (by fun_prop))]
        rfl
      rw [hlhs, ← lintegral_indicator_one hA,
        lintegral_prod _ (measurable_one.indicator hA).aemeasurable,
        gaussianReal_of_var_ne_zero p.1 hvε, gaussianReal_of_var_ne_zero p.2 hvε]
      have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
      have hφ_meas : Measurable (fun y : ℝ × ℝ ↦ ENNReal.ofReal (φ y.1 p.1 * φ y.2 p.2)) :=
        ((measurable_const.mul (hpdf_cont.measurable.comp (by fun_prop))).mul
          (measurable_const.mul (hpdf_cont.measurable.comp (by fun_prop)))).ennreal_ofReal
      rw [hvol, lintegral_prod _ (hφ_meas.indicator hA).aemeasurable,
        lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF _ _).aemeasurable
          (Measurable.lintegral_prod_right' (measurable_one.indicator hA)).aemeasurable]
      refine lintegral_congr fun y₁ ↦ ?_
      dsimp only [Pi.mul_apply]
      have hsec_meas : Measurable (fun y₂ : ℝ ↦ A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (y₁, y₂)) :=
        (measurable_one.indicator hA).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF _ _).aemeasurable
          hsec_meas.aemeasurable,
        ← lintegral_const_mul _ ((measurable_gaussianPDF p.2 vε).mul hsec_meas)]
      refine lintegral_congr fun y₂ ↦ ?_
      by_cases hy : (y₁, y₂) ∈ A
      · simp only [Set.indicator_of_mem hy, Pi.mul_apply, Pi.one_apply, mul_one, gaussianPDF, φ, vε,
          gaussianPDFReal_eq_scaled _ hε, ENNReal.ofReal_mul (hφ_nonneg _ _)]
      · simp [Set.indicator_of_notMem hy]
    simp_rw [hinner]
    have hmeas_swap : Measurable (Function.uncurry fun p y : ℝ × ℝ ↦ A.indicator
        (fun y : ℝ × ℝ ↦ ENNReal.ofReal (φ y.1 p.1 * φ y.2 p.2)) y) := by
      have hdens : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
          ENNReal.ofReal (φ q.2.1 q.1.1 * φ q.2.2 q.1.2)) :=
        ((measurable_const.mul (hpdf_cont.measurable.comp (by fun_prop))).mul
          (measurable_const.mul (hpdf_cont.measurable.comp (by fun_prop)))).ennreal_ofReal
      have heq : (Function.uncurry fun p y : ℝ × ℝ ↦ A.indicator
          (fun y : ℝ × ℝ ↦ ENNReal.ofReal (φ y.1 p.1 * φ y.2 p.2)) y) =
          (Prod.snd ⁻¹' A).indicator (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
            ENNReal.ofReal (φ q.2.1 q.1.1 * φ q.2.2 q.1.2)) := by
        ext ⟨p, y⟩; by_cases hy : y ∈ A <;> simp [hy]
      rw [heq]
      exact hdens.indicator (hA.preimage measurable_snd)
    rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ A
    · simp only [Set.indicator_of_mem hy]
      have hint : Integrable (fun p : ℝ × ℝ ↦ φ y.1 p.1 * φ y.2 p.2) μ :=
        Integrable.of_bound
          (((continuous_const.mul (hpdf_cont.comp (by fun_prop))).mul
            (continuous_const.mul (hpdf_cont.comp (by fun_prop)))).aestronglyMeasurable)
          ((ε⁻¹ * (√(2 * π))⁻¹) ^ 2) (ae_of_all _ (hnorm_φ y))
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun p ↦ mul_nonneg (hφ_nonneg _ _) (hφ_nonneg _ _))]
    · simp [Set.indicator_of_notMem hy]
  have hae_enn : (fun z ↦ ENNReal.ofReal (ψ₁ z)) =ᵐ[volume] fun z ↦ ENNReal.ofReal (ψ₂ z) :=
    (withDensity_eq_iff_of_sigmaFinite hψ₁_cont.measurable.ennreal_ofReal.aemeasurable
      hψ₂_cont.measurable.ennreal_ofReal.aemeasurable).mp (hside1.symm.trans hside2)
  have hae : ψ₁ =ᵐ[volume] ψ₂ := by
    filter_upwards [hae_enn] with z hz
    exact (ENNReal.ofReal_eq_ofReal_iff (hψ₁_nonneg z) (hψ₂_nonneg z)).mp hz
  exact congrFun ((Continuous.ae_eq_iff_eq (μ := volume) hψ₁_cont hψ₂_cont).mp hae) (u, v)

end GaussianConvolution

/-! ### 2. Quantitative Gaussian Comparison Inequality for Order Statistics -/

section Comparison

/-- Explicit positive constant in `orderStat_gaussian_comparison_le`, depending only on the number
of columns `d`, the order-statistic rank `r`, and the correlation upper bound `δ ∈ [0, 1)`. -/
def orderStatComparisonConst (d r : ℕ) (δ : ℝ) : ℝ :=
  (((d - 1).choose (r - 1) : ℝ) ^ 2) * (2 * π * √(1 - δ ^ 2))⁻¹ * (bivariateTailConst δ) ^ (r - 1)

/-- Definitional unfolding of `orderStatComparisonConst`. -/
theorem orderStatComparisonConst_def (d r : ℕ) (δ : ℝ) :
    orderStatComparisonConst d r δ =
      (((d - 1).choose (r - 1) : ℝ) ^ 2) * (2 * π * √(1 - δ ^ 2))⁻¹ *
        (bivariateTailConst δ) ^ (r - 1) := by rfl

/-- `orderStatComparisonConst d r δ` is strictly positive whenever `1 ≤ r ≤ d` and `0 ≤ δ < 1`. -/
theorem orderStatComparisonConst_pos {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    0 < orderStatComparisonConst d r δ := by
  rw [orderStatComparisonConst_def]
  have hch : 0 < ((d - 1).choose (r - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsq : 0 < 1 - δ ^ 2 := by nlinarith
  have hC : 0 < bivariateTailConst δ := bivariateTailConst_pos hδ0 hδ1
  positivity

private lemma bivariateStdGaussianPDF_le_exp_of_abs_le (x y : ℝ) {ρ σ δ : ℝ}
    (hδ1 : δ < 1) (hρσ : |ρ| ≤ σ) (hσδ : σ ≤ δ) :
    bivariateStdGaussianPDF x y ρ ≤
      (2 * π * √(1 - δ ^ 2))⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / (2 * (1 + σ))) := by
  have hρ_lt : |ρ| < 1 := lt_of_le_of_lt (hρσ.trans hσδ) hδ1
  have h1ρ : 0 < 1 - ρ ^ 2 := by rw [← sq_abs ρ]; nlinarith [abs_nonneg ρ]
  have h1δ : 0 < 1 - δ ^ 2 := by nlinarith [abs_nonneg ρ, hρσ.trans hσδ]
  have hle_sq : 1 - δ ^ 2 ≤ 1 - ρ ^ 2 := by
    rw [← sq_abs ρ]; nlinarith [abs_nonneg ρ, hρσ.trans hσδ]
  have hpref : (2 * π * √(1 - ρ ^ 2))⁻¹ ≤ (2 * π * √(1 - δ ^ 2))⁻¹ :=
    inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle_sq) (by positivity))
  rw [bivariateStdGaussianPDF_of_abs_lt_one hρ_lt]
  refine mul_le_mul hpref (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
  have h1p : 0 < 1 + |ρ| := by linarith [abs_nonneg ρ]
  have h1σ : 0 < 1 + σ := by linarith [abs_nonneg ρ]
  have hq1 : (x ^ 2 + y ^ 2) / (2 * (1 + |ρ|)) ≤
      (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hab : 2 * ρ * x * y ≤ |ρ| * (x ^ 2 + y ^ 2) := by
      have h1 : 2 * |x| * |y| ≤ x ^ 2 + y ^ 2 := by
        nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
      have h2 : ρ * (x * y) ≤ |ρ| * (|x| * |y|) :=
        (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul])
      nlinarith [abs_nonneg ρ]
    have hfac : 1 - ρ ^ 2 = (1 - |ρ|) * (1 + |ρ|) := by rw [← sq_abs ρ]; ring
    nlinarith [hfac, h1p]
  have hq2 : (x ^ 2 + y ^ 2) / (2 * (1 + σ)) ≤ (x ^ 2 + y ^ 2) / (2 * (1 + |ρ|)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  linarith [neg_div (2 * (1 - ρ ^ 2)) (x ^ 2 - 2 * ρ * x * y + y ^ 2),
    neg_div (2 * (1 + σ)) (x ^ 2 + y ^ 2)]

private lemma map_interp_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₀ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₀ : S₀.PosSemidef)
    {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    ((multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₀)).map
        (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ √h • p.1 + √(1 - h) • p.2) =
      multivariateGaussian 0 (h • S₁ + (1 - h) • S₀) := by
  have hSh : (h • S₁ + (1 - h) • S₀).PosSemidef :=
    (hS₁.smul hh.1).add (hS₀.smul (sub_nonneg.mpr hh.2))
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    charFun_multivariateGaussian hSh]
  have hsplit : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      Complex.exp (⟪√h • p.1 + √(1 - h) • p.2, t⟫ * Complex.I)) =
      fun p ↦ Complex.exp (⟪p.1, √h • t⟫ * Complex.I) *
        Complex.exp (⟪p.2, √(1 - h) • t⟫ * Complex.I) := by
    ext ⟨p₁, p₂⟩
    rw [← Complex.exp_add, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right]
    push_cast; ring_nf
  rw [hsplit, integral_prod_mul (fun p₁ ↦ Complex.exp (⟪p₁, √h • t⟫ * Complex.I))
      (fun p₂ ↦ Complex.exp (⟪p₂, √(1 - h) • t⟫ * Complex.I)),
    ← charFun_apply, ← charFun_apply,
    charFun_multivariateGaussian hS₁, charFun_multivariateGaussian hS₀, ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  have hq : (√h • t).ofLp ⬝ᵥ S₁ *ᵥ (√h • t).ofLp +
      (√(1 - h) • t).ofLp ⬝ᵥ S₀ *ᵥ (√(1 - h) • t).ofLp =
      t.ofLp ⬝ᵥ (h • S₁ + (1 - h) • S₀) *ᵥ t.ofLp := by
    simp [Matrix.mulVec_smul, Matrix.add_mulVec, dotProduct_add, dotProduct_smul,
      smul_dotProduct, Matrix.smul_mulVec, ← mul_assoc, Real.mul_self_sqrt hh.1,
      Real.mul_self_sqrt (sub_nonneg.mpr hh.2)]
  push_cast [← hq]; ring

private lemma integral_partial₂_smoothOrderStat_le {n d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {S : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ a, S a a = 1) (hindep : ∀ i j k l, k ≠ l → S (i, k) (j, l) = 0)
    {ε σ δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hσ0 : 0 ≤ σ) (hσδ : σ ≤ δ)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) {i j : Fin n} (hij : i ≠ j) (k : Fin d)
    (hSσ : ∀ l : Fin d, |S (i, l) (j, l)| ≤ σ) :
    ∫ x, partial₂ (smoothOrderStat d r ε u) (i, k) (j, k) (fun a ↦ x a)
        ∂(multivariateGaussian 0 S) ≤
      orderStatComparisonConst d r δ * (1 + ε ^ 2)⁻¹ *
        ((1 + ε ^ 2) / (u i * u j)) ^ (r - 1) *
        Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + ε ^ 2) * (1 + σ))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n × Fin d)) := multivariateGaussian 0 S
  let s : ℝ := √(1 + ε ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have h1ε : (1 : ℝ) ≤ 1 + ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hui : 0 < u i := hu i
  have huj : 0 < u j := hu j
  let φ : ℝ → ℝ → ℝ := fun a b ↦ ε⁻¹ * gaussianPDFReal 0 1 ((a - b) / ε)
  let q : ℝ → ℝ → ℝ := fun a b ↦ 1 - smoothInd ε a b
  have hφ_nn (a b : ℝ) : 0 ≤ φ a b := mul_nonneg (inv_pos.mpr hε).le (gaussianPDFReal_nonneg 0 1 _)
  have hφ_le (a b : ℝ) : φ a b ≤ ε⁻¹ * (√(2 * π))⁻¹ :=
    mul_le_mul_of_nonneg_left (gaussianPDFReal_zero_one_le_const _) (inv_pos.mpr hε).le
  have hq_mem (a b : ℝ) : q a b ∈ Icc (0 : ℝ) 1 := by
    have h := smoothInd_mem_Icc ε a b; exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by
    rw [show gaussianPDFReal 0 1 = fun t ↦ (√(2 * π))⁻¹ * Real.exp (-(t ^ 2 / 2)) from
      funext gaussianPDFReal_zero_one]; fun_prop
  have hq_cont (a : ℝ) : Continuous (q a) :=
    continuous_const.sub (contDiff_smoothInd ε a).continuous
  let Pset : Finset (Finset (Fin d)) := (Finset.univ.erase k).powersetCard (r - 1)
  let term (T₁ T₂ : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin n × Fin d)) : ℝ :=
    (φ (u i) (x (i, k)) * φ (u j) (x (j, k))) *
      (∏ l ∈ T₁, q (u i) (x (i, l))) * (∏ l ∈ T₂, q (u j) (x (j, l)))
  have hpt (x : EuclideanSpace ℝ (Fin n × Fin d)) :
      partial₂ (smoothOrderStat d r ε u) (i, k) (j, k) (fun a ↦ x a) ≤
        ∑ T₁ ∈ Pset, ∑ T₂ ∈ Pset, term T₁ T₂ x := by
    refine (partial₂_smoothOrderStat_le_sum hr₁ hrd ε u hij k (fun a ↦ x a)).trans_eq ?_
    simp_rw [Pset, term, φ, q]
    rw [mul_assoc (ε⁻¹ * gaussianPDFReal 0 1 ((u i - x (i, k)) / ε) *
        (ε⁻¹ * gaussianPDFReal 0 1 ((u j - x (j, k)) / ε))),
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T₂ _ ↦ by ring
  have hterm_int (T₁ T₂ : Finset (Fin d)) : Integrable (term T₁ T₂) μ := by
    have hcont : Continuous (term T₁ T₂) :=
      (((continuous_const.mul (hpdf_cont.comp (by fun_prop))).mul
        (continuous_const.mul (hpdf_cont.comp (by fun_prop)))).mul
        (continuous_finsetProd T₁ fun l _ ↦ (hq_cont (u i)).comp
          (PiLp.continuous_apply 2 _ (i, l)))).mul
        (continuous_finsetProd T₂ fun l _ ↦ (hq_cont (u j)).comp (PiLp.continuous_apply 2 _ (j, l)))
    refine Integrable.of_bound hcont.aestronglyMeasurable ((ε⁻¹ * (√(2 * π))⁻¹) ^ 2)
      (ae_of_all _ fun x ↦ ?_)
    have hp1 : ∏ l ∈ T₁, q (u i) (x (i, l)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ (hq_mem _ _).1) (fun _ _ ↦ (hq_mem _ _).2)
    have hp2 : ∏ l ∈ T₂, q (u j) (x (j, l)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ (hq_mem _ _).1) (fun _ _ ↦ (hq_mem _ _).2)
    have hnn : 0 ≤ term T₁ T₂ x := mul_nonneg (mul_nonneg (mul_nonneg (hφ_nn _ _) (hφ_nn _ _))
      (Finset.prod_nonneg fun _ _ ↦ (hq_mem _ _).1)) (Finset.prod_nonneg fun _ _ ↦ (hq_mem _ _).1)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (hφ_nn _ _) (hφ_nn _ _))
      (Finset.prod_nonneg fun _ _ ↦ (hq_mem _ _).1)) hp2).trans
      ((mul_le_of_le_one_right (mul_nonneg (hφ_nn _ _) (hφ_nn _ _)) hp1).trans
        (by rw [sq]; exact mul_le_mul (hφ_le _ _) (hφ_le _ _) (hφ_nn _ _) (by positivity)))
  have hLHS_int : Integrable (fun x : EuclideanSpace ℝ (Fin n × Fin d) ↦
      partial₂ (smoothOrderStat d r ε u) (i, k) (j, k) (fun a ↦ x a)) μ := by
    obtain ⟨M₂, hM₂⟩ := exists_bound_partial₂_smoothOrderStat hε u
    exact Integrable.of_bound
      ((continuous_partial₂_smoothOrderStat d r ε u (i, k) (j, k)).comp
        (continuous_pi fun a ↦ PiLp.continuous_apply 2 _ a)).aestronglyMeasurable
      M₂ (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hM₂ (i, k) (j, k) _)
  have hcol_indep : iIndepFun (fun (l : Fin d) (x : EuclideanSpace ℝ (Fin n × Fin d)) ↦
      (x (i, l), x (j, l))) μ := by
    let idx : Fin 2 → Fin n := ![i, j]
    let L : EuclideanSpace ℝ (Fin n × Fin d) →L[ℝ] (Fin d → Fin 2 → ℝ) :=
      ContinuousLinearMap.pi fun l ↦ ContinuousLinearMap.pi fun b ↦ PiLp.proj 2 _ (idx b, l)
    have hgl : HasGaussianLaw (fun (x : EuclideanSpace ℝ (Fin n × Fin d)) (l : Fin d) (b : Fin 2) ↦
        x (idx b, l)) μ := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun L
    have hind2 := hgl.iIndepFun_of_covariance_eval fun l₁ l₂ hne b₁ b₂ ↦ by
      rw [covariance_eval_multivariateGaussian hS, hindep (idx b₁) (idx b₂) l₁ l₂ hne]
    exact hind2.comp (fun _ f ↦ (f 0, f 1)) (fun _ ↦ by fun_prop)
  have hpair_law (l : Fin d) :
      HasLaw (fun x : EuclideanSpace ℝ (Fin n × Fin d) ↦ (x (i, l), x (j, l)))
        (bivariateStdNormal (S (i, l) (j, l))) μ := by
    have hid : HasLaw (id : EuclideanSpace ℝ (Fin n × Fin d) → _) μ μ :=
      ⟨aemeasurable_id, Measure.map_id⟩
    simpa [hdiag] using hasLaw_standardized_pair_of_hasLaw_multivariateGaussian
      hid hS (i, l) (j, l) (by simp [hdiag]) (by simp [hdiag])
  have h1d_law (m : Fin n) (l : Fin d) :
      μ.map (fun x : EuclideanSpace ℝ (Fin n × Fin d) ↦ x (m, l)) = gaussianReal 0 1 := by
    simpa [hdiag (m, l)] using (measurePreserving_eval_multivariateGaussian (μ := 0) hS
      (i := (m, l))).map_eq
  let E : ℝ := Real.exp (-(u i ^ 2 + u j ^ 2) / (2 * (1 + ε ^ 2) * (1 + σ)))
  let B : ℝ := bivariateTailConst δ * ((1 + ε ^ 2) / (u i * u j)) * E
  have hC0 : 0 ≤ bivariateTailConst δ := (bivariateTailConst_pos hδ0 hδ1).le
  have hB0 : 0 ≤ B := by positivity
  have hE_eq : Real.exp (-((u i / s) ^ 2 + (u j / s) ^ 2) / (2 * (1 + σ))) = E := by
    dsimp [E]; congr 1
    have hsq : (u i / s) ^ 2 + (u j / s) ^ 2 = (u i ^ 2 + u j ^ 2) / (1 + ε ^ 2) := by
      rw [div_pow, div_pow, hs_sq, add_div]
    rw [hsq]; field_simp [(by positivity : (0 : ℝ) < 1 + ε ^ 2).ne', (by linarith : 1 + σ ≠ 0)]
  have hdiv_eq : ((u i / s) * (u j / s))⁻¹ = (1 + ε ^ 2) / (u i * u j) := by
    rw [div_mul_div_comm, ← sq, hs_sq, inv_div]
  have hB_bound (ρ : ℝ) (hρσ : |ρ| ≤ σ) :
      (bivariateStdNormal ρ).real (Ioi (u i / s) ×ˢ Ioi (u j / s)) ≤ B := by
    have h1 := bivariateStdNormal_Ioi_le_of_le (u i / s) (u j / s) hδ0 hδ1 (hρσ.trans hσδ)
      (div_pos hui hs_pos) (div_pos huj hs_pos)
    have h2 : Real.exp (-((u i / s) ^ 2 + (u j / s) ^ 2) / (2 * (1 + |ρ|))) ≤ E := by
      rw [← hE_eq]; refine Real.exp_le_exp.mpr ?_
      have hdiv : ((u i / s) ^ 2 + (u j / s) ^ 2) / (2 * (1 + σ)) ≤
          ((u i / s) ^ 2 + (u j / s) ^ 2) / (2 * (1 + |ρ|)) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith [abs_nonneg ρ]) (by linarith)
      linarith [neg_div (2 * (1 + |ρ|)) ((u i / s) ^ 2 + (u j / s) ^ 2),
        neg_div (2 * (1 + σ)) ((u i / s) ^ 2 + (u j / s) ^ 2)]
    calc (bivariateStdNormal ρ).real (Ioi (u i / s) ×ˢ Ioi (u j / s))
        ≤ bivariateTailConst δ / ((u i / s) * (u j / s)) *
            Real.exp (-((u i / s) ^ 2 + (u j / s) ^ 2) / (2 * (1 + |ρ|))) := h1
      _ ≤ bivariateTailConst δ / ((u i / s) * (u j / s)) * E :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = B := by dsimp [B]; rw [div_eq_mul_inv, hdiv_eq]
  have hQQ_le : gaussianQ (u i / s) * gaussianQ (u j / s) ≤ B := by
    have h0 := bivariateStdNormal_Ioi_sub_mul_eq_integral (u i / s) (u j / s)
      (by norm_num : |(0 : ℝ)| < 1)
    rw [intervalIntegral.integral_same, sub_eq_zero] at h0
    rw [← h0]; exact hB_bound 0 (by simpa using hσ0)
  have hterm_le (T₁ T₂ : Finset (Fin d)) (hT₁ : T₁ ∈ Pset) (hT₂ : T₂ ∈ Pset) :
      ∫ x, term T₁ T₂ x ∂μ ≤
        (1 + ε ^ 2)⁻¹ * (2 * π * √(1 - δ ^ 2))⁻¹ * E * B ^ (r - 1) := by
    have hT₁sub : T₁ ⊆ Finset.univ.erase k := (Finset.mem_powersetCard.mp hT₁).1
    have hT₂sub : T₂ ⊆ Finset.univ.erase k := (Finset.mem_powersetCard.mp hT₂).1
    have hT₁c : T₁.card = r - 1 := (Finset.mem_powersetCard.mp hT₁).2
    have hT₂c : T₂.card = r - 1 := (Finset.mem_powersetCard.mp hT₂).2
    let f : Fin d → ℝ × ℝ → ℝ := fun l p ↦
      if l = k then φ (u i) p.1 * φ (u j) p.2
      else (if l ∈ T₁ then q (u i) p.1 else 1) * (if l ∈ T₂ then q (u j) p.2 else 1)
    have hprod_eq (x : EuclideanSpace ℝ (Fin n × Fin d)) :
        term T₁ T₂ x = ∏ l : Fin d, f l (x (i, l), x (j, l)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      have hf_k : f k (x (i, k), x (j, k)) = φ (u i) (x (i, k)) * φ (u j) (x (j, k)) := by simp [f]
      have hf_ne : ∏ l ∈ Finset.univ.erase k, f l (x (i, l), x (j, l)) =
          (∏ l ∈ T₁, q (u i) (x (i, l))) * (∏ l ∈ T₂, q (u j) (x (j, l))) := by
        have hcon : ∏ l ∈ Finset.univ.erase k, f l (x (i, l), x (j, l)) =
            ∏ l ∈ Finset.univ.erase k,
              (if l ∈ T₁ then q (u i) (x (i, l)) else 1) *
                (if l ∈ T₂ then q (u j) (x (j, l)) else 1) :=
          Finset.prod_congr rfl fun l hl ↦ by simp only [f, Finset.ne_of_mem_erase hl, ite_false]
        rw [hcon, Finset.prod_mul_distrib,
          Finset.prod_ite_mem (Finset.univ.erase k) T₁,
          Finset.prod_ite_mem (Finset.univ.erase k) T₂,
          Finset.inter_eq_right.mpr hT₁sub, Finset.inter_eq_right.mpr hT₂sub]
      rw [hf_k, hf_ne]; dsimp [term]; ring
    have hf_cont (l : Fin d) : Continuous (f l) := by
      by_cases hlk : l = k
      · subst hlk; simp only [f, ite_true]
        exact (continuous_const.mul (hpdf_cont.comp (by fun_prop))).mul
          (continuous_const.mul (hpdf_cont.comp (by fun_prop)))
      · simp only [f, hlk, ite_false]
        by_cases h1 : l ∈ T₁ <;> by_cases h2 : l ∈ T₂ <;> simp only [h1, h2, ite_true, ite_false]
        · exact ((hq_cont (u i)).comp continuous_fst).mul ((hq_cont (u j)).comp continuous_snd)
        · exact ((hq_cont (u i)).comp continuous_fst).mul continuous_const
        · exact continuous_const.mul ((hq_cont (u j)).comp continuous_snd)
        · exact continuous_const
    simp_rw [hprod_eq]
    rw [hcol_indep.integral_fun_prod_comp (fun l ↦ (hpair_law l).aemeasurable)
      (fun l ↦ (hf_cont l).aestronglyMeasurable),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hk_int : ∫ x, f k (x (i, k), x (j, k)) ∂μ ≤
        (1 + ε ^ 2)⁻¹ * (2 * π * √(1 - δ ^ 2))⁻¹ * E := by
      have hmap : ∫ x, f k (x (i, k), x (j, k)) ∂μ =
          ∫ p : ℝ × ℝ, φ (u i) p.1 * φ (u j) p.2 ∂(bivariateStdNormal (S (i, k) (j, k))) := by
        have hfk : (fun p : ℝ × ℝ ↦ φ (u i) p.1 * φ (u j) p.2) = f k := by
          ext p; simp [f]
        rw [hfk, ← (hpair_law k).map_eq,
          integral_map (hpair_law k).aemeasurable (hf_cont k).aestronglyMeasurable]
      rw [hmap, integral_density_mul_bivariateStdNormal
        (lt_of_le_of_lt ((hSσ k).trans hσδ) hδ1) hε (u i) (u j)]
      have hρk' : |S (i, k) (j, k) / (1 + ε ^ 2)| ≤ σ := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + ε ^ 2)]
        exact (div_le_self (abs_nonneg _) h1ε).trans (hSσ k)
      have hpdf := bivariateStdGaussianPDF_le_exp_of_abs_le (u i / s) (u j / s) hδ1 hρk' hσδ
      rw [hE_eq] at hpdf
      linarith [mul_le_mul_of_nonneg_left hpdf (by positivity : (0 : ℝ) ≤ (1 + ε ^ 2)⁻¹)]
    have herase_le : ∏ l ∈ Finset.univ.erase k, ∫ x, f l (x (i, l), x (j, l)) ∂μ ≤ B ^ (r - 1) := by
      let A := T₁ ∩ T₂; let D₁ := T₁ \ T₂; let D₂ := T₂ \ T₁
      have hval (l : Fin d) (hl : l ∈ Finset.univ.erase k) :
          ∫ x, f l (x (i, l), x (j, l)) ∂μ =
            if l ∈ A then (bivariateStdNormal (S (i, l) (j, l) / (1 + ε ^ 2))).real
              (Ioi (u i / s) ×ˢ Ioi (u j / s))
            else if l ∈ D₁ then gaussianQ (u i / s)
            else if l ∈ D₂ then gaussianQ (u j / s) else 1 := by
        have hlk : l ≠ k := Finset.ne_of_mem_erase hl
        have hmap : ∫ x, f l (x (i, l), x (j, l)) ∂μ =
            ∫ p : ℝ × ℝ, f l p ∂(bivariateStdNormal (S (i, l) (j, l))) := by
          rw [← (hpair_law l).map_eq, integral_map (hpair_law l).aemeasurable
            (hf_cont l).aestronglyMeasurable]
        dsimp [A, D₁, D₂]; simp only [Finset.mem_inter, Finset.mem_sdiff]
        by_cases h1 : l ∈ T₁ <;> by_cases h2 : l ∈ T₂
        · simp only [h1, h2, and_self, ite_true]
          rw [hmap]; simp only [f, hlk, ite_false, h1, h2, ite_true]
          exact integral_one_sub_smoothInd_mul_bivariateStdNormal
            (((hSσ l).trans hσδ).trans hδ1.le) hε (u i) (u j)
        · simp only [h1, h2, and_false, not_false_eq_true, and_self, ite_true, ite_false]
          have h1d : ∫ x, f l (x (i, l), x (j, l)) ∂μ =
              ∫ p : ℝ, q (u i) p ∂(gaussianReal 0 1) := by
            have hev : Measurable (fun x : EuclideanSpace ℝ (Fin n × Fin d) ↦ x (i, l)) :=
              (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (i, l)).measurable
            rw [← h1d_law i l,
              integral_map (φ := fun x : EuclideanSpace ℝ (Fin n × Fin d) ↦ x (i, l))
                hev.aemeasurable ((hq_cont (u i)).aestronglyMeasurable)]
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            simp [f, hlk, h1, h2]
          rw [h1d, integral_one_sub_smoothInd_gaussianReal hε (u i)]
        · simp only [h1, h2, false_and, not_false_eq_true, and_self, ite_true, ite_false]
          have h1d : ∫ x, f l (x (i, l), x (j, l)) ∂μ =
              ∫ p : ℝ, q (u j) p ∂(gaussianReal 0 1) := by
            have hev : Measurable (fun x : EuclideanSpace ℝ (Fin n × Fin d) ↦ x (j, l)) :=
              (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (j, l)).measurable
            rw [← h1d_law j l,
              integral_map (φ := fun x : EuclideanSpace ℝ (Fin n × Fin d) ↦ x (j, l))
                hev.aemeasurable ((hq_cont (u j)).aestronglyMeasurable)]
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            simp [f, hlk, h1, h2]
          rw [h1d, integral_one_sub_smoothInd_gaussianReal hε (u j)]
        · simp [f, hlk, h1, h2]
      rw [Finset.prod_congr rfl hval]
      have hUsub : A ∪ (D₁ ∪ D₂) ⊆ Finset.univ.erase k :=
        Finset.union_subset (Finset.inter_subset_left.trans hT₁sub)
          (Finset.union_subset (Finset.sdiff_subset.trans hT₁sub)
            (Finset.sdiff_subset.trans hT₂sub))
      have hdA : Disjoint A (D₁ ∪ D₂) := by
        rw [Finset.disjoint_left]; intro l hl; simp [A, D₁, D₂] at hl ⊢; tauto
      have hdD : Disjoint D₁ D₂ := by
        rw [Finset.disjoint_left]; intro l hl; simp [D₁, D₂] at hl ⊢; tauto
      have hcard1 : A.card + D₁.card = r - 1 := by
        rw [← hT₁c, ← Finset.card_union_of_disjoint
          (by rw [Finset.disjoint_left]; intro l hl; simp [A, D₁] at hl ⊢; tauto)]
        congr 1; ext l
        simp only [A, D₁, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hcard2 : A.card + D₂.card = r - 1 := by
        rw [← hT₂c, ← Finset.card_union_of_disjoint
          (by rw [Finset.disjoint_left]; intro l hl; simp [A, D₂] at hl ⊢; tauto)]
        congr 1; ext l
        simp only [A, D₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.prod_subset hUsub (fun l _ hl ↦ by
        simp only [Finset.mem_union, not_or] at hl; simp [hl.1, hl.2.1, hl.2.2]),
        Finset.prod_union hdA, Finset.prod_union hdD]
      have hPA : ∏ l ∈ A, (if l ∈ A then (bivariateStdNormal (S (i, l) (j, l) / (1 + ε ^ 2))).real
          (Ioi (u i / s) ×ˢ Ioi (u j / s)) else if l ∈ D₁ then gaussianQ (u i / s)
          else if l ∈ D₂ then gaussianQ (u j / s) else 1) ≤ B ^ A.card := by
        calc _ = ∏ l ∈ A, (bivariateStdNormal (S (i, l) (j, l) / (1 + ε ^ 2))).real
                (Ioi (u i / s) ×ˢ Ioi (u j / s)) := Finset.prod_congr rfl fun l hl ↦ by simp [hl]
          _ ≤ ∏ _l ∈ A, B := Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun l _ ↦
              hB_bound _ (by
                rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + ε ^ 2)]
                exact (div_le_self (abs_nonneg _) h1ε).trans (hSσ l))
          _ = B ^ A.card := by simp
      have hPD1 : ∏ l ∈ D₁, (if l ∈ A then
          (bivariateStdNormal (S (i, l) (j, l) / (1 + ε ^ 2))).real
            (Ioi (u i / s) ×ˢ Ioi (u j / s))
          else if l ∈ D₁ then gaussianQ (u i / s)
          else if l ∈ D₂ then gaussianQ (u j / s) else 1) = gaussianQ (u i / s) ^ D₁.card := by
        have hcon : ∏ l ∈ D₁, (if l ∈ A then
            (bivariateStdNormal (S (i, l) (j, l) / (1 + ε ^ 2))).real
              (Ioi (u i / s) ×ˢ Ioi (u j / s))
            else if l ∈ D₁ then gaussianQ (u i / s)
            else if l ∈ D₂ then gaussianQ (u j / s) else 1) = ∏ _l ∈ D₁, gaussianQ (u i / s) :=
          Finset.prod_congr rfl fun l hl ↦ by
            have hna : l ∉ A := Finset.disjoint_right.mp hdA (Finset.mem_union_left _ hl)
            simp [hna, hl]
        rw [hcon, Finset.prod_const]
      have hPD2 : ∏ l ∈ D₂, (if l ∈ A then
          (bivariateStdNormal (S (i, l) (j, l) / (1 + ε ^ 2))).real
            (Ioi (u i / s) ×ˢ Ioi (u j / s))
          else if l ∈ D₁ then gaussianQ (u i / s)
          else if l ∈ D₂ then gaussianQ (u j / s) else 1) = gaussianQ (u j / s) ^ D₁.card := by
        have hcon : ∏ l ∈ D₂, (if l ∈ A then
            (bivariateStdNormal (S (i, l) (j, l) / (1 + ε ^ 2))).real
              (Ioi (u i / s) ×ˢ Ioi (u j / s))
            else if l ∈ D₁ then gaussianQ (u i / s)
            else if l ∈ D₂ then gaussianQ (u j / s) else 1) = ∏ _l ∈ D₂, gaussianQ (u j / s) :=
          Finset.prod_congr rfl fun l hl ↦ by
            have hna : l ∉ A := Finset.disjoint_right.mp hdA (Finset.mem_union_right _ hl)
            have hnd : l ∉ D₁ := Finset.disjoint_right.mp hdD hl
            simp [hna, hnd, hl]
        rw [hcon, Finset.prod_const, show D₂.card = D₁.card by omega]
      rw [hPD1, hPD2, ← mul_pow]
      have hQD : (gaussianQ (u i / s) * gaussianQ (u j / s)) ^ D₁.card ≤ B ^ D₁.card :=
        pow_le_pow_left₀ (mul_nonneg (gaussianQ_nonneg _) (gaussianQ_nonneg _)) hQQ_le _
      calc _ ≤ B ^ A.card * B ^ D₁.card :=
            mul_le_mul hPA hQD (pow_nonneg (mul_nonneg (gaussianQ_nonneg _) (gaussianQ_nonneg _)) _)
              (pow_nonneg hB0 _)
        _ = B ^ (r - 1) := by rw [← pow_add, hcard1]
    have herase_nn : 0 ≤ ∏ l ∈ Finset.univ.erase k, ∫ x, f l (x (i, l), x (j, l)) ∂μ :=
      Finset.prod_nonneg fun l hl ↦ integral_nonneg fun x ↦ by
        dsimp [f]; rw [ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hl h).elim]
        exact mul_nonneg (by split_ifs <;> [exact (hq_mem _ _).1; exact zero_le_one])
          (by split_ifs <;> [exact (hq_mem _ _).1; exact zero_le_one])
    exact mul_le_mul hk_int herase_le herase_nn
      (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (Real.exp_nonneg _))
  have hcardP : (Pset.card : ℝ) = ((d - 1).choose (r - 1) : ℝ) := by
    simp [Pset, Finset.card_powersetCard, Finset.card_erase_of_mem]
  have hE_pow : E * E ^ (r - 1) =
      Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + ε ^ 2) * (1 + σ))) := by
    rw [← pow_succ', show r - 1 + 1 = r by omega]
    dsimp [E]; rw [← exp_natCast_mul]; congr 1; ring
  calc ∫ x, partial₂ (smoothOrderStat d r ε u) (i, k) (j, k) (fun a ↦ x a) ∂μ
      ≤ ∫ x, (∑ T₁ ∈ Pset, ∑ T₂ ∈ Pset, term T₁ T₂ x) ∂μ :=
        integral_mono hLHS_int (integrable_finsetSum _ fun _ _ ↦
          integrable_finsetSum _ fun _ _ ↦ hterm_int _ _) hpt
    _ = ∑ T₁ ∈ Pset, ∑ T₂ ∈ Pset, ∫ x, term T₁ T₂ x ∂μ := by
        rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ hterm_int _ _]
        exact Finset.sum_congr rfl fun _ _ ↦ integral_finsetSum _ fun _ _ ↦ hterm_int _ _
    _ ≤ ∑ _T₁ ∈ Pset, ∑ _T₂ ∈ Pset,
          (1 + ε ^ 2)⁻¹ * (2 * π * √(1 - δ ^ 2))⁻¹ * E * B ^ (r - 1) :=
        Finset.sum_le_sum fun T₁ hT₁ ↦ Finset.sum_le_sum fun T₂ hT₂ ↦ hterm_le T₁ T₂ hT₁ hT₂
    _ = orderStatComparisonConst d r δ * (1 + ε ^ 2)⁻¹ *
          ((1 + ε ^ 2) / (u i * u j)) ^ (r - 1) *
          Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + ε ^ 2) * (1 + σ))) := by
        simp only [Finset.sum_const, nsmul_eq_mul, hcardP]
        rw [orderStatComparisonConst_def, ← hE_pow]
        dsimp [B]; rw [mul_pow, mul_pow]; ring

/-- **Quantitative Gaussian comparison inequality for order statistics**: if `S₁, S₀` are positive
semidefinite covariance matrices on `Fin n × Fin d` with unit diagonals and independent columns,
`σ i j ∈ [0, δ]` dominates `max |S₀ (i, k) (j, k)| |S₁ (i, k) (j, k)|` for all `i < j` and `k`
with `0 ≤ δ < 1`, and `u : Fin n → ℝ` has strictly positive entries, then the difference between
the joint lower-tail probabilities of the `r`-th largest row order statistics is bounded by
`orderStatComparisonConst d r δ` times the sum over columns `k` and pairs `i < j` of the
covariance differences weighted by `(u i * u j) ^ (-(r - 1)) * exp (-r (u i ^ 2 + u j ^ 2) /
(2 (1 + σ i j)))`. -/
theorem orderStat_gaussian_comparison_le {n d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {S₁ S₀ : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₀ : S₀.PosSemidef)
    (hdiag₁ : ∀ a, S₁ a a = 1) (hdiag₀ : ∀ a, S₀ a a = 1)
    (hindep₁ : ∀ i j k l, k ≠ l → S₁ (i, k) (j, l) = 0)
    (hindep₀ : ∀ i j k l, k ≠ l → S₀ (i, k) (j, l) = 0)
    {σ : Fin n → Fin n → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hσ : ∀ i j : Fin n, i < j → ∀ k : Fin d, max |S₀ (i, k) (j, k)| |S₁ (i, k) (j, k)| ≤ σ i j)
    (hσδ : ∀ i j : Fin n, i < j → σ i j ≤ δ)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) :
    |(multivariateGaussian 0 S₁).real
        {x | ∀ i : Fin n, TauCeti.orderStatistic ⟨d - r, by omega⟩ (fun l ↦ x (i, l)) ≤ u i} -
      (multivariateGaussian 0 S₀).real
        {x | ∀ i : Fin n, TauCeti.orderStatistic ⟨d - r, by omega⟩ (fun l ↦ x (i, l)) ≤ u i}| ≤
      orderStatComparisonConst d r δ *
        ∑ k : Fin d, ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          |S₁ (i, k) (j, k) - S₀ (i, k) (j, k)| / (u i * u j) ^ (r - 1) *
            Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + σ i j))) := by
  let R : ℝ → ℝ := fun ε ↦
    orderStatComparisonConst d r δ * (1 + ε ^ 2)⁻¹ *
      ∑ k : Fin d, ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        |S₁ (i, k) (j, k) - S₀ (i, k) (j, k)| * ((1 + ε ^ 2) / (u i * u j)) ^ (r - 1) *
          Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + ε ^ 2) * (1 + σ i j)))
  have hle_eps : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |(∫ y, smoothOrderStat d r ε u (fun a ↦ y a) ∂(multivariateGaussian 0 S₁)) -
        (∫ z, smoothOrderStat d r ε u (fun a ↦ z a) ∂(multivariateGaussian 0 S₀))| ≤ R ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hdiff := gaussian_interpolation_sub_eq_integral hS₁ hS₀
      (contDiff_smoothOrderStat d r ε u)
      ⟨1, fun x ↦ by
        rw [abs_of_nonneg (smoothOrderStat_nonneg d r ε u x)]
        exact smoothOrderStat_le_one d r ε u x⟩
      ⟨ε⁻¹ * (√(2 * π))⁻¹, fun a x ↦ abs_partial₁_smoothOrderStat_le hr₁ hrd hε u a x⟩
      (exists_bound_partial₂_smoothOrderStat hε u)
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    let Φ : ℝ → ℝ := fun h ↦
      ∑ a : Fin n × Fin d, ∑ b : Fin n × Fin d, (S₁ a b - S₀ a b) *
        ∫ p : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin n × Fin d),
          partial₂ (smoothOrderStat d r ε u) a b (fun c ↦ √h * p.1 c + √(1 - h) * p.2 c)
          ∂((multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₀))
    have hΦ_le (h : ℝ) (hh : h ∈ Icc (0 : ℝ) 1) : |Φ h| ≤ 2 * R ε := by
      let Sh : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ := h • S₁ + (1 - h) • S₀
      have hSh : Sh.PosSemidef := (hS₁.smul hh.1).add (hS₀.smul (sub_nonneg.mpr hh.2))
      have hSh_diag (a : Fin n × Fin d) : Sh a a = 1 := by simp [Sh, hdiag₁ a, hdiag₀ a]
      have hSh_indep (i j : Fin n) (k l : Fin d) (hkl : k ≠ l) : Sh (i, k) (j, l) = 0 := by
        simp [Sh, hindep₁ i j k l hkl, hindep₀ i j k l hkl]
      have hSh_abs (i j : Fin n) (l : Fin d) :
          |Sh (i, l) (j, l)| ≤ max |S₀ (i, l) (j, l)| |S₁ (i, l) (j, l)| := by
        have h1 : |h * S₁ (i, l) (j, l) + (1 - h) * S₀ (i, l) (j, l)| ≤
            h * |S₁ (i, l) (j, l)| + (1 - h) * |S₀ (i, l) (j, l)| :=
          (abs_add_le _ _).trans (by
            rw [abs_mul, abs_mul, abs_of_nonneg hh.1, abs_of_nonneg (sub_nonneg.mpr hh.2)])
        have h2 : h * |S₁ (i, l) (j, l)| + (1 - h) * |S₀ (i, l) (j, l)| ≤
            (h + (1 - h)) * max |S₀ (i, l) (j, l)| |S₁ (i, l) (j, l)| := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hh.1)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hh.2))
        simpa [Sh] using h1.trans h2
      have hS₁_sym (a b : Fin n × Fin d) : S₁ b a = S₁ a b := by
        have := congrFun (congrFun hS₁.isHermitian a) b
        simpa [Matrix.conjTranspose_apply] using this
      have hS₀_sym (a b : Fin n × Fin d) : S₀ b a = S₀ a b := by
        have := congrFun (congrFun hS₀.isHermitian a) b
        simpa [Matrix.conjTranspose_apply] using this
      have hp2_cont (a b : Fin n × Fin d) :
          Continuous (fun x : EuclideanSpace ℝ (Fin n × Fin d) ↦
            partial₂ (smoothOrderStat d r ε u) a b (fun c ↦ x c)) :=
        (continuous_partial₂_smoothOrderStat d r ε u a b).comp
          (continuous_pi fun c ↦ PiLp.continuous_apply 2 _ c)
      have hpush (a b : Fin n × Fin d) :
          (∫ p : EuclideanSpace ℝ (Fin n × Fin d) × EuclideanSpace ℝ (Fin n × Fin d),
            partial₂ (smoothOrderStat d r ε u) a b (fun c ↦ √h * p.1 c + √(1 - h) * p.2 c)
            ∂((multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₀))) =
          ∫ x, partial₂ (smoothOrderStat d r ε u) a b (fun c ↦ x c)
            ∂(multivariateGaussian 0 Sh) := by
        rw [← map_interp_multivariateGaussian hS₁ hS₀ hh,
          integral_map (by fun_prop) (hp2_cont a b).aestronglyMeasurable]
        rfl
      let g : Fin d → Fin n → Fin n → ℝ := fun k i j ↦
        |S₁ (i, k) (j, k) - S₀ (i, k) (j, k)| *
          (orderStatComparisonConst d r δ * (1 + ε ^ 2)⁻¹ *
            ((1 + ε ^ 2) / (u i * u j)) ^ (r - 1) *
            Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + ε ^ 2) * (1 + σ i j))))
      have hterm_lt (k : Fin d) (i j : Fin n) (hij : i < j) :
          |(S₁ (i, k) (j, k) - S₀ (i, k) (j, k)) *
            ∫ x, partial₂ (smoothOrderStat d r ε u) (i, k) (j, k) (fun c ↦ x c)
              ∂(multivariateGaussian 0 Sh)| ≤ g k i j := by
        rw [abs_mul, abs_of_nonneg (integral_nonneg fun p ↦
          partial₂_smoothOrderStat_ne_nonneg hr₁ hrd hε u hij.ne k k _)]
        have hσ0 : 0 ≤ σ i j := le_trans (le_trans (abs_nonneg _) (le_max_left _ _)) (hσ i j hij k)
        exact mul_le_mul_of_nonneg_left
          (integral_partial₂_smoothOrderStat_le hr₁ hrd hSh hSh_diag hSh_indep hε hδ0 hδ1 hσ0
            (hσδ i j hij) hu hij.ne k fun l ↦ (hSh_abs i j l).trans (hσ i j hij l)) (abs_nonneg _)
      have hterm_gt (k : Fin d) (i j : Fin n) (hji : j < i) :
          |(S₁ (i, k) (j, k) - S₀ (i, k) (j, k)) *
            ∫ x, partial₂ (smoothOrderStat d r ε u) (i, k) (j, k) (fun c ↦ x c)
              ∂(multivariateGaussian 0 Sh)| ≤ g k j i := by
        rw [abs_mul, abs_of_nonneg (integral_nonneg fun p ↦
          partial₂_smoothOrderStat_ne_nonneg hr₁ hrd hε u hji.ne' k k _),
          hS₁_sym (j, k) (i, k), hS₀_sym (j, k) (i, k)]
        have hσ0 : 0 ≤ σ j i := le_trans (le_trans (abs_nonneg _) (le_max_left _ _)) (hσ j i hji k)
        have hbd := integral_partial₂_smoothOrderStat_le hr₁ hrd hSh hSh_diag hSh_indep hε hδ0 hδ1
          hσ0 (hσδ j i hji) hu hji.ne' k fun l ↦ by
            have hsym := hSh_abs i j l
            rw [hS₁_sym (j, l) (i, l), hS₀_sym (j, l) (i, l)] at hsym
            exact hsym.trans (hσ j i hji l)
        exact mul_le_mul_of_nonneg_left (by simpa [mul_comm, add_comm] using hbd) (abs_nonneg _)
      have hΦ_eq : Φ h = ∑ a : Fin n × Fin d, ∑ b : Fin n × Fin d, (S₁ a b - S₀ a b) *
          ∫ x, partial₂ (smoothOrderStat d r ε u) a b (fun c ↦ x c) ∂(multivariateGaussian 0 Sh) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hpush a b]
      rw [hΦ_eq]
      calc |∑ a, ∑ b, (S₁ a b - S₀ a b) *
              ∫ x, partial₂ (smoothOrderStat d r ε u) a b (fun c ↦ x c)
                ∂(multivariateGaussian 0 Sh)|
          ≤ ∑ a, ∑ b, |(S₁ a b - S₀ a b) *
              ∫ x, partial₂ (smoothOrderStat d r ε u) a b (fun c ↦ x c)
                ∂(multivariateGaussian 0 Sh)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ k : Fin d, ∑ i : Fin n, ∑ j : Fin n,
              |(S₁ (i, k) (j, k) - S₀ (i, k) (j, k)) *
                ∫ x, partial₂ (smoothOrderStat d r ε u) (i, k) (j, k) (fun c ↦ x c)
                  ∂(multivariateGaussian 0 Sh)| := by
            rw [Fintype.sum_prod_type_right]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Fintype.sum_prod_type_right, Finset.sum_eq_single k]
            · intro l _ hlk; exact Finset.sum_eq_zero fun j _ ↦ by
                simp [hindep₁ i j k l hlk.symm, hindep₀ i j k l hlk.symm]
            · intro hk; exact (hk (Finset.mem_univ k)).elim
        _ ≤ ∑ k : Fin d, ((∑ i : Fin n, ∑ j : Fin n, if i < j then g k i j else 0) +
              (∑ i : Fin n, ∑ j : Fin n, if j < i then g k j i else 0)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rcases lt_trichotomy i j with hij | rfl | hji
            · simp only [hij, ite_true, not_lt_of_gt hij, ite_false, add_zero]
              exact hterm_lt k i j hij
            · simp [hdiag₁ (i, k), hdiag₀ (i, k)]
            · simp only [hji, ite_true, not_lt_of_gt hji, ite_false, zero_add]
              exact hterm_gt k i j hji
        _ = 2 * R ε := by
            have hswap (k : Fin d) : (∑ i : Fin n, ∑ j : Fin n, if j < i then g k j i else 0) =
                ∑ i : Fin n, ∑ j : Fin n, if i < j then g k i j else 0 := Finset.sum_comm
            simp_rw [hswap, ← two_mul, ← Finset.sum_filter, ← Finset.mul_sum]
            congr 1; dsimp only [R, g]; simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_le : |∫ h in (0 : ℝ)..1, Φ h| ≤ 2 * R ε := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := Φ) (C := 2 * R ε) fun h hh ↦ by
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hh
          rw [Real.norm_eq_abs]; exact hΦ_le h ⟨hh.1.le, hh.2⟩
      simpa [Real.norm_eq_abs] using h
    linarith
  have hR_tendsto : Tendsto R (𝓝[>] 0) (𝓝 (orderStatComparisonConst d r δ *
      ∑ k : Fin d, ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        |S₁ (i, k) (j, k) - S₀ (i, k) (j, k)| / (u i * u j) ^ (r - 1) *
          Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + σ i j))))) := by
    have hcont : Continuous R := by
      have h1ε : Continuous (fun ε : ℝ ↦ (1 + ε ^ 2)⁻¹) := by
        refine Continuous.inv₀ (by fun_prop) fun ε ↦ by positivity
      refine (continuous_const.mul h1ε).mul
        (continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun i _ ↦
          continuous_finsetSum _ fun j hj ↦ ?_)
      have hij : i < j := (Finset.mem_filter.mp hj).2
      have hσ0 : 0 ≤ σ i j := le_trans (le_trans (abs_nonneg _) (le_max_left _ _)) (hσ i j hij k)
      have hpow : Continuous (fun ε : ℝ ↦ ((1 + ε ^ 2) / (u i * u j)) ^ (r - 1)) := by fun_prop
      have hden : Continuous (fun ε : ℝ ↦ 2 * (1 + ε ^ 2) * (1 + σ i j)) := by fun_prop
      exact (continuous_const.mul hpow).mul
        (Real.continuous_exp.comp (continuous_const.div hden fun ε ↦ by positivity))
    have hR0 : R 0 = orderStatComparisonConst d r δ *
        ∑ k : Fin d, ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          |S₁ (i, k) (j, k) - S₀ (i, k) (j, k)| / (u i * u j) ^ (r - 1) *
            Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + σ i j))) := by
      dsimp only [R]
      simp only [sq, mul_zero, add_zero, inv_one, mul_one, div_eq_mul_inv, one_mul, inv_pow]
    rw [← hR0]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto
    (((tendsto_integral_smoothOrderStat hr₁ hrd hS₁ hdiag₁ u).sub
      (tendsto_integral_smoothOrderStat hr₁ hrd hS₀ hdiag₀ u)).abs)
    hR_tendsto hle_eps

/-- **Quantitative Gaussian comparison inequality for order statistics of Gaussian arrays**
`Y : Ω₁ → Fin n → Fin d → ℝ` and `Z : Ω₂ → Fin n → Fin d → ℝ` on arbitrary probability spaces. -/
theorem orderStat_gaussian_comparison_le_of_hasGaussianLaw
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {n d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {Y : Ω₁ → Fin n → Fin d → ℝ} {Z : Ω₂ → Fin n → Fin d → ℝ}
    (hY : HasGaussianLaw Y P₁) (hZ : HasGaussianLaw Z P₂)
    (hmeanY : ∀ i k, ∫ ω, Y ω i k ∂P₁ = 0) (hmeanZ : ∀ i k, ∫ ω, Z ω i k ∂P₂ = 0)
    (hvarY : ∀ i k, Var[fun ω ↦ Y ω i k; P₁] = 1) (hvarZ : ∀ i k, Var[fun ω ↦ Z ω i k; P₂] = 1)
    (hindepY : ∀ i j k l, k ≠ l → cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j l; P₁] = 0)
    (hindepZ : ∀ i j k l, k ≠ l → cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j l; P₂] = 0)
    {σ : Fin n → Fin n → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hσ : ∀ i j : Fin n, i < j → ∀ k : Fin d,
      max |cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j k; P₂]|
        |cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j k; P₁]| ≤ σ i j)
    (hσδ : ∀ i j : Fin n, i < j → σ i j ≤ δ)
    {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) :
    |P₁.real {ω | ∀ i : Fin n, TauCeti.orderStatistic ⟨d - r, by omega⟩ (Y ω i) ≤ u i} -
      P₂.real {ω | ∀ i : Fin n, TauCeti.orderStatistic ⟨d - r, by omega⟩ (Z ω i) ≤ u i}| ≤
      orderStatComparisonConst d r δ *
        ∑ k : Fin d, ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          |cov[fun ω ↦ Y ω i k, fun ω ↦ Y ω j k; P₁] -
            cov[fun ω ↦ Z ω i k, fun ω ↦ Z ω j k; P₂]| / (u i * u j) ^ (r - 1) *
            Real.exp (-(r : ℝ) * (u i ^ 2 + u j ^ 2) / (2 * (1 + σ i j))) := by
  obtain ⟨SY, hSY, hcovY, hvarY', hPY⟩ := array_hasLaw_orderStat hr₁ hrd hY hmeanY u
  obtain ⟨SZ, hSZ, hcovZ, hvarZ', hPZ⟩ := array_hasLaw_orderStat hr₁ hrd hZ hmeanZ u
  rw [hPY, hPZ]
  simpa [hcovY, hcovZ] using orderStat_gaussian_comparison_le hr₁ hrd hSY hSZ
    (fun ⟨i, k⟩ ↦ by rw [hvarY', hvarY]) (fun ⟨i, k⟩ ↦ by rw [hvarZ', hvarZ])
    (fun i j k l hkl ↦ by rw [hcovY]; exact hindepY i j k l hkl)
    (fun i j k l hkl ↦ by rw [hcovZ]; exact hindepZ i j k l hkl)
    hδ0 hδ1 (fun i j hij k ↦ by rw [hcovZ, hcovY]; exact hσ i j hij k) hσδ hu

end Comparison

end ProbabilityTheory
