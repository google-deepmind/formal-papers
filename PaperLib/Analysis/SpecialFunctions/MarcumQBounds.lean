module

public import PaperLib.Analysis.SpecialFunctions.MarcumQ
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.NoncentralChi.Gaussian
import TauCeti.Probability.Distributions.NoncentralChi.PDF
import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf

/-!
# Exponential Bounds and Rician Integrals for the First-Order Marcum Q-Function

Classical Chernoff-type exponential lower and upper bounds for the first-order Marcum
$Q$-function $Q_1(a, b)$, together with the Rician fading density integral identity and the
closed-form Laplace-type Gaussian-square integral in terms of the Gauss error function.

## Main declarations

* `Real.exp_neg_sq_add_sq_div_two_le_marcumQOne`: lower bound
  $\exp(-(a^2 + b^2)/2) \le Q_1(a, b)$.
* `Real.exp_neg_add_sq_div_two_le_marcumQOne`: lower bound
  $\exp(-(b + a)^2/2) \le Q_1(a, b)$ for $a, b \ge 0$.
* `Real.marcumQOne_le_exp_neg_sub_sq_div_two`: upper bound
  $Q_1(a, b) \le \exp(-(b - a)^2/2)$ for $0 \le a \le b$.
* `Real.integral_Ioc_besselI_zero_rician`, `Real.integral_Ioi_besselI_zero_rician_eq_one`,
  `Real.integrableOn_Ioi_besselI_zero_rician`: Rician fading density integral in terms of
  $1 - Q_1(\sqrt{2}\nu/\sigma, \sqrt{2}\tau/\sigma)$, integrability, and unit total mass on
  $(0, \infty)$.
* `Real.integral_exp_neg_mul_exp_neg_add_sq`, `Real.integral_exp_neg_mul_exp_neg_sub_sq`,
  `Real.integral_exp_neg_mul_exp_neg_pos_add_sq`: closed-form evaluation of
  $\int_0^B e^{-t} \exp(-(\sqrt{C} + s\mu\sqrt{t})^2)\,dt$ for $s^2 = 1$ and specializations
  $s = \pm 1$.
* `Real.integral_exp_neg_mul_exp_neg_sq_nonneg`, `Real.integral_exp_neg_mul_exp_neg_sq_pos`,
  `Real.integral_exp_neg_mul_exp_neg_sq_le_one_sub_exp`,
  `Real.integral_exp_neg_mul_exp_neg_sq_le_one`,
  `Real.monotoneOn_integral_exp_neg_mul_exp_neg_sq`,
  `Real.antitoneOn_integral_exp_neg_mul_exp_neg_sq`,
  `Real.integral_exp_neg_mul_exp_neg_pos_add_sq_le_sub_sq`: nonnegativity, positivity,
  exponential upper bounds, and monotonicity properties of the integral.

## References

* Christodoulos Skouroumounis, Ioannis Krikidis, *Fluid Antenna with Linear MMSE Channel
  Estimation for Large-Scale Cellular Networks*, arXiv:2212.08308 (2022) (source licensed under
  CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Real

private lemma cdf_noncentralChiSquaredMeasure_two_sq (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    cdf (TauCeti.Probability.noncentralChiSquaredMeasure 2 (a ^ 2).toNNReal) (b ^ 2) =
      1 - marcumQOne a b := by
  let l : ℝ≥0 := (a ^ 2).toNNReal
  have hmeas :
      TauCeti.Probability.noncentralChiSquaredMeasure 2 l =
        volume.withDensity (TauCeti.Probability.noncentralChiSquaredPDF 2 l) :=
    TauCeti.Probability.noncentralChiSquaredMeasure_eq_withDensity (by norm_num) l
  have hprob :
      IsProbabilityMeasure (TauCeti.Probability.noncentralChiSquaredMeasure 2 l) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) l
  have hint : Integrable (TauCeti.Probability.noncentralChiSquaredPDFReal 2 l) :=
    TauCeti.Probability.integrable_noncentralChiSquaredPDFReal 2 l
  have hIic_eq :
      (∫ u in Iic (b ^ 2), TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u) =
        ∫ u in Ioc 0 (b ^ 2), TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u := by
    rw [← Iic_union_Ioc_eq_Iic (sq_nonneg b),
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint.integrableOn
        hint.integrableOn]
    have hzero :
        (∫ u in Iic (0 : ℝ), TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun _ hu ↦
        TauCeti.Probability.noncentralChiSquaredPDFReal_of_nonpos hu
    rw [hzero, zero_add]
  have hcdf :
      cdf (TauCeti.Probability.noncentralChiSquaredMeasure 2 l) (b ^ 2) =
        ∫ u in Iic (b ^ 2), TauCeti.Probability.noncentralChiSquaredPDFReal 2 l u := by
    rw [cdf_eq_real, measureReal_def, hmeas, withDensity_apply _ measurableSet_Iic,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun u ↦ TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg 2 l u)
        (TauCeti.Probability.measurable_noncentralChiSquaredPDFReal 2 l
          |>.aestronglyMeasurable.restrict)]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Iic (fun u _ ↦ ?_)
    exact TauCeti.Probability.noncentralChiSquaredPDF_eq_ofReal 2 l u
  rw [hcdf, hIic_eq]
  exact integral_Ioc_noncentralChiSquaredPDFReal_two_eq a hb

private lemma cdf_chiSquaredMeasure_two {x : ℝ} (hx : 0 ≤ x) :
    cdf (TauCeti.Probability.chiSquaredMeasure 2) x = 1 - exp (-x / 2) := by
  rw [TauCeti.Probability.chiSquaredMeasure_two,
    cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1 / 2) x, ite_eq_left hx]
  ring_nf

/-- Lower bound `exp (-(a ^ 2 + b ^ 2) / 2) ≤ Real.marcumQOne a b` for all `a, b : ℝ`. -/
theorem exp_neg_sq_add_sq_div_two_le_marcumQOne (a b : ℝ) :
    exp (-(a ^ 2 + b ^ 2) / 2) ≤ marcumQOne a b := by
  rcases lt_or_ge b 0 with hb | hb
  · rw [marcumQOne_def, ite_eq_right (not_le.mpr hb), exp_le_one_iff]
    nlinarith [sq_nonneg a, sq_nonneg b]
  · let l : ℝ≥0 := (a ^ 2).toNNReal
    let p : ℕ → ℝ := fun n ↦ exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ n / n.factorial
    have hp_sum : HasSum p 1 := by
      have h := TauCeti.Probability.hasSum_pow_poissonMeasure (l / 2) 1
      convert h using 1
      · funext n
        simp [p, NNReal.coe_div, neg_div]
      · simp
    have hcdf_sum :
        HasSum (fun n : ℕ ↦ p n * cdf (TauCeti.Probability.chiSquaredMeasure (2 + 2 * n)) (b ^ 2))
          (cdf (TauCeti.Probability.noncentralChiSquaredMeasure 2 l) (b ^ 2)) :=
      TauCeti.Probability.hasSum_cdf_noncentralChiSquaredMeasure (by norm_num) l (b ^ 2)
    have htail_sum :
        HasSum
          (fun n : ℕ ↦ p n * (1 - cdf (TauCeti.Probability.chiSquaredMeasure (2 + 2 * n)) (b ^ 2)))
          (1 - cdf (TauCeti.Probability.noncentralChiSquaredMeasure 2 l) (b ^ 2)) := by
      have hsub := hp_sum.sub hcdf_sum
      refine hsub.congr_fun fun n ↦ ?_
      ring
    have hp_nonneg : ∀ n : ℕ, 0 ≤ p n := fun n ↦ by positivity
    have hterm_nonneg :
        ∀ n : ℕ, 0 ≤ p n * (1 - cdf (TauCeti.Probability.chiSquaredMeasure (2 + 2 * n)) (b ^ 2)) :=
      fun n ↦ mul_nonneg (hp_nonneg n) (sub_nonneg.mpr (cdf_le_one _ _))
    have hle := le_hasSum htail_sum 0 fun n _ ↦ hterm_nonneg n
    rw [cdf_noncentralChiSquaredMeasure_two_sq a hb, sub_sub_cancel] at hle
    have h0 :
        p 0 * (1 - cdf (TauCeti.Probability.chiSquaredMeasure (2 + 2 * ((0 : ℕ) : ℝ))) (b ^ 2)) =
          exp (-(a ^ 2 + b ^ 2) / 2) := by
      have hl : (l : ℝ) = a ^ 2 := Real.coe_toNNReal (a ^ 2) (sq_nonneg a)
      simp only [p, Nat.cast_zero, mul_zero, add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
        mul_one, div_one, cdf_chiSquaredMeasure_two (sq_nonneg b), sub_sub_cancel, hl]
      rw [← exp_add]
      congr 1
      ring
    exact h0.symm.trans_le hle

/-- Lower bound `exp (-(b + a) ^ 2 / 2) ≤ Real.marcumQOne a b` for `0 ≤ a` and `0 ≤ b`. -/
theorem exp_neg_add_sq_div_two_le_marcumQOne {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    exp (-(b + a) ^ 2 / 2) ≤ marcumQOne a b := by
  have hexp : -(b + a) ^ 2 / 2 ≤ -(a ^ 2 + b ^ 2) / 2 := by
    nlinarith [mul_nonneg ha hb]
  exact (exp_le_exp.mpr hexp).trans (exp_neg_sq_add_sq_div_two_le_marcumQOne a b)

/-- Upper bound `Real.marcumQOne a b ≤ exp (-(b - a) ^ 2 / 2)` for `0 ≤ a ≤ b`. -/
theorem marcumQOne_le_exp_neg_sub_sq_div_two {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    marcumQOne a b ≤ exp (-(b - a) ^ 2 / 2) := by
  let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, 0]
  have hm_norm : ‖m‖ = a := by
    have hsq : ‖m‖ ^ 2 = a ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [m, Fin.sum_univ_two]
    exact (sq_eq_sq₀ (norm_nonneg m) ha).mp hsq
  have hm_nnnorm : (‖m‖₊ ^ 2 : ℝ≥0) = (a ^ 2).toNNReal := by
    apply NNReal.eq
    simp [hm_norm, sq_nonneg a]
  have hmap_m :
      P.map (fun x ↦ ‖x + m‖) = TauCeti.Probability.noncentralChiMeasure 2 ‖m‖₊ 1 := by
    have htrans :
        P.map (fun x ↦ x + m) =
          multivariateGaussian m (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have h := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one m 1
      simpa only [P, one_smul, zero_add, one_pow, add_comm] using h
    have hcomp :
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x + m‖) =
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) ∘ fun x ↦ x + m := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), htrans,
      TauCeti.Probability.map_norm_multivariateGaussian_noncentral, Fintype.card_fin]
    norm_num
  have hmap_0 :
      P.map (fun x ↦ ‖x‖) = TauCeti.Probability.noncentralChiMeasure 2 0 1 := by
    have h := TauCeti.Probability.map_norm_multivariateGaussian_noncentral
      (0 : EuclideanSpace ℝ (Fin 2))
    simpa [P] using h
  have hcdf_0 :
      cdf (TauCeti.Probability.noncentralChiMeasure 2 0 1) (b - a) =
        1 - exp (-(b - a) ^ 2 / 2) := by
    rw [TauCeti.Probability.cdf_noncentralChiMeasure_eq one_pos,
      ite_eq_right (not_lt.mpr (sub_nonneg.mpr hab)), div_one]
    have hzero : (0 : ℝ≥0) ^ 2 = ((0 : ℝ) ^ 2).toNNReal := by simp
    rw [hzero, cdf_noncentralChiSquaredMeasure_two_sq 0 (sub_nonneg.mpr hab),
      marcumQOne_zero_left (sub_nonneg.mpr hab)]
  have hcdf_m :
      cdf (TauCeti.Probability.noncentralChiMeasure 2 ‖m‖₊ 1) b = 1 - marcumQOne a b := by
    have hb : 0 ≤ b := ha.trans hab
    rw [TauCeti.Probability.cdf_noncentralChiMeasure_eq one_pos,
      ite_eq_right (not_lt.mpr hb), div_one, hm_nnnorm]
    exact cdf_noncentralChiSquaredMeasure_two_sq a hb
  have hmono :
      cdf (TauCeti.Probability.noncentralChiMeasure 2 0 1) (b - a) ≤
        cdf (TauCeti.Probability.noncentralChiMeasure 2 ‖m‖₊ 1) b := by
    rw [← hmap_0, ← hmap_m,
      Measure.cdf_map P (fun x ↦ ‖x‖) (by fun_prop),
      Measure.cdf_map P (fun x ↦ ‖x + m‖) (by fun_prop)]
    refine measureReal_mono fun x hx ↦ ?_
    simp only [mem_preimage, mem_Iic] at hx ⊢
    calc
      ‖x + m‖ ≤ ‖x‖ + ‖m‖ := norm_add_le x m
      _ ≤ (b - a) + a := by rw [hm_norm]; linarith
      _ = b := by ring
  linarith

private lemma integrable_noncentralChiPDFReal_two (δ : ℝ≥0) {s : ℝ} (hs : 0 < s) :
    Integrable (TauCeti.Probability.noncentralChiPDFReal 2 δ s) := by
  refine ⟨(TauCeti.Probability.measurable_noncentralChiPDFReal 2 δ s).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ (TauCeti.Probability.noncentralChiPDFReal_nonneg 2 δ s))).2 ?_⟩
  simp_rw [← TauCeti.Probability.noncentralChiPDF_eq_ofReal]
  have hprob : IsProbabilityMeasure (TauCeti.Probability.noncentralChiMeasure 2 δ s) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiMeasure (by norm_num) hs
  have huniv :
      ∫⁻ x, TauCeti.Probability.noncentralChiPDF 2 δ s x = 1 := by
    have h := measure_univ (μ := TauCeti.Probability.noncentralChiMeasure 2 δ s)
    rwa [TauCeti.Probability.noncentralChiMeasure_eq_withDensity (by norm_num) hs,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [huniv]
  exact ENNReal.one_lt_top

/-- Integrability on `(0, ∞)` of the Rician probability density with scale parameter `0 < σ`
and noncentrality amplitude `0 ≤ ν`. -/
theorem integrableOn_Ioi_besselI_zero_rician {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 ≤ ν) :
    IntegrableOn
      (fun x ↦ (2 * x / σ ^ 2) * exp (-(x ^ 2 + ν ^ 2) / σ ^ 2) * besselI 0 (2 * ν * x / σ ^ 2))
      (Ioi 0) := by
  let s : ℝ := σ / √2
  have hs : 0 < s := div_pos hσ (sqrt_pos.mpr (by norm_num))
  let ν₀ : ℝ≥0 := ν.toNNReal
  have hint := (integrable_noncentralChiPDFReal_two (ν₀ / s.toNNReal) hs).integrableOn
    (s := Ioi 0)
  refine hint.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  rw [TauCeti.Probability.noncentralChiPDFReal_two_div_scale_eq_besselI ν₀ hs hx]
  have hν_eq : (ν₀ : ℝ) = ν := Real.coe_toNNReal ν hν
  have hs2 : s ^ 2 = σ ^ 2 / 2 := by
    dsimp [s]
    rw [div_pow, sq_sqrt (by norm_num)]
  rw [hν_eq, hs2]
  ring_nf

/-- Lower-tail integral of the Rician fading density over `(0, τ]` in terms of the first-order
Marcum $Q$-function, for `0 < σ`, `0 ≤ ν`, and `0 ≤ τ`. -/
theorem integral_Ioc_besselI_zero_rician {σ ν τ : ℝ} (hσ : 0 < σ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) :
    ∫ x in Ioc 0 τ,
        (2 * x / σ ^ 2) * exp (-(x ^ 2 + ν ^ 2) / σ ^ 2) * besselI 0 (2 * ν * x / σ ^ 2) =
      1 - marcumQOne (√2 * ν / σ) (√2 * τ / σ) := by
  let s : ℝ := σ / √2
  have hs : 0 < s := div_pos hσ (sqrt_pos.mpr (by norm_num))
  let ν₀ : ℝ≥0 := ν.toNNReal
  let δ : ℝ≥0 := ν₀ / s.toNNReal
  have hν_eq : (ν₀ : ℝ) = ν := Real.coe_toNNReal ν hν
  have hs_eq : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.le
  have hδ_eq : (δ : ℝ) = √2 * ν / σ := by
    simp only [δ, NNReal.coe_div, hν_eq, hs_eq, s]
    field_simp [hσ.ne']
  have hs2 : s ^ 2 = σ ^ 2 / 2 := by
    dsimp [s]
    rw [div_pow, sq_sqrt (by norm_num)]
  have hcongr :
      (∫ x in Ioc 0 τ,
          (2 * x / σ ^ 2) * exp (-(x ^ 2 + ν ^ 2) / σ ^ 2) * besselI 0 (2 * ν * x / σ ^ 2)) =
        ∫ x in Ioc 0 τ, TauCeti.Probability.noncentralChiPDFReal 2 δ s x := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [TauCeti.Probability.noncentralChiPDFReal_two_div_scale_eq_besselI ν₀ hs hx.1, hν_eq, hs2]
    ring_nf
  have hprob : IsProbabilityMeasure (TauCeti.Probability.noncentralChiMeasure 2 δ s) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiMeasure (by norm_num) hs
  have hint := integrable_noncentralChiPDFReal_two δ hs
  have hmeas := TauCeti.Probability.noncentralChiMeasure_eq_withDensity (k := 2) (δ := δ)
    (by norm_num) hs
  have hIic :
      (∫ x in Iic τ, TauCeti.Probability.noncentralChiPDFReal 2 δ s x) =
        ∫ x in Ioc 0 τ, TauCeti.Probability.noncentralChiPDFReal 2 δ s x := by
    rw [← Iic_union_Ioc_eq_Iic hτ,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint.integrableOn
        hint.integrableOn]
    have hzero : (∫ x in Iic (0 : ℝ), TauCeti.Probability.noncentralChiPDFReal 2 δ s x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
        TauCeti.Probability.noncentralChiPDFReal_of_nonpos hx
    rw [hzero, zero_add]
  have hcdf_int :
      cdf (TauCeti.Probability.noncentralChiMeasure 2 δ s) τ =
        ∫ x in Iic τ, TauCeti.Probability.noncentralChiPDFReal 2 δ s x := by
    rw [cdf_eq_real, measureReal_def, hmeas, withDensity_apply _ measurableSet_Iic,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x ↦ TauCeti.Probability.noncentralChiPDFReal_nonneg 2 δ s x)
        (TauCeti.Probability.measurable_noncentralChiPDFReal 2 δ s
          |>.aestronglyMeasurable.restrict)]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
    exact TauCeti.Probability.noncentralChiPDF_eq_ofReal 2 δ s x
  have hδ_sq : δ ^ 2 = ((√2 * ν / σ) ^ 2).toNNReal := by
    apply NNReal.eq
    simp [hδ_eq, sq_nonneg]
  have hτs : τ / s = √2 * τ / σ := by
    dsimp [s]
    field_simp [hσ.ne']
  rw [hcongr, ← hIic, ← hcdf_int, TauCeti.Probability.cdf_noncentralChiMeasure_eq hs,
    ite_eq_right (not_lt.mpr hτ), hδ_sq, hτs]
  exact cdf_noncentralChiSquaredMeasure_two_sq (√2 * ν / σ) (by positivity)

/-- Total integral of the Rician fading density over `(0, ∞)` equals `1` for `0 < σ` and
`0 ≤ ν`. -/
theorem integral_Ioi_besselI_zero_rician_eq_one {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 ≤ ν) :
    ∫ x in Ioi 0,
        (2 * x / σ ^ 2) * exp (-(x ^ 2 + ν ^ 2) / σ ^ 2) * besselI 0 (2 * ν * x / σ ^ 2) = 1 := by
  let s : ℝ := σ / √2
  have hs : 0 < s := div_pos hσ (sqrt_pos.mpr (by norm_num))
  let ν₀ : ℝ≥0 := ν.toNNReal
  let δ : ℝ≥0 := ν₀ / s.toNNReal
  have hν_eq : (ν₀ : ℝ) = ν := Real.coe_toNNReal ν hν
  have hs2 : s ^ 2 = σ ^ 2 / 2 := by
    dsimp [s]
    rw [div_pow, sq_sqrt (by norm_num)]
  have hcongr :
      (∫ x in Ioi 0,
          (2 * x / σ ^ 2) * exp (-(x ^ 2 + ν ^ 2) / σ ^ 2) * besselI 0 (2 * ν * x / σ ^ 2)) =
        ∫ x in Ioi 0, TauCeti.Probability.noncentralChiPDFReal 2 δ s x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [TauCeti.Probability.noncentralChiPDFReal_two_div_scale_eq_besselI ν₀ hs hx, hν_eq, hs2]
    ring_nf
  have hprob : IsProbabilityMeasure (TauCeti.Probability.noncentralChiMeasure 2 δ s) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiMeasure (by norm_num) hs
  have hpos : (TauCeti.Probability.noncentralChiMeasure 2 δ s) (Ioi 0) = 1 := by
    have hcomp : (TauCeti.Probability.noncentralChiMeasure 2 δ s) (Ioi 0)ᶜ = 0 := by
      rw [compl_Ioi]
      exact measure_eq_zero_iff_ae_notMem.2
        ((TauCeti.Probability.ae_pos_noncentralChiMeasure (by norm_num) δ s).mono
          fun _ hx ↦ not_le.mpr hx)
    rw [prob_compl_eq_zero_iff measurableSet_Ioi] at hcomp
    exact hcomp
  rw [hcongr, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x ↦ TauCeti.Probability.noncentralChiPDFReal_nonneg 2 δ s x)
    (TauCeti.Probability.measurable_noncentralChiPDFReal 2 δ s
      |>.aestronglyMeasurable.restrict)]
  have hlint :
      (∫⁻ x in Ioi 0, ENNReal.ofReal (TauCeti.Probability.noncentralChiPDFReal 2 δ s x)) = 1 := by
    simp_rw [← TauCeti.Probability.noncentralChiPDF_eq_ofReal]
    rw [← withDensity_apply _ measurableSet_Ioi,
      ← TauCeti.Probability.noncentralChiMeasure_eq_withDensity (by norm_num) hs]
    exact hpos
  rw [hlint, ENNReal.toReal_one]

private lemma rpow_three_halves_eq_mul_sqrt {a : ℝ} (ha : 0 < a) :
    a ^ ((3 : ℝ) / 2) = a * √a := by
  have hsplit : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
  rw [hsplit, rpow_add ha, rpow_one, ← sqrt_eq_rpow]

private lemma exp_arg_complete_sq {C μ s t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) (hs : s ^ 2 = 1) :
    -C / (1 + μ ^ 2) - (√((1 + μ ^ 2) * t) + s * μ * √C / √(1 + μ ^ 2)) ^ 2 =
      -t - (√C + s * μ * √t) ^ 2 := by
  set a : ℝ := 1 + μ ^ 2
  have ha : 0 < a := by positivity
  have ha_ne : a ≠ 0 := ha.ne'
  have hsa_ne : √a ≠ 0 := (sqrt_pos.mpr ha).ne'
  rw [sqrt_mul ha.le]
  calc
    -C / a - (√a * √t + s * μ * √C / √a) ^ 2
        = -C / a - ((√a) ^ 2 * (√t) ^ 2 + 2 * (√a * √t) * (s * μ * √C / √a) +
            (s * μ) ^ 2 * (√C) ^ 2 / (√a) ^ 2) := by ring
    _ = -C / a - (a * t + 2 * s * μ * √C * √t + s ^ 2 * μ ^ 2 * C / a) := by
          rw [sq_sqrt ha.le, sq_sqrt ht, sq_sqrt hC, mul_pow]
          have hcross : 2 * (√a * √t) * (s * μ * √C / √a) = 2 * s * μ * √C * √t := by
            field_simp [hsa_ne]
          rw [hcross]
    _ = -((1 + μ ^ 2) * C) / a - a * t - 2 * s * μ * √C * √t := by
          rw [hs]
          field_simp [ha_ne]
          ring
    _ = -C - (1 + μ ^ 2) * t - 2 * s * μ * √C * √t := by
          have hdiv : (1 + μ ^ 2) * C / a = C := by
            dsimp [a]
            field_simp [ha_ne]
          rw [neg_div, hdiv]
    _ = -t - ((√C) ^ 2 + 2 * s * μ * √C * √t + s ^ 2 * μ ^ 2 * (√t) ^ 2) := by
          rw [sq_sqrt hC, sq_sqrt ht, hs]
          ring
    _ = -t - (√C + s * μ * √t) ^ 2 := by ring

/-- Closed-form evaluation of $\int_0^B e^{-t} \exp(-(\sqrt{C} + s\mu\sqrt{t})^2)\,dt$ for
$B \ge 0$, $C \ge 0$, and $s^2 = 1$ in terms of the Gauss error function `TauCeti.Real.erf`. -/
theorem integral_exp_neg_mul_exp_neg_add_sq {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (μ s : ℝ) (hs : s ^ 2 = 1) :
    ∫ t in (0 : ℝ)..B, exp (-t) * exp (-(√C + s * μ * √t) ^ 2) =
      (exp (-C) - exp (-B - (√C + s * μ * √B) ^ 2)) / (1 + μ ^ 2) -
        (√π * s * μ * √C / (1 + μ ^ 2) ^ ((3 : ℝ) / 2)) *
          exp (-C / (1 + μ ^ 2)) *
            (TauCeti.Real.erf (√((1 + μ ^ 2) * B) + s * μ * √C / √(1 + μ ^ 2)) -
              TauCeti.Real.erf (s * μ * √C / √(1 + μ ^ 2))) := by
  let a : ℝ := 1 + μ ^ 2
  have ha : 0 < a := by positivity
  let k : ℝ := s * μ * √C
  let c : ℝ := √π * k / a ^ ((3 : ℝ) / 2) * exp (-C / a)
  let F : ℝ → ℝ := fun t ↦
    -exp (-t - (√C + s * μ * √t) ^ 2) / a -
      c * TauCeti.Real.erf (√(a * t) + k / √a)
  have hcont : ContinuousOn F (Icc 0 B) := by
    refine Continuous.continuousOn ?_
    have herf : Continuous (fun t : ℝ ↦ TauCeti.Real.erf (√(a * t) + k / √a)) :=
      TauCeti.Real.continuous_erf.comp
        ((continuous_sqrt.comp (continuous_const.mul continuous_id)).add continuous_const)
    fun_prop (disch := positivity)
  have hint :
      IntervalIntegrable (fun t ↦ exp (-t) * exp (-(√C + s * μ * √t) ^ 2)) volume 0 B :=
    (Continuous.intervalIntegrable (by fun_prop) 0 B)
  have hderiv :
      ∀ t ∈ Ioo 0 B,
        HasDerivAt F (exp (-t) * exp (-(√C + s * μ * √t) ^ 2)) t := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have hsqrt_t : HasDerivAt sqrt (1 / (2 * √t)) t := Real.hasDerivAt_sqrt ht_pos.ne'
    have hlin_t : HasDerivAt (fun x ↦ √C + s * μ * √x) (s * μ * (1 / (2 * √t))) t :=
      (hsqrt_t.const_mul (s * μ)).const_add (√C)
    have hsq_t :
        HasDerivAt (fun x ↦ (√C + s * μ * √x) ^ 2)
          (2 * (√C + s * μ * √t) * (s * μ * (1 / (2 * √t)))) t := by
      simpa using hlin_t.fun_pow 2
    have hexp_arg :
        HasDerivAt (fun x ↦ -x - (√C + s * μ * √x) ^ 2)
          (-1 - 2 * (√C + s * μ * √t) * (s * μ * (1 / (2 * √t)))) t :=
      (hasDerivAt_id t).neg.sub hsq_t
    have hF1 :
        HasDerivAt (fun x ↦ -exp (-x - (√C + s * μ * √x) ^ 2) / a)
          (-(exp (-t - (√C + s * μ * √t) ^ 2) *
            (-1 - 2 * (√C + s * μ * √t) * (s * μ * (1 / (2 * √t))))) / a) t :=
      (hexp_arg.exp.neg).div_const a
    have hsqrt_at : HasDerivAt (fun x ↦ √(a * x)) (1 / (2 * √(a * t)) * a) t :=
      (Real.hasDerivAt_sqrt (mul_pos ha ht_pos).ne').comp t
        (by simpa using (hasDerivAt_id t).const_mul a)
    have hlin_at :
        HasDerivAt (fun x ↦ √(a * x) + k / √a) (1 / (2 * √(a * t)) * a) t :=
      hsqrt_at.add_const (k / √a)
    have herf_at :
        HasDerivAt (fun x ↦ TauCeti.Real.erf (√(a * x) + k / √a))
          (2 / √π * exp (-(√(a * t) + k / √a) ^ 2) * (1 / (2 * √(a * t)) * a)) t :=
      (TauCeti.Real.hasDerivAt_erf _).comp t hlin_at
    have hF2 :
        HasDerivAt (fun x ↦ c * TauCeti.Real.erf (√(a * x) + k / √a))
          (c * (2 / √π * exp (-(√(a * t) + k / √a) ^ 2) * (1 / (2 * √(a * t)) * a))) t :=
      herf_at.const_mul c
    refine (hF1.sub hF2).congr_deriv ?_
    have hexp_eq :
        -C / a - (√(a * t) + k / √a) ^ 2 = -t - (√C + s * μ * √t) ^ 2 :=
      exp_arg_complete_sq hC ht_pos.le hs
    have hprod_exp :
        exp (-C / a) * exp (-(√(a * t) + k / √a) ^ 2) =
          exp (-t - (√C + s * μ * √t) ^ 2) := by
      rw [← exp_add, ← sub_eq_add_neg, hexp_eq]
    have hrt_ne : √t ≠ 0 := (sqrt_pos.mpr ht_pos).ne'
    have hra_ne : √a ≠ 0 := (sqrt_pos.mpr ha).ne'
    have hrat_eq : √(a * t) = √a * √t := sqrt_mul ha.le t
    have ha32 : a ^ ((3 : ℝ) / 2) = a * √a := rpow_three_halves_eq_mul_sqrt ha
    have hpi_ne : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    have ha_ne : a ≠ 0 := ha.ne'
    have hterm1 :
        -(exp (-t - (√C + s * μ * √t) ^ 2) *
            (-1 - 2 * (√C + s * μ * √t) * (s * μ * (1 / (2 * √t))))) / a =
          ((1 + μ ^ 2 + k / √t) / a) * exp (-t - (√C + s * μ * √t) ^ 2) := by
      have hsub :
          -1 - 2 * (√C + s * μ * √t) * (s * μ * (1 / (2 * √t))) =
            -(1 + μ ^ 2 + k / √t) := by
        dsimp [k]
        calc
          -1 - 2 * (√C + s * μ * √t) * (s * μ * (1 / (2 * √t)))
              = -1 - s * μ * √C / √t - s ^ 2 * μ ^ 2 * (√t / √t) := by
                field_simp [hrt_ne]
                ring
          _ = -(1 + μ ^ 2 + s * μ * √C / √t) := by
                rw [hs, div_self hrt_ne]
                ring
      rw [hsub]
      ring
    have hterm2 :
        c * (2 / √π * exp (-(√(a * t) + k / √a) ^ 2) * (1 / (2 * √(a * t)) * a)) =
          ((k / √t) / a) * exp (-t - (√C + s * μ * √t) ^ 2) := by
      dsimp [c]
      calc
        √π * k / a ^ ((3 : ℝ) / 2) * exp (-C / a) *
            (2 / √π * exp (-(√(a * t) + k / √a) ^ 2) * (1 / (2 * √(a * t)) * a))
            = (√π * k / (a * √a)) * (2 / √π * (1 / (2 * (√a * √t)) * a)) *
                (exp (-C / a) * exp (-(√(a * t) + k / √a) ^ 2)) := by
              rw [ha32, hrat_eq]
              ring
        _ = ((k / √t) / a) * exp (-t - (√C + s * μ * √t) ^ 2) := by
              rw [hprod_exp]
              have hpref :
                  (√π * k / (a * √a)) * (2 / √π * (1 / (2 * (√a * √t)) * a)) =
                    (k / √t) / a := by
                field_simp [hpi_ne, ha_ne, hra_ne, hrt_ne]
                rw [sq_sqrt ha.le]
              rw [hpref]
    rw [hterm1, hterm2, ← sub_mul]
    have hcoeff : (1 + μ ^ 2 + k / √t) / a - (k / √t) / a = 1 := by
      dsimp [a]
      field_simp [ha_ne, hrt_ne]
      ring
    rw [hcoeff, one_mul, ← exp_add]
    congr 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hB hcont hderiv hint
  rw [hftc]
  have hF0 :
      F 0 = -exp (-C) / a - c * TauCeti.Real.erf (k / √a) := by
    simp only [F, sqrt_zero, mul_zero, add_zero, zero_add, neg_zero, zero_sub, sq_sqrt hC]
  rw [hF0]
  dsimp [F, a, c, k]
  ring

/-- Specialization of `Real.integral_exp_neg_mul_exp_neg_add_sq` at `s = -1`. -/
theorem integral_exp_neg_mul_exp_neg_sub_sq {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (μ : ℝ) :
    ∫ t in (0 : ℝ)..B, exp (-t) * exp (-(√C - μ * √t) ^ 2) =
      (exp (-C) - exp (-B - (√C - μ * √B) ^ 2)) / (1 + μ ^ 2) +
        (√π * μ * √C / (1 + μ ^ 2) ^ ((3 : ℝ) / 2)) *
          exp (-C / (1 + μ ^ 2)) *
            (TauCeti.Real.erf (√((1 + μ ^ 2) * B) - μ * √C / √(1 + μ ^ 2)) +
              TauCeti.Real.erf (μ * √C / √(1 + μ ^ 2))) := by
  have h := integral_exp_neg_mul_exp_neg_add_sq hB hC μ (-1) (by norm_num)
  have hlhs :
      (∫ t in (0 : ℝ)..B, exp (-t) * exp (-(√C - μ * √t) ^ 2)) =
        ∫ t in (0 : ℝ)..B, exp (-t) * exp (-(√C + (-1) * μ * √t) ^ 2) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring_nf
  rw [hlhs, h]
  have harg1 :
      √((1 + μ ^ 2) * B) + (-1) * μ * √C / √(1 + μ ^ 2) =
        √((1 + μ ^ 2) * B) - μ * √C / √(1 + μ ^ 2) := by ring
  have harg2 : (-1) * μ * √C / √(1 + μ ^ 2) = -(μ * √C / √(1 + μ ^ 2)) := by ring
  have hpow : (√C + (-1) * μ * √B) ^ 2 = (√C - μ * √B) ^ 2 := by ring
  rw [harg1, harg2, hpow, TauCeti.Real.erf_neg]
  ring

/-- Specialization of `Real.integral_exp_neg_mul_exp_neg_add_sq` at `s = 1`. -/
theorem integral_exp_neg_mul_exp_neg_pos_add_sq {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (μ : ℝ) :
    ∫ t in (0 : ℝ)..B, exp (-t) * exp (-(√C + μ * √t) ^ 2) =
      (exp (-C) - exp (-B - (√C + μ * √B) ^ 2)) / (1 + μ ^ 2) -
        (√π * μ * √C / (1 + μ ^ 2) ^ ((3 : ℝ) / 2)) *
          exp (-C / (1 + μ ^ 2)) *
            (TauCeti.Real.erf (√((1 + μ ^ 2) * B) + μ * √C / √(1 + μ ^ 2)) -
              TauCeti.Real.erf (μ * √C / √(1 + μ ^ 2))) := by
  simpa using integral_exp_neg_mul_exp_neg_add_sq hB hC μ 1 (one_pow 2)

/-- Nonnegativity of `∫ t in 0..B, exp (-t) * exp (-(√C + α * √t) ^ 2)` for `0 ≤ B`. -/
theorem integral_exp_neg_mul_exp_neg_sq_nonneg {B : ℝ} (hB : 0 ≤ B) (C α : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..B, exp (-t) * exp (-(√C + α * √t) ^ 2) :=
  intervalIntegral.integral_nonneg hB fun _ _ ↦ mul_nonneg (exp_pos _).le (exp_pos _).le

/-- Strict positivity of `∫ t in 0..B, exp (-t) * exp (-(√C + α * √t) ^ 2)` for `0 < B`. -/
theorem integral_exp_neg_mul_exp_neg_sq_pos {B : ℝ} (hB : 0 < B) (C α : ℝ) :
    0 < ∫ t in (0 : ℝ)..B, exp (-t) * exp (-(√C + α * √t) ^ 2) :=
  intervalIntegral.integral_pos hB (Continuous.continuousOn (by fun_prop))
    (fun _ _ ↦ mul_nonneg (exp_pos _).le (exp_pos _).le)
    ⟨B / 2, ⟨by linarith, by linarith⟩, mul_pos (exp_pos _) (exp_pos _)⟩

/-- Upper bound `∫ t in 0..B, exp (-t) * exp (-(√C + α * √t) ^ 2) ≤ 1 - exp (-B)` for `0 ≤ B`. -/
theorem integral_exp_neg_mul_exp_neg_sq_le_one_sub_exp {B : ℝ} (hB : 0 ≤ B) (C α : ℝ) :
    (∫ t in (0 : ℝ)..B, exp (-t) * exp (-(√C + α * √t) ^ 2)) ≤ 1 - exp (-B) := by
  have hint_exp : IntervalIntegrable (fun t : ℝ ↦ exp (-t)) volume 0 B :=
    (Continuous.intervalIntegrable (by fun_prop) 0 B)
  have hle :
      (∫ t in (0 : ℝ)..B, exp (-t) * exp (-(√C + α * √t) ^ 2)) ≤
        ∫ t in (0 : ℝ)..B, exp (-t) := by
    refine intervalIntegral.integral_mono_on hB
      (Continuous.intervalIntegrable (by fun_prop) 0 B) hint_exp fun t _ ↦ ?_
    exact mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  have heval : (∫ t in (0 : ℝ)..B, exp (-t)) = 1 - exp (-B) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ -exp (-t)) (f' := fun t : ℝ ↦ exp (-t)) (a := 0) (b := B)
      (fun t _ ↦ by
        have hd : HasDerivAt (fun x : ℝ ↦ -exp (-x)) (exp (-t)) t := by
          simpa using ((hasDerivAt_id t).neg.exp).fun_neg
        exact hd)
      hint_exp
    simp only [neg_zero, exp_zero] at hftc
    linarith
  exact hle.trans_eq heval

/-- Upper bound `∫ t in 0..B, exp (-t) * exp (-(√C + α * √t) ^ 2) ≤ 1` for `0 ≤ B`. -/
theorem integral_exp_neg_mul_exp_neg_sq_le_one {B : ℝ} (hB : 0 ≤ B) (C α : ℝ) :
    (∫ t in (0 : ℝ)..B, exp (-t) * exp (-(√C + α * √t) ^ 2)) ≤ 1 :=
  (integral_exp_neg_mul_exp_neg_sq_le_one_sub_exp hB C α).trans (by linarith [exp_pos (-B)])

/-- Monotonicity in the upper integration limit `B ≥ 0` of
`∫ t in 0..B, exp (-t) * exp (-(√C + α * √t) ^ 2)`. -/
theorem monotoneOn_integral_exp_neg_mul_exp_neg_sq (C α : ℝ) :
    MonotoneOn
      (fun B : ℝ ↦ ∫ t in (0 : ℝ)..B, exp (-t) * exp (-(√C + α * √t) ^ 2)) (Ici 0) := by
  intro B₁ _ B₂ _ hB
  have h1 := Continuous.intervalIntegrable (μ := volume)
    (by fun_prop : Continuous fun t : ℝ ↦ exp (-t) * exp (-(√C + α * √t) ^ 2)) 0 B₁
  have h2 := Continuous.intervalIntegrable (μ := volume)
    (by fun_prop : Continuous fun t : ℝ ↦ exp (-t) * exp (-(√C + α * √t) ^ 2)) B₁ B₂
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hnonneg :
      0 ≤ ∫ t in B₁..B₂, exp (-t) * exp (-(√C + α * √t) ^ 2) :=
    intervalIntegral.integral_nonneg hB fun _ _ ↦ mul_nonneg (exp_pos _).le (exp_pos _).le
  linarith

/-- Comparison between the `+` and `-` sign specializations for `0 ≤ B` and `0 ≤ μ`. -/
theorem integral_exp_neg_mul_exp_neg_pos_add_sq_le_sub_sq {B : ℝ} (hB : 0 ≤ B) (C : ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    (∫ t in (0 : ℝ)..B, exp (-t) * exp (-(√C + μ * √t) ^ 2)) ≤
      ∫ t in (0 : ℝ)..B, exp (-t) * exp (-(√C - μ * √t) ^ 2) := by
  refine intervalIntegral.integral_mono_on hB
    (Continuous.intervalIntegrable (by fun_prop) 0 B)
    (Continuous.intervalIntegrable (by fun_prop) 0 B) fun t _ ↦ ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (exp_pos _).le
  have hcross : 0 ≤ 4 * μ * √C * √t := by positivity
  linarith [show -(√C + μ * √t) ^ 2 = -(√C - μ * √t) ^ 2 - 4 * μ * √C * √t by ring]

/-- Antitonicity in `C ≥ 0` of `∫ t in 0..B, exp (-t) * exp (-(√C + α * √t) ^ 2)` for
`0 ≤ B` and `0 ≤ α`. -/
theorem antitoneOn_integral_exp_neg_mul_exp_neg_sq {B α : ℝ} (hB : 0 ≤ B) (hα : 0 ≤ α) :
    AntitoneOn
      (fun C : ℝ ↦ ∫ t in (0 : ℝ)..B, exp (-t) * exp (-(√C + α * √t) ^ 2)) (Ici 0) := by
  intro C₁ _ C₂ _ hC
  refine intervalIntegral.integral_mono_on hB
    (Continuous.intervalIntegrable (by fun_prop) 0 B)
    (Continuous.intervalIntegrable (by fun_prop) 0 B) fun t _ ↦ ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ?_)) (exp_pos _).le
  have h1 : 0 ≤ √C₁ + α * √t := by positivity
  have h2 : √C₁ + α * √t ≤ √C₂ + α * √t := add_le_add (sqrt_le_sqrt hC) le_rfl
  exact pow_le_pow_left₀ h1 h2 2

end Real
